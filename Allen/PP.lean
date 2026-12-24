module

public import Allen.Semantics
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.Convert

@[expose] public section

namespace AllenCSP.PP
variable {s : Sig} {V W D : Type}

structure Rel (s : Sig) (V : Type) where
  sym : s.Symbol
  scope : Fin (s.arity sym) → V

/-- A conjunction of basic relations and equalities with named variables. -/
structure Body (s : Sig) (V : Type) where
  rels : List (Rel s V)
  eqs : List (V × V)

def Body.Holds (B : Body s V) (A : Template s D) (v : V → D) :=
  (∀ r ∈ B.rels, A.rel r.sym (v ∘ r.scope)) ∧ (∀ t ∈ B.eqs, v t.1 = v t.2)

def Body.rename (B : Body s V) (f : V → W) : Body s W :=
  ⟨B.rels.map (fun r => ⟨r.sym,f ∘ r.scope⟩),
   B.eqs.map (fun p => (f p.1,f p.2))⟩

theorem Body.holds_rename (B : Body s V) (f : V → W) (A : Template s D) (v : W → D) :
    (B.rename f).Holds A v ↔ B.Holds A (v ∘ f) := by
  simp [Body.rename,Body.Holds,Function.comp_def]
  grind

def Body.join {m : ℕ} (F : Fin m → Body s V) : Body s V :=
  ⟨(List.finRange m).flatMap (fun i => (F i).rels),
   (List.finRange m).flatMap (fun i => (F i).eqs)⟩

theorem Body.holds_join {m : ℕ} (F : Fin m → Body s V) (A : Template s D) (v : V → D) :
    (Body.join F).Holds A v ↔ ∀ i, (F i).Holds A v := by
  simp [Body.join,Body.Holds,forall_and]
  grind

def merge {n : ℕ} (a b x : Fin n) : Fin n := if x = b then a else x

/-- One array of class labels per pass through an equality. -/
def labels {n : ℕ} : List (Fin n × Fin n) → Vector (Fin n) n
  | [] => Vector.ofFn id
  | (a,b) :: es =>
    let t := labels es
    t.map (merge t[a] t[b])

theorem labels_equal {n : ℕ} (es : List (Fin n × Fin n)) :
    ∀ e ∈ es, (labels es)[e.1.val] = (labels es)[e.2.val] := by
  induction es with
  | nil => simp
  | cons p es ih =>
    intro e he
    rcases List.mem_cons.mp he with h | h
    · subst e
      change ((labels es).map _)[p.1.val] = ((labels es).map _)[p.2.val]
      simp [merge]
    · change ((labels es).map _)[e.1.val] = ((labels es).map _)[e.2.val]
      simpa only [Vector.getElem_map] using
        congrArg (merge (labels es)[p.1] (labels es)[p.2]) (ih _ h)

theorem labels_preserve {n : ℕ} (es : List (Fin n × Fin n)) (v : Fin n → D)
    (h : ∀ e ∈ es, v e.1 = v e.2) (i : Fin n) : v ((labels es)[i]) = v i := by
  induction es generalizing i with
  | nil => simp [labels]
  | cons p es ih =>
    have H := ih (fun e he => h e (.tail _ he))
    have hp := h p (.head _)
    change v (((labels es).map _)[i.val]) = v i
    rw [Vector.getElem_map]
    unfold merge
    split
    · rename_i he
      exact (H _).trans (hp.trans ((H _).symm.trans ((congrArg v he).symm.trans (H i))))
    · exact H i

def compile {n : ℕ} (B : Body s (Fin n)) : Instance s n :=
  let t := labels B.eqs
  B.rels.map (fun r => ⟨r.sym,fun i => t[r.scope i]⟩)

theorem compile_spec {n : ℕ} (B : Body s (Fin n)) (A : Template s D) :
    Sat A (compile B) ↔ ∃ v, B.Holds A v := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => v ((labels B.eqs)[i]), ?_,fun e he => congrArg v (labels_equal _ e he)⟩
    intro r hr
    exact hv _ (List.mem_map_of_mem (f := fun t : Rel s (Fin n) =>
      (⟨t.sym,fun i => (labels B.eqs)[t.scope i]⟩ : Constraint s n)) hr)
  · rintro ⟨v,hr,he⟩
    refine ⟨v,?_⟩
    intro c hc
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp hc
    simpa only [labels_preserve B.eqs v he,Function.comp_def] using hr r h

abbrev Local (d k : ℕ) := (Bool × Fin d) ⊕ Fin k
abbrev Global (n m d k : ℕ) := (Fin n × Fin d) ⊕ (Fin m × Fin k)

def index {n m d k : ℕ} : Global n m d k ≃ Fin (n*d + m*k) :=
  ((finProdFinEquiv).sumCongr finProdFinEquiv).trans finSumFinEquiv

def joint {d k : ℕ} (x y : Fin d → D) (z : Fin k → D) : Local d k → D
  | .inl (false,j) => x j
  | .inl (true,j) => y j
  | .inr j => z j

def Edge {d k : ℕ} (B : Body s (Local d k)) (A : Template s D) (x y : Fin d → D) :=
  ∃ z, B.Holds A (joint x y z)

structure Graph (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n

def slots {n m d k} (H : Graph n m) (e : Fin m) : Local d k → Global n m d k
  | .inl (false,j) => .inl (H.src e,j)
  | .inl (true,j) => .inl (H.dst e,j)
  | .inr j => .inr (e,j)

def expand {n m d k} (H : Graph n m) (B : Body s (Local d k)) :
    Body s (Fin (n*d + m*k)) :=
  Body.join (fun e => B.rename (index ∘ slots H e))

theorem reduction_spec {n m d k} (H : Graph n m) (B : Body s (Local d k)) (A : Template s D) :
    Sat A (compile (expand H B)) ↔ ∃ v : Fin n → Fin d → D,
      ∀ e, Edge B A (v (H.src e)) (v (H.dst e)) := by
  rw [compile_spec]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i j => v (index (.inl (i,j))),fun e => ⟨fun j => v (index (.inr (e,j))),?_⟩⟩
    have hh := (Body.holds_rename ..).mp ((Body.holds_join ..).mp hv e)
    convert hh using 1
    funext a
    rcases a with ⟨(_|_),j⟩ | j <;> rfl
  · rintro ⟨v,hv⟩
    choose z hz using hv
    let val : Global n m d k → D := Sum.elim (fun p => v p.1 p.2) (fun p => z p.1 p.2)
    refine ⟨val ∘ index.symm,(Body.holds_join ..).mpr (fun e => (Body.holds_rename ..).mpr ?_)⟩
    have he : (val ∘ index.symm) ∘ (index ∘ slots H e) =
        joint (v (H.src e)) (v (H.dst e)) (z e) := by
      funext a
      rcases a with ⟨(_|_),j⟩ | j <;> simp [Function.comp_def,joint,slots,val]
    rw [he]; exact hz e

def ThreeColourable {n m} (H : Graph n m) :=
  ∃ c : Fin n → Fin 3, ∀ e, c (H.src e) ≠ c (H.dst e)

/-- A pp-power on the full power domain, homomorphically equivalent to K₃. -/
structure K3Witness (s : Sig) (D : Type) (A : Template s D) where
  d : ℕ
  positive : 0 < d
  k : ℕ
  body : Body s (Local d k)
  embedColours : Fin 3 → Fin d → D
  colour : (Fin d → D) → Fin 3
  toPower : ∀ i j, i ≠ j → Edge body A (embedColours i) (embedColours j)
  toK3 : ∀ x y, Edge body A x y → colour x ≠ colour y

theorem threeColouring_reduction {n m} {A : Template s D}
    (w : K3Witness s D A) (H : Graph n m) :
    ThreeColourable H ↔ Sat A (compile (expand H w.body)) := by
  rw [reduction_spec]
  exact ⟨fun ⟨c,h⟩ => ⟨w.embedColours ∘ c,fun e => w.toPower _ _ (h e)⟩,
    fun ⟨v,h⟩ => ⟨w.colour ∘ v,fun e => w.toK3 _ _ (h e)⟩⟩

theorem reduction_size {n m d k} (H : Graph n m) (B : Body s (Local d k)) :
    (compile (expand H B)).length = m * B.rels.length := by
  have count {α : Type} (xs : List α) (c : Nat) :
      (xs.map (fun _ => c)).sum = xs.length * c := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp [compile,expand,Body.join,Body.rename,List.length_flatMap,count]

end AllenCSP.PP
