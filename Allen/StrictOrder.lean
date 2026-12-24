module

public import Allen.Geometry
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Allen.StrictOrder
variable {V : Type} [DecidableEq V]

/-- Each row gives the integer ranks of one allowed weak order on the scope.
Values outside the scope are ignored. -/
structure Table (V : Type) where
  scope : Finset V
  rows : List (V → ℕ)

def before (c : Table V) (r : V → ℕ) (x y : V) :=
  x ∈ c.scope → y ∈ c.scope → r x < r y

def Admits (c : Table V) (l : List V) := ∃ r ∈ c.rows, l.Pairwise (before c r)

def firstTest (c : Table V) (x : V) (l : List V) :=
  c.rows.any fun r => l.all fun y => decide (x ≠ y → x ∈ c.scope → y ∈ c.scope → r x < r y)

def eligible (C : List (Table V)) (l : List V) (x : V) := C.all fun c => firstTest c x l

def admissible (C : List (Table V)) (l : List V) := ∀ c ∈ C, Admits c l

def Fits (c : Table V) (v : V → ℚ) := ∃ r ∈ c.rows, ∀ i ∈ c.scope, ∀ j ∈ c.scope,
    r i < r j ↔ v i < v j

structure Cut where
  low : ℚ
  high : ℚ
  apart : low < high
  op : ℚ → ℚ → ℚ
  cross : ∀ a b t u, a ≤ low → high ≤ b → op a t < op b u
  tailOrder : ∀ a b t u, high ≤ a → high ≤ b → t < u → op a t < op b u

def Closed (p : Cut) (c : Table V) :=
  ∀ v w, Fits c v → Fits c w → Fits c (fun x => p.op (v x) (w x))

private theorem first_spec (c : Table V) (x : V) (l : List V) :
    firstTest c x l = true ↔ ∃ r ∈ c.rows, ∀ y ∈ l, x ≠ y → before c r x y := by
  simp only [firstTest,List.any_eq_true,List.all_eq_true,decide_eq_true_eq,before]

/-- The deletion step needs only cross-cut separation and strict priority of
the second argument above the cut. Equalities in the surviving order do not
occur because the requested solution is injective. -/
theorem reinsert (p : Cut) {c : Table V} (hc : Closed p c) (x : V) {l : List V}
    (fresh : x ∉ l) (first : firstTest c x (x::l) = true) (tail : Admits c l) : Admits c (x::l) := by
  obtain ⟨r,hr,hfirst⟩ := (first_spec ..).mp first
  obtain ⟨t,ht,horder⟩ := tail
  by_cases hx : x ∈ c.scope
  · let scale (v : ℕ) : ℚ := p.low + (p.high-p.low) * ((v : ℚ) - r x)
    have inc : StrictMono scale := fun a b hab => by
      dsimp [scale]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right (Nat.cast_lt.mpr hab) _)
        (sub_pos.mpr p.apart)) _
    have hi (y : V) (hy : y ∈ l) (ys : y ∈ c.scope) : p.high ≤ scale (r y) := by
      have hh := hfirst y (List.mem_cons_of_mem _ hy) (fun h => fresh (h ▸ hy)) hx ys
      have H : (r x : ℚ)+1 ≤ (r y : ℚ) := by exact_mod_cast hh
      have A := mul_le_mul_of_nonneg_left (show (1 : ℚ) ≤ (r y : ℚ) - r x by linarith)
        (sub_nonneg.mpr p.apart.le)
      dsimp [scale]; linarith
    have low : scale (r x) ≤ p.low := by simp [scale]
    have L : Fits c (scale ∘ r) := ⟨r,hr,fun _ _ _ _ => inc.lt_iff_lt.symm⟩
    have R : Fits c (fun z => (t z : ℚ)) := ⟨t,ht,fun _ _ _ _ => Nat.cast_lt.symm⟩
    obtain ⟨w,hw,matchOrder⟩ := hc _ _ L R
    refine ⟨w,hw,List.pairwise_cons.mpr ⟨?_,?_⟩⟩
    · intro y hy _ ys
      exact (matchOrder x hx y ys).mpr (p.cross _ _ _ _ low (hi y hy ys))
    · apply horder.imp_of_mem
      intro i j hri hrj hij si sj
      exact (matchOrder i si j sj).mpr (p.tailOrder _ _ _ _ (hi _ hri si) (hi _ hrj sj)
        (Nat.cast_lt.mpr (hij si sj)))
  · exact ⟨t,ht,List.pairwise_cons.mpr ⟨fun _ _ h => (hx h).elim,horder⟩⟩

def greedy (C : List (Table V)) : ℕ → List V → Option (List V)
  | 0,l => if l.isEmpty && C.all (fun c => !c.rows.isEmpty) then some [] else none
  | k+1,l => match l.find? (eligible C l) with
    | none => none
    | some x => (greedy C k (l.erase x)).map (x :: ·)

private theorem permits_erase {C : List (Table V)} {o : List V} (h : admissible C o) (x : V) :
    admissible C (o.erase x) := by
  intro c hc
  obtain ⟨r,hr,ho⟩ := h c hc
  exact ⟨r,hr,ho.sublist List.erase_sublist⟩

private theorem first_of_solution {C : List (Table V)} {x : V} {t l : List V}
    (hp : (x::t).Perm l) (h : admissible C (x::t)) : eligible C l x = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨r,hr,ho⟩ := h c hc
  apply (first_spec ..).mpr
  refine ⟨r,hr,fun y hy ne => ?_⟩
  rcases List.mem_cons.mp (hp.mem_iff.mpr hy) with eq | ht
  · exact (ne eq.symm).elim
  · exact (List.pairwise_cons.mp ho).1 y ht

/-- The algorithm returns an order exactly when an admissible permutation of
the input variable list exists. Every returned order is such a permutation. -/
theorem greedy_spec (p : Cut) (C : List (Table V)) (closed : ∀ c ∈ C, Closed p c)
    (l : List V) (hd : l.Nodup) :
    (∀ out, greedy C l.length l = some out → out.Perm l ∧ admissible C out) ∧
    ((∃ out, greedy C l.length l = some out) ↔ ∃ o, o.Perm l ∧ admissible C o) := by
  suffices H : ∀ k (l : List V), l.length = k → l.Nodup →
      (∀ out, greedy C k l = some out → out.Perm l ∧ admissible C out) ∧
      ((∃ o, o.Perm l ∧ admissible C o) → ∃ out, greedy C k l = some out) by
    obtain ⟨h₁,h₂⟩ := H _ l rfl hd
    exact ⟨h₁,fun ⟨o,ho⟩ => ⟨o,h₁ o ho⟩,h₂⟩
  intro k
  induction k with
  | zero =>
    intro l hl _
    have : l = [] := List.length_eq_zero_iff.mp hl
    subst l
    have empty : C.all (fun c => !c.rows.isEmpty) = true ↔ admissible C [] := by
      have nonempty (t : List (V → ℕ)) : (∃ r, r ∈ t) ↔ t ≠ [] := by cases t <;> simp
      simp [admissible,Admits,nonempty]
    by_cases h : C.all (fun c => !c.rows.isEmpty) = true
    · simp [greedy,h,(empty.mp h)]
    · simp [greedy,h,show ¬admissible C [] from fun hh => h (empty.mpr hh)]
  | succ k ih =>
    intro l hl hd
    cases hf : l.find? (eligible C l) with
    | none =>
      refine ⟨by simp [greedy,hf],?_⟩
      rintro ⟨o,perm,sol⟩
      cases o with
      | nil => simp_all
      | cons x os => exact ((List.find?_eq_none.mp hf) _ (perm.mem_iff.mp (.head _))
          (first_of_solution perm sol)).elim
    | some x =>
      have mem := List.mem_of_find?_eq_some hf
      obtain ⟨sound,complete⟩ := ih (l.erase x) (by simp [List.length_erase_of_mem mem,hl]) (hd.erase _)
      constructor
      · intro out ho
        rw [greedy,hf] at ho
        obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp ho
        obtain ⟨perm,adm⟩ := sound _ ht
        have full := (perm.cons x).trans (List.perm_cons_erase mem).symm
        refine ⟨full,fun c hc => reinsert p (closed c hc) x (fun h => hd.not_mem_erase (perm.mem_iff.mp h)) ?_ (adm c hc)⟩
        have eligibleX : eligible C l x = true := List.find?_some hf
        obtain ⟨r,hr,he⟩ := (first_spec ..).mp (List.all_eq_true.mp eligibleX c hc)
        exact (first_spec ..).mpr ⟨r,hr,fun y hy => he y (full.mem_iff.mp hy)⟩
      · rintro ⟨o,perm,sol⟩
        obtain ⟨out,hout⟩ := complete ⟨o.erase x,perm.erase x,permits_erase sol x⟩
        exact ⟨x::out,by simp [greedy,hf,hout]⟩

/-- The order returned on all variables is a solution over the rationals
when each variable receives its position in that order. -/
theorem rank_solution (C : List (Table V)) (o : List V) (allVars : ∀ x : V, x ∈ o)
    (accepted : admissible C o) : Function.Injective (fun x : V => (o.idxOf x : ℚ)) ∧
      ∀ c ∈ C, Fits c (fun x => (o.idxOf x : ℚ)) := by
  constructor
  · intro x y he; exact (List.idxOf_inj (allVars x)).mp (Nat.cast_inj.mp he)
  · intro c hc
    obtain ⟨r,hr,hord⟩ := accepted c hc
    have H (i j : V) (h : o.idxOf i < o.idxOf j) : before c r i j := by
      have hh := List.pairwise_iff_getElem.mp hord _ _
        (List.idxOf_lt_length_of_mem (allVars i)) (List.idxOf_lt_length_of_mem (allVars j)) h
      simpa only [List.getElem_idxOf] using hh
    refine ⟨r,hr,fun i hi j hj => ?_⟩
    rw [Nat.cast_lt]
    refine ⟨fun h => ?_,fun h => H i j h hi hj⟩
    rcases lt_trichotomy (o.idxOf i) (o.idxOf j) with lt | eq | gt
    · exact lt
    · have eq' := (List.idxOf_inj (allVars i)).mp eq; simp_all
    · exact (not_lt_of_gt h (H j i gt hj hi)).elim

theorem injective_solver [Fintype V] (p : Cut) (C : List (Table V))
    (closed : ∀ c ∈ C, Closed p c) (l : List V) (hd : l.Nodup) (allVars : ∀ x : V, x ∈ l) :
    (∃ o, greedy C l.length l = some o) ↔
      ∃ v : V → ℚ, Function.Injective v ∧ ∀ c ∈ C, Fits c v := by
  rw [(greedy_spec p C closed l hd).2]
  constructor
  · rintro ⟨o,perm,h⟩
    exact ⟨_,rank_solution C o (fun x => perm.mem_iff.mpr (allVars x)) h⟩
  · rintro ⟨v,inj,hv⟩
    letI : LinearOrder V := LinearOrder.lift' v inj
    let o := Finset.univ.sort ((· ≤ ·) : V → V → Prop)
    have perm : o.Perm l := (List.perm_ext_iff_of_nodup (Finset.sort_nodup ..) hd).mpr
      (fun x => by simp [allVars])
    have ordered : o.Pairwise (fun i j => v i < v j) := Finset.univ.sortedLT_sort.pairwise
    refine ⟨o,perm,fun c hc => ?_⟩
    obtain ⟨r,hr,matchOrder⟩ := hv c hc
    exact ⟨r,hr,ordered.imp (fun h hi hj => (matchOrder _ hi _ hj).mpr h)⟩

end Allen.StrictOrder
