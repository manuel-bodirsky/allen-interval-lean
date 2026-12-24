module

public import Allen.Compactness
public import Allen.PP
public import Mathlib.Data.Countable.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace Allen
open Function
variable {s : AllenCSP.Sig} {D Q : Type}

/-- A binary polymorphism on a relational template, in uncurried form. -/
def BinaryPoly (A : AllenCSP.Template s D) (f : D × D → D) :=
  ∀ r x y, A.rel r x → A.rel r y → A.rel r (fun i => f (x i,y i))

def qpair (q : D → Q) (p : D × D) := (q p.1,q p.2)

private theorem bounded_indices {n} (v : Fin n → ℕ) :
    ∃ k, ∀ i, v i < k := by
  refine ⟨(Finset.univ.sup v)+1,fun i => ?_⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))

/-- If an injective quotient operation is locally induced by binary
polymorphisms, one polymorphism already induces an injection. The quotient
hypothesis states explicitly that all binary polymorphisms respect its kernel. -/
theorem lift_binary_injection (G : Type) [Group G] [MulAction G D] [Countable D] [Nonempty D]
    (olig : Compactness.Oligomorphic G D) (A : AllenCSP.Template s D)
    (aut : ∀ g : G, AllenCSP.Hom A A (fun x => g • x))
    (q : D → Q) (onto : Surjective q)
    (congQ : ∀ f, BinaryPoly A f → ∀ x y, qpair q x = qpair q y → q (f x) = q (f y))
    (u : Q × Q → Q) (inj : Injective u)
    (approx : ∀ n (t : Fin n → D × D), ∃ f, BinaryPoly A f ∧ ∀ i, q (f (t i)) = u (qpair q (t i))) :
    ∃ (f : D × D → D) (w : Q × Q → Q), BinaryPoly A f ∧ Injective w ∧
      ∀ p, q (f p) = w (qpair q p) := by
  classical
  obtain ⟨a,ha⟩ := exists_surjective_nat (D × D)
  choose sectionA hsection using ha
  have invariant (g : G) (x y : D) : q (g • x) = q (g • y) ↔ q x = q y := by
    have H (g : G) (x y : D) (h : q x = q y) : q (g • x) = q (g • y) := by
      let F (z : D × D) := g • z.1
      have hp : BinaryPoly A F := fun r t _ ht _ => aut g r t ht
      exact congQ F hp (x,x) (y,y) (by simp [qpair,h])
    exact ⟨fun h => by simpa using H g⁻¹ (g • x) (g • y) h,H g x y⟩
  let Good (n : ℕ) (v : Fin n → D) :=
    (∃ f, BinaryPoly A f ∧ ∀ i : Fin n, f (a i.val) = v i) ∧
    ∀ i j : Fin n, q (v i) = q (v j) → qpair q (a i.val) = qpair q (a j.val)
  have cut {i j} (le : i ≤ j) {v} (h : Good j v) : Good i (fun t => v (t.castLE le)) := by
    obtain ⟨⟨f,hf,he⟩,sep⟩ := h
    exact ⟨⟨f,hf,fun t => he (t.castLE le)⟩,fun i j' => sep (i.castLE le) (j'.castLE le)⟩
  have moveG {n v} (h : Good n v) (g : G) : Good n (fun t => g • v t) := by
    obtain ⟨⟨f,hf,he⟩,sep⟩ := h
    exact ⟨⟨fun x => g • f x,fun r x y hx hy => aut g r _ (hf r x y hx hy),
      fun i => congrArg (fun z => g • z) (he i)⟩,fun i j h => sep i j ((invariant g _ _).mp h)⟩
  have feasible (n : ℕ) : ∃ v, Good n v := by
    obtain ⟨f,hf,he⟩ := approx n (fun i => a i.val)
    exact ⟨_,⟨f,hf,fun _ => rfl⟩,fun i j hh => inj ((he i).symm.trans (hh.trans (he j)))⟩
  obtain ⟨b,hb⟩ := Compactness.compactness G olig Good cut moveG feasible
  let f (z : D × D) := b (sectionA z)
  have localF (n : ℕ) (v : Fin n → D × D) : ∃ g, BinaryPoly A g ∧ ∀ i, g (v i) = f (v i) := by
    obtain ⟨k,hk⟩ := bounded_indices (sectionA ∘ v)
    obtain ⟨g,hg,he⟩ := (hb k).1
    exact ⟨g,hg,fun i => by simpa only [hsection] using he ⟨sectionA (v i),hk i⟩⟩
  have poly : BinaryPoly A f := by
    intro r x y hx hy
    obtain ⟨g,hg,he⟩ := localF _ (fun i => (x i,y i))
    simpa only [he] using hg r x y hx hy
  have separates (x y : D × D) (h : q (f x) = q (f y)) : qpair q x = qpair q y := by
    let k := max (sectionA x) (sectionA y) + 1
    let i : Fin k := ⟨sectionA x,Nat.lt_succ_of_le (le_max_left ..)⟩
    let j : Fin k := ⟨sectionA y,Nat.lt_succ_of_le (le_max_right ..)⟩
    simpa only [i,j,hsection] using (hb k).2 i j h
  choose rep hrep using onto
  let liftQ (z : Q × Q) : D × D := (rep z.1,rep z.2)
  have right (z) : qpair q (liftQ z) = z := by simp [qpair,liftQ,hrep]
  let w (z : Q × Q) := q (f (liftQ z))
  refine ⟨f,w,poly,?_,fun p => congQ f poly _ _ (right _).symm⟩
  intro x y he
  exact (right x).symm.trans ((separates _ _ he).trans (right y))

/-- Respect for a pp-defined quotient follows by applying a polymorphism to
two satisfying assignments and their existential witnesses. -/
theorem pp_body_poly {V : Type} (A : AllenCSP.Template s D) {f : D × D → D}
    (hf : BinaryPoly A f) (B : AllenCSP.PP.Body s V) {v w : V → D}
    (hv : B.Holds A v) (hw : B.Holds A w) :
    B.Holds A (fun i => f (v i,w i)) := by
  refine ⟨fun r hr => hf r.sym _ _ (hv.1 r hr) (hw.1 r hr),fun t ht => ?_⟩
  change f (v t.1,w t.1) = f (v t.2,w t.2)
  rw [hv.2 t ht,hw.2 t ht]

def eqAssignment {k : ℕ} (a b : D) (z : Fin k → D) : Bool ⊕ Fin k → D
  | .inl false => a
  | .inl true => b
  | .inr i => z i

theorem pp_kernel_respected {k : ℕ} (A : AllenCSP.Template s D) (q : D → Q)
    (B : AllenCSP.PP.Body s (Bool ⊕ Fin k))
    (defines : ∀ a b, q a = q b ↔ ∃ z, B.Holds A (eqAssignment a b z))
    (f : D × D → D) (hf : BinaryPoly A f) (x y : D × D)
    (he : qpair q x = qpair q y) : q (f x) = q (f y) := by
  obtain ⟨z,hz⟩ := (defines _ _).mp (congrArg Prod.fst he)
  obtain ⟨w,hw⟩ := (defines _ _).mp (congrArg Prod.snd he)
  apply (defines _ _).mpr
  refine ⟨fun i => f (z i,w i),?_⟩
  have H := pp_body_poly A hf B hz hw
  convert H using 1
  funext i
  rcases i with (_|_) | i <;> rfl

end Allen
