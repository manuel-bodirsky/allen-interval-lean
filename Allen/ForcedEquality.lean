module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace Allen.ForcedEquality
variable {V D : Type} [DecidableEq V]

/-- Keep a deletion precisely when the projected injectivity test still fails.
Each list entry is inspected once. -/
def shrink (test : Finset V → Bool) : List V → Finset V → Finset V
  | [],s => s
  | a::xs,s => shrink test xs (if test (s.erase a) then s else s.erase a)

theorem shrink_subset (test : Finset V → Bool) (xs : List V) (s : Finset V) :
    shrink test xs s ⊆ s := by
  induction xs generalizing s with
  | nil => exact Finset.Subset.rfl
  | cons a xs ih =>
    unfold shrink
    split
    · exact ih _
    · exact (ih _).trans (Finset.erase_subset _ _)

theorem shrink_fails (test : Finset V → Bool) (xs : List V) {s : Finset V}
    (h : test s = false) : test (shrink test xs s) = false := by
  induction xs generalizing s with
  | nil => exact h
  | cons a xs ih =>
    unfold shrink
    split
    · exact ih h
    · rename_i hn; exact ih (Bool.eq_false_iff.mpr hn)

theorem indispensable (test : Finset V → Bool)
    (down : ∀ {s t : Finset V}, s ⊆ t → test t = true → test s = true)
    (xs : List V) (s : Finset V) :
    ∀ a ∈ xs, a ∈ shrink test xs s → test ((shrink test xs s).erase a) = true := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    unfold shrink
    split
    · rename_i he
      rcases List.mem_cons.mp hx with rfl | hx
      · intro _
        exact down (Finset.erase_subset_erase _ (shrink_subset ..)) he
      · exact ih _ _ hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · intro hx
        exact (Finset.notMem_erase _ _ (shrink_subset _ _ _ hx)).elim
      · exact ih _ _ hx

def obstruction {n : ℕ} (test : Finset (Fin n) → Bool) :=
  shrink test (List.finRange n) Finset.univ

theorem minimal_failure {n : ℕ} (test : Finset (Fin n) → Bool)
    (down : ∀ {s t : Finset (Fin n)}, s ⊆ t → test t = true → test s = true)
    (h : test Finset.univ = false) :
    test (obstruction test) = false ∧ ∀ t ⊂ obstruction test, test t = true := by
  refine ⟨shrink_fails _ _ h, fun t ht => ?_⟩
  obtain ⟨a,ha,hs⟩ := Finset.ssubset_iff_exists_subset_erase.mp ht
  exact down hs (indispensable test down _ _ a (List.mem_finRange a) ha)

/-- The host-specific refinement argument is precisely the hypothesis repair:
on a minimal obstruction a solution separating two variables would give an
injective solution of that projection. -/
theorem forced_pair {n : ℕ} (test : Finset (Fin n) → Bool) (solution : (Fin n → D) → Prop)
    (down : ∀ {s t : Finset (Fin n)}, s ⊆ t → test t = true → test s = true)
    (small : ∀ s : Finset (Fin n), s.card ≤ 1 → test s = true)
    (repair : ∀ s, test s = false → (∀ t ⊂ s, test t = true) →
      ∀ v, solution v → ∀ i ∈ s, ∀ j ∈ s, v i ≠ v j → test s = true)
    (failure : test Finset.univ = false) :
    ∃ i ∈ obstruction test, ∃ j ∈ obstruction test, i ≠ j ∧ ∀ v, solution v → v i = v j := by
  obtain ⟨bad,minimal⟩ := minimal_failure test down failure
  have large : 1 < (obstruction test).card := by
    by_contra! h
    exact Bool.false_ne_true (bad.symm.trans (small _ h))
  obtain ⟨i,hi,j,hj,diff⟩ := Finset.one_lt_card.mp large
  refine ⟨i,hi,j,hj,diff,fun v hv => ?_⟩
  by_contra hn
  exact Bool.false_ne_true (bad.symm.trans (repair _ bad minimal v hv i hi j hj hn))

end Allen.ForcedEquality
