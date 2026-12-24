module

public import Allen.Geometry
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Extension.Linear

@[expose] public section

namespace Allen.OrdHorn
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A head is a weak comparison, or falsity. A strict comparison is its weak
comparison together with a clause forbidding equality. -/
abbrev Head (V : Type) := Option (V × V)
structure Clause (V : Type) where
  equalities : List (V × V)
  head : Head V

def trueHead (v : V → ℚ) : Head V → Prop
  | none => False
  | some (a,b) => v a ≤ v b

def Models (R : List (Clause V)) (v : V → ℚ) :=
  ∀ c ∈ R, (∀ e ∈ c.equalities, v e.1 = v e.2) → trueHead v c.head

abbrev Facts (V : Type) := Finset (Head V)
def eqTest (S : Facts V) (x : V × V) : Bool :=
  decide (some x ∈ S ∧ some (x.2,x.1) ∈ S)

def step (R : List (Clause V)) (S : Facts V) : Facts V :=
  S ∪ Finset.univ.filter (fun t =>
    (match t with
      | none => false
      | some (x,z) => decide (x = z ∨ ∃ y, some (x,y) ∈ S ∧ some (y,z) ∈ S)) ||
    R.any (fun c => decide (c.head = t) && c.equalities.all (eqTest S)))

private theorem expands (R : List (Clause V)) (S : Facts V) : S ⊆ step R S :=
  Finset.subset_union_left

private theorem fired (R : List (Clause V)) (S : Facts V) (c : Clause V) (hc : c ∈ R)
    (h : ∀ e ∈ c.equalities, some e ∈ S ∧ some (e.2,e.1) ∈ S) : c.head ∈ step R S := by
  apply Finset.mem_union_right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ?_))⟩
  exact ⟨c,hc,Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,
    List.all_eq_true.mpr (fun x hx => decide_eq_true (h x hx))⟩⟩

private theorem transEdge (R : List (Clause V)) (S : Facts V) (x z : V)
    (h : x = z ∨ ∃ y, some (x,y) ∈ S ∧ some (y,z) ∈ S) : some (x,z) ∈ step R S :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))⟩)

private theorem step_sound (R : List (Clause V)) {v : V → ℚ} (hv : Models R v)
    (S : Facts V) (hs : ∀ t ∈ S, trueHead v t) : ∀ t ∈ step R S, trueHead v t := by
  intro t ht
  rcases Finset.mem_union.mp ht with h | h
  · exact hs _ h
  rcases Bool.or_eq_true_iff.mp (Finset.mem_filter.mp h).2 with tr | fire
  · rcases t with _ | ⟨x,z⟩
    · contradiction
    · rcases of_decide_eq_true tr with rfl | ⟨y,hxy,hyz⟩
      · exact le_rfl
      · exact le_trans (hs _ hxy) (hs _ hyz)
  · obtain ⟨c,hc,checks⟩ := List.any_eq_true.mp fire
    obtain ⟨ht,he⟩ := Bool.and_eq_true_iff.mp checks
    rw [← of_decide_eq_true ht]
    apply hv _ hc
    intro e hh
    obtain ⟨ab,ba⟩ := of_decide_eq_true (List.all_eq_true.mp he e hh)
    exact le_antisymm (hs _ ab) (hs _ ba)

def run (R : List (Clause V)) : ℕ → Facts V → Facts V
  | 0,S => S
  | n+1,S => run R n (step R S)

private theorem fixed (R : List (Clause V)) (S : Facts V) (h : step R S = S) (n) :
    run R n S = S := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [run,h] using ih

private theorem stabilises (R : List (Clause V)) (n : ℕ) (S : Facts V)
    (h : Fintype.card (Head V) ≤ S.card + n) : step R (run R n S) = run R n S := by
  induction n generalizing S with
  | zero =>
    symm
    apply Finset.eq_of_subset_of_card_le (expands R S)
    exact (Finset.card_le_univ _).trans (by simpa using h)
  | succ n ih =>
    by_cases he : step R S = S
    · rw [fixed R S he,he]
    · have hlt : S.card < (step R S).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨expands _ _,Ne.symm he⟩)
      exact ih (step R S) (by omega)

def closure (R : List (Clause V)) : Facts V := run R (Fintype.card (Head V)) ∅

omit [DecidableEq V] in
theorem round_bound : Fintype.card (Head V) = Fintype.card V * Fintype.card V + 1 := by
  simp [Head]

private theorem closed (R : List (Clause V)) : step R (closure R) = closure R :=
  stabilises R _ _ (by simp)

private theorem closure_sound (R : List (Clause V)) {v : V → ℚ} (hv : Models R v) :
    ∀ t ∈ closure R, trueHead v t := by
  have H (n : ℕ) (S : Facts V) (hs : ∀ t ∈ S, trueHead v t) :
      ∀ t ∈ run R n S, trueHead v t := by
    induction n generalizing S with
    | zero => exact hs
    | succ n ih => exact ih _ (step_sound _ hv _ hs)
  exact H _ _ (by simp)

def solve (R : List (Clause V)) : Bool := decide (none ∉ closure R)

/-- An accepting closure gives a concrete rational model by linearly ordering
the classes of mutually forced weak comparisons. -/
theorem solve_spec (R : List (Clause V)) : solve R = true ↔ ∃ v, Models R v := by
  rw [solve,decide_eq_true_eq]
  constructor
  · intro noBad
    classical
    let S := closure R
    let rel (x y : V) := some (x,y) ∈ S
    have read {x y : V} (h : x = y ∨ ∃ z, rel x z ∧ rel z y) : rel x y := by
      simpa only [S, closed] using transEdge R (closure R) _ _ h
    letI : Preorder V := {
      le := rel
      le_refl := fun _ => read (.inl rfl)
      le_trans := fun _ y _ h₁ h₂ => read (.inr ⟨y,h₁,h₂⟩) }
    let Q := Antisymmetrization V (· ≤ ·)
    let L := LinearExtension Q
    letI : Countable L := by dsimp [L,LinearExtension,Q,Antisymmetrization]; infer_instance
    let embed : L ↪o ℚ := (Order.embedding_from_countable_to_dense L ℚ).some
    let q (x : V) : Q := toAntisymmetrization (· ≤ ·) x
    let v (x : V) := embed (toLinearExtension (q x))
    have equal {x y : V} (h : v x = v y) : rel x y ∧ rel y x := by
      have hh : q x = q y := embed.injective h
      exact ⟨show q x ≤ q y from hh.le,show q y ≤ q x from hh.ge⟩
    refine ⟨v,fun c hc he => ?_⟩
    have hh := fired R S c hc (fun e h => equal (he e h))
    rw [show S = closure R from rfl,closed] at hh
    cases t : c.head with
    | none => exact (noBad (t ▸ hh)).elim
    | some p =>
      rw [t] at hh
      exact embed.monotone (toLinearExtension.monotone (show q p.1 ≤ q p.2 from hh))
  · rintro ⟨v,hv⟩ hb
    exact closure_sound _ hv none hb

end Allen.OrdHorn
