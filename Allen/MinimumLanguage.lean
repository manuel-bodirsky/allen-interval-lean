module

public import Allen.Geometry
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Countable.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Allen.MinimumLanguage

/-- A flagged positive one-in-three relation on the minimum of four rational
entries. The flag is the zeroth argument. -/
def Flagged (t : Fin 4 → ℚ) : Prop :=
  ∃ k : Fin 3, t k.succ = t 0 ∧ ∀ j : Fin 3, j ≠ k → t 0 < t j.succ

def OneInThree (b : Fin 3 → Bool) : Prop := ∃ k, ∀ j, b j = true ↔ j = k

/-- The Boolean minimum relation at the base point 0, with its flag pinned
to be active. All inactive entries have strictly positive values. -/
def PinnedMinimum (b : Fin 3 → Bool) : Prop :=
  ∃ t : Fin 4 → ℚ, Flagged t ∧ t 0 = 0 ∧
    ∀ j : Fin 3, (b j = true → t j.succ = 0) ∧ (b j = false → 0 < t j.succ)

theorem pinned_iff_oneInThree (b : Fin 3 → Bool) : PinnedMinimum b ↔ OneInThree b := by
  constructor
  · rintro ⟨t,⟨k,eq,higher⟩,zero,hb⟩
    refine ⟨k,fun j => ⟨fun active => ?_,fun eqj => ?_⟩⟩
    · by_contra ne
      have above := higher j ne
      rw [zero,(hb j).1 active] at above
      exact (lt_irrefl _ above)
    · subst j
      cases h : b k with
      | true => rfl
      | false =>
        have above := (hb k).2 h
        rw [eq,zero] at above
        exact (lt_irrefl _ above).elim
  · rintro ⟨k,hk⟩
    let t : Fin 4 → ℚ := Fin.cons (α := fun _ => ℚ) (0 : ℚ) (fun j => if b j then (0 : ℚ) else 1)
    have ts (j : Fin 3) : t j.succ = if b j then (0 : ℚ) else 1 := rfl
    refine ⟨t,⟨k,?_,?_⟩,rfl,fun j => ⟨fun hb => by simp [ts,hb],fun hb => by simp [ts,hb]⟩⟩
    · rw [ts,(hk k).mpr rfl]
      rfl
    · intro j ne
      have h := (hk j).not.mpr ne
      simp only [ts,Bool.not_eq_true] at *
      simp [h,t]

/-- Every temporal cut with a lower side L gives an operation with exact ties
on both halves. It preserves the flagged relation and the strict order. -/
theorem exact_cut_preserves (L : Set ℚ) (lower : IsLowerSet L) :
    ∃ p : ℚ → ℚ → ℚ,
      (∀ a ∈ L, ∀ b ∉ L, ∀ x y, p a x < p b y) ∧
      (∀ a ∈ L, ∀ b ∈ L, ∀ x y, p a x < p b y ↔ a < b) ∧
      (∀ a ∉ L, ∀ b ∉ L, ∀ x y, p a x < p b y ↔ x < y) ∧
      (∀ a ∈ L, ∀ x y, p a x = p a y) ∧
      (∀ a ∉ L, ∀ b ∉ L, ∀ y, p a y = p b y) ∧
      (∀ a b x y, a < b → x < y → p a x < p b y) ∧
      ∀ v w, Flagged v → Flagged w → Flagged (fun i => p (v i) (w i)) := by
  classical
  letI : DenselyOrdered (Set.Iio (0 : ℚ)) := ⟨fun a b hab => by
    obtain ⟨c,ac,cb⟩ := exists_between (show a.val < b.val from hab)
    exact ⟨⟨c,cb.trans b.property⟩,ac,cb⟩⟩
  letI : DenselyOrdered (Set.Ioi (0 : ℚ)) := ⟨fun a b hab => by
    obtain ⟨c,ac,cb⟩ := exists_between (show a.val < b.val from hab)
    exact ⟨⟨c,a.property.trans ac⟩,ac,cb⟩⟩
  letI : Nontrivial (Set.Iio (0 : ℚ)) :=
    ⟨⟨⟨-2,by decide⟩,⟨-1,by decide⟩,by decide⟩⟩
  letI : Nontrivial (Set.Ioi (0 : ℚ)) :=
    ⟨⟨⟨1,by decide⟩,⟨2,by decide⟩,by decide⟩⟩
  let lo := (Order.embedding_from_countable_to_dense ℚ (Set.Iio (0 : ℚ))).some
  let hi := (Order.embedding_from_countable_to_dense ℚ (Set.Ioi (0 : ℚ))).some
  let p (x y : ℚ) : ℚ := if x ∈ L then (lo x).val else (hi y).val
  have cross (a b x y : ℚ) (ha : a ∈ L) (hb : b ∉ L) : p a x < p b y := by
    simpa [p,ha,hb] using lt_trans (lo a).property (hi y).property
  have low (a b x y : ℚ) (ha : a ∈ L) (hb : b ∈ L) : p a x < p b y ↔ a < b := by
    simp [p,ha,hb]
  have high (a b x y : ℚ) (ha : a ∉ L) (hb : b ∉ L) : p a x < p b y ↔ x < y := by
    simp [p,ha,hb]
  refine ⟨p,fun a ha b hb x y => cross a b x y ha hb,fun a ha b hb x y => low a b x y ha hb,
    fun a ha b hb x y => high a b x y ha hb,fun _ ha _ _ => by simp [p,ha],
    fun _ ha _ hb _ => by simp [p,ha,hb],?_,?_⟩
  · intro a b x y ab xy
    by_cases ha : a ∈ L
    · by_cases hb : b ∈ L
      · exact (low _ _ _ _ ha hb).mpr ab
      · exact cross _ _ _ _ ha hb
    · exact (high _ _ _ _ ha (fun hb => ha (lower ab.le hb))).mpr xy
  · rintro v w ⟨k,eqV,minV⟩ ⟨j,eqW,minW⟩
    by_cases h : v 0 ∈ L
    · refine ⟨k,by simp [p,eqV,h],fun i ne => ?_⟩
      by_cases hl : v i.succ ∈ L
      · exact (low _ _ _ _ h hl).mpr (minV i ne)
      · exact cross _ _ _ _ h hl
    · have above (i : Fin 3) : v i.succ ∉ L := by
        by_cases e : i = k
        · simpa [e,eqV] using h
        · exact fun hl => h (lower (minV i e).le hl)
      exact ⟨j,by simp [p,above,h,eqW],fun i ne => (high _ _ _ _ h (above i)).mpr (minW i ne)⟩

private theorem thirdBit (a b : Bool) :
    (∃ z, PinnedMinimum ![a,b,z]) ↔ ¬ (a = true ∧ b = true) := by
  simp only [pinned_iff_oneInThree,OneInThree]
  revert a b
  decide

/-- One pinned constraint per vertex selects its colour. Three further pinned
constraints per edge prevent the endpoints from selecting a common colour.
Each has one fresh Boolean variable. -/
theorem colouring_iff_pinned {V E : Type} (src dst : E → V) :
    (∃ c : V → Fin 3, ∀ e, c (src e) ≠ c (dst e)) ↔
      ∃ (b : V → Fin 3 → Bool) (z : E → Fin 3 → Bool),
        (∀ x, PinnedMinimum (b x)) ∧ ∀ e i, PinnedMinimum ![b (src e) i,b (dst e) i,z e i] := by
  classical
  constructor
  · rintro ⟨c,proper⟩
    let b (x : V) (i : Fin 3) := decide (i = c x)
    have extra (e : E) (i : Fin 3) : ∃ z, PinnedMinimum ![b (src e) i,b (dst e) i,z] := by
      apply (thirdBit _ _).mpr
      rintro ⟨h₁,h₂⟩
      exact proper e ((of_decide_eq_true h₁).symm.trans (of_decide_eq_true h₂))
    choose z hz using extra
    exact ⟨b,z,fun x => (pinned_iff_oneInThree _).mpr ⟨c x,fun _ => decide_eq_true_iff⟩,hz⟩
  · rintro ⟨b,z,hb,hz⟩
    choose c hc using fun x => (pinned_iff_oneInThree _).mp (hb x)
    refine ⟨c,fun e same => ?_⟩
    let i := c (src e)
    exact (thirdBit _ _).mp ⟨z e i,hz e i⟩ ⟨(hc _ i).mpr rfl,(hc _ i).mpr same⟩

end Allen.MinimumLanguage

