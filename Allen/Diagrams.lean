module

public import Allen.Geometry
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Allen
deriving instance Fintype for Atom

/-- An ordered pair of example intervals for each Allen atom. -/
def examplePair : Atom → (ℕ × ℕ) × (ℕ × ℕ)
  | .eqv => ((0,1),(0,1))
  | .fwd i => (![((0,1),(2,3)), ((0,1),(1,2)), ((0,2),(1,3)),
                   ((1,2),(0,3)), ((0,1),(0,2)), ((1,2),(0,2))] : Fin 6 → _) i
  | .rev i => (![((2,3),(0,1)), ((1,2),(0,1)), ((1,3),(0,2)),
                   ((0,3),(1,2)), ((0,2),(0,1)), ((0,2),(1,2))] : Fin 6 → _) i

def diagram (a : Atom) (s t : Bool) : Ordering :=
  cmp (endpoint (examplePair a).1 s) (endpoint (examplePair a).2 t)

theorem diagram_ext : ∀ a b, (∀ s t, diagram a s t = diagram b s t) → a = b := by decide +kernel
theorem example_type : ∀ a, atom (examplePair a).1 (examplePair a).2 = a := by decide +kernel
theorem example_valid : ∀ a, (examplePair a).1.1 < (examplePair a).1.2 ∧
    (examplePair a).2.1 < (examplePair a).2.2 := by decide +kernel

theorem cmp_congr_of_le {α β : Type} [LinearOrder α] [LinearOrder β]
    {a b : α} {c d : β} (hab : a ≤ b ↔ c ≤ d) (hba : b ≤ a ↔ d ≤ c) :
    cmp a b = cmp c d := by
  rcases lt_trichotomy a b with hl | rfl | hg
  · exact ((cmp_eq_lt_iff _ _).mpr hl).trans ((cmp_eq_lt_iff _ _).mpr
      (lt_of_not_ge (hba.not.mp (not_le_of_gt hl)))).symm
  · exact (cmp_self_eq_eq _).trans ((cmp_eq_eq_iff _ _).mpr
      (le_antisymm (hab.mp le_rfl) (hba.mp le_rfl))).symm
  · exact ((cmp_eq_gt_iff _ _).mpr hg).trans ((cmp_eq_gt_iff _ _).mpr
      (lt_of_not_ge (hab.not.mp (not_le_of_gt hg)))).symm

theorem diagram_fin : ∀ (x y : Interval (Fin (Fintype.card (Fin 2 × Bool)))) (s t : Bool),
    diagram (pairType x y) s t = cmp (endpoint x.val s) (endpoint y.val t) := by decide +kernel

theorem diagram_pair {α : Type} [LinearOrder α] (x y : Interval α) (s t : Bool) :
    diagram (pairType x y) s t = cmp (endpoint x.val s) (endpoint y.val t) := by
  let v : Fin 2 → Interval α := ![x,y]
  have h := compressed_pattern v
  calc
    _ = diagram (pairType (compressed v 0) (compressed v 1)) s t :=
      congrArg (fun a => diagram a s t) (pairType_congr h 0 1).symm
    _ = _ := diagram_fin _ _ _ _
    _ = _ := cmp_congr_of_le (h (0,s) (1,t)) (h (1,t) (0,s))

theorem type_self {α : Type} [LinearOrder α] (x : Interval α) : pairType x x = .eqv := by
  simp [pairType, atom, not_lt_of_ge x.property.le,
    ne_of_gt x.property]

theorem type_flip {α : Type} [LinearOrder α] (x y : Interval α) :
    pairType y x = flip (pairType x y) := by
  let v : Fin 2 → Interval α := ![x,y]
  have h := compressed_pattern v
  have H : ∀ a b : Interval (Fin (Fintype.card (Fin 2 × Bool))),
      pairType b a = flip (pairType a b) := by decide +kernel
  exact ((pairType_congr h 1 0).symm.trans (H _ _)).trans (congrArg flip (pairType_congr h 0 1))

theorem mem_triangles_iff_rat (t : Triangle) :
    t ∈ triangles ↔ ∃ x y z : I, (pairType x y,pairType y z,pairType x z) = t := by
  rw [mem_triangles]
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,rfl⟩
    let lift (u : ℕ × ℕ) (hu : u ∈ intervals) : I :=
      ⟨((u.1 : ℚ),(u.2 : ℚ)), Nat.cast_lt.mpr ((mem_intervals _).mp hu).1⟩
    have H (a b : ℕ × ℕ) (ha hb) : pairType (lift a ha) (lift b hb) = atom a b := by
      rcases a with ⟨l,r⟩; rcases b with ⟨s,t⟩
      simp only [pairType, lift, atom, Nat.cast_lt, Nat.cast_inj]
    exact ⟨lift x hx,lift y hy,lift z hz,by simp only [H]⟩
  · rintro ⟨x,y,z,rfl⟩
    let v : Fin 3 → I := ![x,y,z]
    let c := compressed v
    let u (i : Fin 3) : ℕ × ℕ := ((c i).val.1.val,(c i).val.2.val)
    have hu (i : Fin 3) : u i ∈ intervals := by
      apply (mem_intervals _).mpr
      exact ⟨(c i).property, lt_of_lt_of_le (c i).val.2.isLt (by decide)⟩
    have H (i j : Fin 3) : atom (u i) (u j) = pairType (v i) (v j) := by
      apply Eq.trans _ (pairType_congr (compressed_pattern v) i j)
      apply atom_congr <;> first | rfl | exact Fin.val_inj
    exact ⟨u 0,hu _,u 1,hu _,u 2,hu _,by simp only [H]; rfl⟩

end Allen
