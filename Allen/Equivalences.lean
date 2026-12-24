module

public import Allen.Host

@[expose] public section

namespace Allen
open Atom

def triangleTrans (m e : ℕ) :=
  triangles.all (fun (a,b,c) =>
    !(member m a && member m b && member m c && member e a && member e b) || member e c)

abbrev MaskRel (e : ℕ) (f : I → I) (x y : I) := member e (pairType (f x) (f y)) = true

private theorem flipMember (m : ℕ) (a : Atom) : member m (flip a) = member m a := by
  cases a <;> rfl

private theorem readTrans (m e : ℕ) : triangleTrans m e = true ↔
    ∀ a b c, (a,b,c) ∈ triangles → member m a = true → member m b = true →
      member m c = true → member e a = true → member e b = true → member e c = true := by
  rw [triangleTrans,List.all_eq_true]
  constructor
  · intro test a b c ht ha hb hc ea eb
    simpa [ha,hb,hc,ea,eb] using test (a,b,c) ht
  · rintro test ⟨a,b,c⟩ ht
    have H := test a b c ht
    change (!(member m a && member m b && member m c && member e a && member e b) || member e c) = true
    simp only [Bool.or_eq_true_iff,Bool.not_eq_true']
    grind


/-- Transitivity of a union of symmetric pair types on the actual image is
equivalent to the finite triangle test. Reflexivity and symmetry are automatic. -/
theorem equivalence_iff_triangles {p : Array Atom} (hp : p ∈ idem) {f : I → I}
    (can : CanonicalTable f (applyTable p)) (e : ℕ) :
    Equivalence (MaskRel e f) ↔ triangleTrans (mask p) e = true := by
  have hi := ((idempotent_iff_enumerated _).mpr ⟨p,hp,rfl⟩).2
  have fix (a) (ha : member (mask p) a = true) : applyTable p a = a := by
    obtain ⟨d,rfl⟩ := (mask_spec hp a).mp ha
    exact hi d
  constructor
  · intro eqv
    apply (readTrans ..).mpr
    intro a b c ht ha hb hc hea heb
    obtain ⟨x,y,z,ht⟩ := (mem_triangles_iff_rat _).mp ht
    obtain ⟨rfl,rfl,rfl⟩ := Prod.ext_iff.mp ht |>.imp_right Prod.ext_iff.mp
    have H := @eqv.trans x y z
    simp only [MaskRel,can,fix _ ha,fix _ hb,fix _ hc] at H
    exact H hea heb
  · intro test
    constructor
    · intro x; simp [MaskRel,type_self,member]
    · intro x y he
      simpa only [MaskRel,type_flip (f x) (f y),flipMember] using he
    · intro x y z hxy hyz
      have inside (u v : I) : member (mask p) (pairType (f u) (f v)) = true :=
        (mask_spec hp _).mpr ⟨_,(can u v).symm⟩
      exact (readTrans ..).mp test _ _ _ ((mem_triangles_iff_rat _).mpr ⟨f x,f y,f z,rfl⟩)
        (inside x y) (inside y z) (inside x z) hxy hyz

theorem equivMasks_spec {p : Array Atom} (hp : p ∈ idem) {f : I → I}
    (can : CanonicalTable f (applyTable p)) (e : ℕ) :
    e ∈ equivMasks (mask p) ↔ e < 64 ∧ e ≠ 0 ∧ e ≠ mask p ∧ (e &&& mask p) = e ∧
      Equivalence (MaskRel e f) := by
  rw [equivalence_iff_triangles hp can]
  simp [equivMasks,triangleTrans,and_assoc]

/-- Partition the masks by the two numerical invariants in the host table.
The numbers of oriented atoms include equality. -/
def hostProfile (m : ℕ) := ((atoms.filter (member m)).length,(equivMasks m).length)

def profileClasses :=
  (images.map hostProfile).dedup.map (fun v => images.filter (fun m => hostProfile m == v))

theorem ten_profiles : profileClasses.length = 10 := by decide +kernel

theorem profile_partition :
    let classes := [[0],[1,4,8,16,32],[12],[13],[60],[61],[63],[28,44],[29,45],
                    [17,20,24,33,36,40]]
    profileClasses.all (fun c => classes.contains c) ∧ classes.all (fun c => profileClasses.contains c) := by
  decide +kernel

end Allen
