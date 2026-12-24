module

public import Allen.Canonisation
public import Allen.Host
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

namespace Allen
open Function
variable {s : AllenCSP.Sig}

def FullAge (f : I → I) := ∀ (V : Type) [Fintype V] (v : V → I), ∃ w : V → I,
  ∀ i j, pairType (f (w i)) (f (w j)) = pairType (v i) (v j)

theorem canonical_iterate {f : I → I} {b : Atom → Atom} (can : CanonicalTable f b) (n : ℕ) :
    CanonicalTable (f^[n]) (b^[n]) := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    rw [iterate_succ_apply,iterate_succ_apply,ih,can,iterate_succ_apply]

theorem fullAge_iff_surj {f : I → I} {b : Atom → Atom} (can : CanonicalTable f b) :
    FullAge f ↔ Surjective b := by
  constructor
  · intro full a
    obtain ⟨x,y,hxy⟩ := example_realised a
    obtain ⟨w,hw⟩ := full _ (![x,y] : Fin 2 → I)
    exact ⟨_,(can (w 0) (w 1)).symm.trans ((hw 0 1).trans hxy)⟩
  · intro hs V _ v
    have inj : Injective b := Finite.injective_iff_surjective.mpr hs
    have per := (Function.injective_iff_iterate_factorial_card_eq_id).mp inj
    have helper (n : ℕ) (per' : b^[n+1] = id) : ∃ w : V → I, ∀ i j,
        pairType (f (w i)) (f (w j)) = pairType (v i) (v j) := by
      refine ⟨fun i => (f^[n]) (v i),fun i j => ?_⟩
      calc
        _ = pairType ((f^[n+1]) (v i)) ((f^[n+1]) (v j)) := by
          simp only [iterate_succ_apply']
        _ = _ := (canonical_iterate can (n+1) _ _).trans (congrFun per' _)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_ne_zero (Fintype.card Atom))
    apply helper n
    rw [hn] at per
    exact per

theorem Interpolates.fullAge {g f : I → I} (h : Interpolates g f) (hg : FullAge g) :
    FullAge f := by
  intro V _ v
  obtain ⟨w,hw⟩ := hg V v
  obtain ⟨α,β,hαβ⟩ := h V w
  refine ⟨move α ∘ w,fun i j => ?_⟩
  have H := hw i j
  rw [hαβ,hαβ,move_type] at H
  exact H

/-- On the full interval host, the minimality criterion applies to every FO
reduct, whether or not a core structure has already been chosen. -/
theorem minimal_iff_all_fullAge (F : (r : s.Symbol) → Formula (Fin (s.arity r))) :
    (∀ (f : I → I) (b : Atom → Atom), AllenCSP.Hom (foReduct s F) (foReduct s F) f →
      CanonicalTable f b → Surjective b) ↔
    ∀ f : I → I, AllenCSP.Hom (foReduct s F) (foReduct s F) f → FullAge f := by
  constructor
  · intro small f hf
    obtain ⟨g,b,hi,can⟩ := canonisation f
    exact hi.fullAge ((fullAge_iff_surj can).mpr (small g b (hi.preserves F hf) can))
  · intro full f b hf can
    exact (fullAge_iff_surj can).mp (full f hf)

def minimalTest (s : AllenCSP.Sig) [Fintype s.Symbol] (F : (r : s.Symbol) → Formula (Fin (s.arity r))) :=
  (reductTables s F).all fun p => decide (∀ a, ∃ t, applyTable p t = a)

theorem minimalTest_spec [Fintype s.Symbol] (F : (r : s.Symbol) → Formula (Fin (s.arity r))) :
    minimalTest s F = true ↔ ∀ f : I → I,
      AllenCSP.Hom (foReduct s F) (foReduct s F) f → FullAge f := by
  rw [← minimal_iff_all_fullAge F]
  constructor
  · intro h f b hf can
    obtain ⟨p,hp,rfl⟩ := (reductTables_spec F b).mp ⟨f,can,hf⟩
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  · intro h
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨f,can,hf⟩ := (reductTables_spec F _).mpr ⟨p,hp,rfl⟩
    exact decide_eq_true (h f _ hf can)

end Allen
