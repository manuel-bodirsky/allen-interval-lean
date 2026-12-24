module

public import Allen.Presentation

@[expose] public section

namespace Allen
open Order Function
variable {D E : Type}

abbrev OnePoint {H : Type} (e : H → I) := ∀ (V : Type) [Fintype V] (v w : V → H),
  Agree e e v w → ∀ x : H, ∃ y : H, Agree e e (extendVal v x) (extendVal w y)

theorem onePoint_homogeneous {H : Type} [Countable H] {e : H → I} (inj : Injective e)
    (ext : OnePoint e) : HomogeneousCopy e := by
  classical
  intro V _ v w hv
  let Good (p : Finset (H × H)) := ∀ a ∈ p, ∀ b ∈ p,
    pairType (e a.1) (e b.1) = pairType (e a.2) (e b.2)
  let start := Finset.univ.image (fun i => (v i,w i))
  have hs : Good start := by
    rintro a ha b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hb
    exact hv i l
  have add {p : Finset (H × H)} {a b : H} (hh : Agree e e
      (extendVal (fun t : p => t.val.1) a) (extendVal (fun t : p => t.val.2) b)) :
      Good (insert (a,b) p) := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hh none none
    · exact hh none (some ⟨_,hy⟩)
    · exact hh (some ⟨_,hx⟩) none
    · exact hh (some ⟨_,hx⟩) (some ⟨_,hy⟩)
  have fwd (p) (hp : Good p) (x : H) : ∃ y, Good (insert (x,y) p) := by
    obtain ⟨y,he⟩ := ext (↥p) (fun t => t.val.1) (fun t => t.val.2)
      (fun i l => hp _ i.property _ l.property) x
    exact ⟨y,add he⟩
  have bwd (p) (hp : Good p) (y : H) : ∃ x, Good (insert (x,y) p) := by
    obtain ⟨x,he⟩ := ext (↥p) (fun t => t.val.2) (fun t => t.val.1)
      (fun i l => (hp _ i.property _ l.property).symm) y
    exact ⟨x,add (fun i l => (he i l).symm)⟩
  have same (a b : H) : pairType (e a) (e b) = .eqv ↔ a=b := by
    constructor
    · intro he
      obtain ⟨o,ha,hb⟩ := pair_orbit (e a) (e b) (e a) (e a) (he.trans (type_self _).symm)
      exact inj (move_injective o (ha.trans hb.symm))
    · rintro rfl; exact type_self _
  obtain ⟨f,hf,finite⟩ := finite_back_and_forth Good start hs fwd bwd (by
    intro p hp a b a' b' ha hb
    have hh := hp _ ha _ hb
    exact (same _ _).symm.trans ((congrArg (· = Atom.eqv) hh).to_iff.trans (same _ _)))
  refine ⟨f,fun x y => ?_,fun i => hf _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  obtain ⟨p,hp,hi⟩ := finite 2 (![x,y] : Fin 2 → H)
  exact (hp _ (hi 0) _ (hi 1)).symm

end Allen
