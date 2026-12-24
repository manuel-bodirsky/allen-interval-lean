module

public import Allen.Minimal

@[expose] public section

namespace Allen
open Function
variable {s : AllenCSP.Sig}

/-- Every realisable Allen table has idempotent fourth power. -/
theorem fourth_idempotent {b : Atom → Atom} (hr : Realised b) : ∀ a, b^[4] (b^[4] a) = b^[4] a := by
  obtain ⟨p,hp,rfl⟩ := (realised_iff_enumerated _).mp hr
  have H : tables.all (fun p => atoms.all fun a =>
      let t := (applyTable p)^[4]
      t (t a) == t a) = true := by decide +kernel
  have allAtoms : ∀ a : Atom, a ∈ atoms := by decide +kernel
  exact fun a => beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp H p hp) a (allAtoms a))

/-- Each realisation identifies a finite pattern age. Arity zero and tuples
with repetitions are included. -/
def HasMaskAge {D : Type} (j : D → I) (m : ℕ) :=
  ∀ (V : Type) [Fintype V] (v : V → I),
    (∃ w : V → D, ∀ i j', pairType (j (w i)) (j (w j')) = pairType (v i) (v j')) ↔
      ∀ i j', member m (pairType (v i) (v j')) = true

def Embeds {D E : Type} (A : AllenCSP.Template s D) (B : AllenCSP.Template s E) (j : D → E) :=
  Injective j ∧ ∀ r t, A.rel r t ↔ B.rel r (j ∘ t)

/-- The mask belongs to an actual canonical endomorphism of this reduct. -/
def WitnessMask (F : (r : s.Symbol) → Formula (Fin (s.arity r))) (m : ℕ) :=
  ∃ p ∈ idem, mask p = m ∧ ∃ f : I → I, CanonicalTable f (applyTable p) ∧
    AllenCSP.Hom (foReduct s F) (foReduct s F) f

theorem WitnessMask.mem_images {F : (r : s.Symbol) → Formula (Fin (s.arity r))} {m : ℕ}
    (w : WitnessMask F m) : m ∈ images := by
  obtain ⟨p,hp,e,_⟩ := w
  exact (mask_mem_images _).mpr ⟨p,hp,e⟩

/-- For any core homomorphically equivalent to an FO interval reduct, one can
choose an embedding into that reduct whose interval age is exactly one of the
21 computed ages. Only the embedding property of core endomorphisms is used. -/
theorem core_mask_age_certified (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {D : Type} {C : AllenCSP.Template s D} (h : I → D) (j : D → I)
    (hh : AllenCSP.Hom (foReduct s F) C h) (hj : AllenCSP.Hom C (foReduct s F) j)
    (core : ∀ u : D → D, AllenCSP.Hom C C u → Embeds C C u) :
    ∃ (m : ℕ) (k : D → I), WitnessMask F m ∧ Embeds C (foReduct s F) k ∧ HasMaskAge k m := by
  obtain ⟨g,b,localG,can⟩ := canonisation (j ∘ h)
  let f := g^[4]
  let d := b^[4]
  have can4 : CanonicalTable f d := canonical_iterate can 4
  have idem4 : ∀ a, d (d a) = d a := fourth_idempotent ⟨g,can⟩
  obtain ⟨p,hp,hp'⟩ := (idempotent_iff_enumerated d).mp ⟨⟨f,can4⟩,idem4⟩
  have maskD (a) : member (mask p) a = true ↔ a ∈ Set.range d := hp' ▸ mask_spec hp a
  let k := f ∘ j
  have hg := localG.preserves F (fun r t ht => hj r _ (hh r t ht))
  have homF : AllenCSP.Hom (foReduct s F) (foReduct s F) f := fun r t ht =>
    hg r _ (hg r _ (hg r _ (hg r t ht)))
  have homK : AllenCSP.Hom C (foReduct s F) k := fun r t ht => homF r _ (hj r t ht)
  have he := core (h ∘ k) (fun r t ht => hh r _ (homK r t ht))
  refine ⟨mask p,k,⟨p,hp,rfl,f,hp' ▸ can4,homF⟩,?_,?_⟩
  · exact ⟨fun _ _ H => he.1 (congrArg h H),
      fun r t => ⟨homK r t,fun ht => (he.2 r t).mpr (hh r _ ht)⟩⟩
  · intro V _ v
    constructor
    · rintro ⟨w,hw⟩ i j'
      exact (maskD _).mpr ⟨_,(can4 _ _).symm.trans (hw i j')⟩
    · intro hm
      have fix (i j' : V) : d (pairType (v i) (v j')) = pairType (v i) (v j') := by
        obtain ⟨a,ha⟩ := (maskD _).mp (hm i j')
        rw [← ha,idem4]
      let z := g^[3] ∘ v
      obtain ⟨α,β,H⟩ := localG V z
      let w (i : V) := h (move α (z i))
      have orbitW (i j' : V) : pairType (j (w i)) (j (w j')) = pairType (v i) (v j') := by
        calc
          _ = pairType (move β (j (w i))) (move β (j (w j'))) := (move_type ..).symm
          _ = pairType (g (z i)) (g (z j')) := congrArg₂ pairType (H i).symm (H j').symm
          _ = _ := (can4 (v i) (v j')).trans (fix i j')
      exact ⟨w,fun i j' => (can4 _ _).trans ((congrArg d (orbitW i j')).trans (fix i j'))⟩

theorem core_mask_age (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {D : Type} {C : AllenCSP.Template s D} (h : I → D) (j : D → I)
    (hh : AllenCSP.Hom (foReduct s F) C h) (hj : AllenCSP.Hom C (foReduct s F) j)
    (core : ∀ u : D → D, AllenCSP.Hom C C u → Embeds C C u) :
    ∃ (m : ℕ) (k : D → I), m ∈ images ∧ Embeds C (foReduct s F) k ∧ HasMaskAge k m := by
  obtain ⟨m,k,w,e,a⟩ := core_mask_age_certified F h j hh hj core
  exact ⟨m,k,w.mem_images,e,a⟩

end Allen
