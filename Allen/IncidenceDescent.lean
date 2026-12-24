module

public import Allen.Minimal
public import Mathlib.Order.Filter.AtTopBot.Finset

@[expose] public section

namespace Allen.Incidence
open Filter Function
variable {s : AllenCSP.Sig}

def Occurs {n : ℕ} (pattern : Fin n → I) (S : Set I) :=
  ∃ x : Fin n → I, (∀ i, x i ∈ S) ∧ ∀ i j, pairType (x i) (x j) = pairType (pattern i) (pattern j)

/-- Finite avoidance of a pattern in images of endomorphisms gives one
endomorphism whose entire image omits it. The ultrafilter chooses one stable
Allen type for each input pair. Countable network realisation puts them all
in the rational intervals. -/
theorem finite_avoidance (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {n : ℕ} (pattern : Fin n → I)
    (avoid : ∀ S : Finset I, ∃ f : I → I, AllenCSP.Hom (foReduct s F) (foReduct s F) f ∧
      ¬Occurs pattern (f '' (S : Set I))) :
    ∃ f : I → I, AllenCSP.Hom (foReduct s F) (foReduct s F) f ∧ ¬Occurs pattern (Set.range f) := by
  classical
  choose f hom omits using avoid
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  have select (x y : I) : ∃ a : Atom, ∀ᶠ S in (U : Filter (Finset I)), pairType (f S x) (f S y) = a := by
    let val (S : Finset I) := pairType (f S x) (f S y)
    obtain ⟨a,ha⟩ := Ultrafilter.eq_pure_of_finite (U.map val)
    refine ⟨a,?_⟩
    change val ⁻¹' ({a} : Set Atom) ∈ U
    rw [← Ultrafilter.mem_map,ha]
    exact Set.mem_singleton a
  choose net hn using select
  have stable {k : ℕ} (v : Fin k → I) : ∀ᶠ S in (U : Filter (Finset I)),
      ∀ i j, pairType (f S (v i)) (f S (v j)) = net (v i) (v j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hn (v i) (v j)
  obtain ⟨g,hg⟩ := network_realisation net (fun v => by
    obtain ⟨S,hS⟩ := (stable v).exists
    exact ⟨f S ∘ v,hS⟩)
  refine ⟨g,?_,?_⟩
  · intro r v hv
    obtain ⟨S,hS⟩ := (stable v).exists
    obtain ⟨e,he⟩ := (types_iff_orbit (f S ∘ v) (g ∘ v)).mp
      (fun i j => (hS i j).trans (hg _ _).symm)
    have hh := hom S r v hv
    change (F r).Holds (g ∘ v)
    rw [← show move e ∘ f S ∘ v = g ∘ v from funext he]
    exact ((F r).invariant e _).mpr hh
  · rintro ⟨w,hw,hpat⟩
    choose v hv using hw
    let small : Finset I := Finset.univ.image v
    have incl : ∀ᶠ S in (U : Filter (Finset I)), small ⊆ S :=
      (Ultrafilter.of_le (atTop : Filter (Finset I))) (eventually_ge_atTop small)
    obtain ⟨S,hS,inc⟩ := ((stable v).and incl).exists
    apply omits S
    refine ⟨f S ∘ v,fun i => ⟨v i,inc (Finset.mem_image_of_mem v (Finset.mem_univ i)),rfl⟩,?_⟩
    intro i j
    exact (hS i j).trans ((hg _ _).symm.trans (by simpa only [hv] using hpat i j))

def vertices (S : Finset I) : Finset ℚ := S.image (fun e => e.val.1) ∪ S.image (fun e => e.val.2)

private theorem vertices_bound (S : Finset I) : (vertices S).card ≤ 2*S.card := by
  have h := Finset.card_union_le (S.image (fun e => e.val.1)) (S.image (fun e => e.val.2))
  have a : (S.image (fun e => e.val.1)).card ≤ S.card := Finset.card_image_le
  have b : (S.image (fun e => e.val.2)).card ≤ S.card := Finset.card_image_le
  unfold vertices
  omega

/-- Formal version of the finite descent and compactness step in the
incidence counting lemma. The growth assumption is needed only on finite
sets that still contain the designated configuration. -/
theorem endomorphism_of_endpoint_growth (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {n : ℕ} (pattern : Fin n → I)
    (grow : ∀ S : Finset I, Occurs pattern S → ∃ f : I → I,
      AllenCSP.Hom (foReduct s F) (foReduct s F) f ∧ (vertices S).card < (vertices (S.image f)).card) :
    ∃ f : I → I, AllenCSP.Hom (foReduct s F) (foReduct s F) f ∧ ¬Occurs pattern (Set.range f) := by
  classical
  apply finite_avoidance F pattern
  intro S
  let deficit (S : Finset I) := 2*S.card - (vertices S).card
  induction S using (measure deficit).wf.induction with
  | h S ih =>
    by_cases occ : Occurs pattern S
    · obtain ⟨f,hf,larger⟩ := grow S occ
      have decreases : deficit (S.image f) < deficit S := by
        have a := vertices_bound S
        have b := vertices_bound (S.image f)
        have c : (S.image f).card ≤ S.card := Finset.card_image_le
        dsimp [deficit]
        omega
      obtain ⟨g,hg,omits⟩ := ih (S.image f) decreases
      refine ⟨g ∘ f,fun r t ht => hg r _ (hf r t ht),?_⟩
      simpa only [Finset.coe_image,Set.image_image,Function.comp_def] using omits
    · exact ⟨id,fun _ _ x => x,by simpa using occ⟩

/-- In a minimal presentation on the full host, the previous growth
condition cannot hold for any finite interval pattern. -/
theorem minimal_blocks_growth (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    (minim : ∀ (f : I → I) (b : Atom → Atom), AllenCSP.Hom (foReduct s F) (foReduct s F) f →
      CanonicalTable f b → Surjective b)
    {n : ℕ} (pattern : Fin n → I) :
    ∃ S : Finset I, Occurs pattern S ∧ ∀ f : I → I, AllenCSP.Hom (foReduct s F) (foReduct s F) f →
      (vertices (S.image f)).card ≤ (vertices S).card := by
  classical
  by_contra! deny
  obtain ⟨f,hf,absent⟩ := endomorphism_of_endpoint_growth F pattern deny
  obtain ⟨w,hw⟩ := (minimal_iff_all_fullAge F).mp minim f hf _ pattern
  exact absent ⟨f ∘ w,fun i => ⟨w i,rfl⟩,hw⟩

end Allen.Incidence

