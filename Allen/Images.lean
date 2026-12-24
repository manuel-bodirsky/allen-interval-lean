module

public import Allen.Enumeration
public import Allen.Reduct

@[expose] public section

namespace Allen

/-- Two interval tuples are in the same orbit if and only if all their Allen
pair relations agree. Both directions include repeated coordinates. -/
theorem types_iff_orbit {V : Type} [Fintype V] (x y : V → I) :
    (∀ i j, pairType (x i) (x j) = pairType (y i) (y j)) ↔
      ∃ e : ℚ ≃o ℚ, ∀ i, move e (x i) = y i := by
  constructor
  · intro h
    have H : SamePattern (ends x) (ends y) := by
      rintro ⟨i,s⟩ ⟨j,t⟩
      have hh := congrArg (fun a => diagram a s t) (h i j)
      simp only [diagram_pair] at hh
      simpa only [ends, ← not_lt, ← cmp_eq_gt_iff] using congrArg (· ≠ Ordering.gt) hh |>.to_iff
    obtain ⟨e,he⟩ := samePattern_orbit H
    exact ⟨e,fun i => Subtype.ext (Prod.ext (he (i,false)) (he (i,true)))⟩
  · rintro ⟨e,h⟩ i j
    rw [← h i, ← h j, move_type]

/-- A tuple occurs, up to orbit, in the image of a canonical map with
idempotent table exactly when its pair types occur in the image of the table. -/
theorem image_age {V : Type} {b : Atom → Atom} {f : I → I}
    (can : ∀ x y, pairType (f x) (f y) = b (pairType x y))
    (idemB : ∀ a, b (b a) = b a) (v : V → I) :
    (∃ w : V → I, (∀ i, w i ∈ Set.range f) ∧
        ∀ i j, pairType (w i) (w j) = pairType (v i) (v j)) ↔
    ∀ i j, pairType (v i) (v j) ∈ Set.range b := by
  constructor
  · rintro ⟨w,hw,hv⟩ i j
    obtain ⟨x,hx⟩ := hw i
    obtain ⟨y,hy⟩ := hw j
    exact ⟨pairType x y, (can x y).symm.trans (hx ▸ hy ▸ hv i j)⟩
  · intro h
    refine ⟨f ∘ v,fun i => ⟨_,rfl⟩,fun i j => ?_⟩
    change pairType (f _) (f _) = _
    rw [can]
    obtain ⟨a,ha⟩ := h i j
    rw [← ha,idemB]

theorem distinct_tables : (tables.map (fun p => atoms.map (applyTable p))).Nodup := by decide +kernel
theorem distinct_idempotents : (idem.map (fun p => atoms.map (applyTable p))).Nodup := by decide +kernel

private theorem tested_mask : idem.all (fun p => atoms.all fun a =>
    member (mask p) a == (atoms.map (applyTable p)).contains a) = true := by decide +kernel

private theorem atoms_exhaustive : ∀ a : Atom, a ∈ atoms := by decide +kernel

theorem mask_spec {p : Array Atom} (hp : p ∈ idem) (a : Atom) :
    member (mask p) a = true ↔ a ∈ Set.range (applyTable p) := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp tested_mask p hp) a (atoms_exhaustive a)
  change (member (mask p) a == (atoms.map (applyTable p)).contains a) = true at H
  rw [beq_iff_eq.mp H, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨b,_,h⟩ => ⟨b,h⟩, fun ⟨b,h⟩ => ⟨b,atoms_exhaustive b,h⟩⟩

theorem mask_mem_images (m : ℕ) : m ∈ images ↔ ∃ p ∈ idem, mask p = m := by
  have allMasks : idem.all (fun p => images.contains (mask p)) = true := by decide +kernel
  have witnesses : images.all (fun m => idem.any (fun p => mask p == m)) = true := by decide +kernel
  constructor
  · intro hm
    obtain ⟨p,hp,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp witnesses m hm)
    exact ⟨p,hp,beq_iff_eq.mp eq⟩
  · rintro ⟨p,hp,rfl⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp allMasks p hp)

/-- The numerically listed masks classify actual ranges of actual canonical
maps. Each mask is attained, and the converse includes all rational maps. -/
theorem realised_mask_iff (m : ℕ) (hm : m < 64) :
    m ∈ images ↔ ∃ b : Atom → Atom, Realised b ∧ (∀ a, b (b a) = b a) ∧
      ∀ a, member m a = true ↔ a ∈ Set.range b := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := (mask_mem_images _).mp h
    obtain ⟨hr,hi⟩ := (idempotent_iff_enumerated _).mpr ⟨p,hp,rfl⟩
    exact ⟨_,hr,hi,mask_spec hp⟩
  · rintro ⟨b,hr,hi,hs⟩
    obtain ⟨p,hp,rfl⟩ := (idempotent_iff_enumerated _).mp ⟨hr,hi⟩
    have H (a : Atom) : member m a = member (mask p) a := by
      have hh := (hs a).trans (mask_spec hp a).symm
      cases h₁ : member m a <;> cases h₂ : member (mask p) a <;> simp_all
    have small : ∀ p ∈ idem, mask p < 64 := by
      have chk : idem.all (fun p => decide (mask p < 64)) = true := by decide +kernel
      intro q hq; exact of_decide_eq_true (List.all_eq_true.mp chk q hq)
    have inj : ∀ x y : Fin 64, (∀ i : Fin 6, member x.val (.fwd i) =
        member y.val (.fwd i)) → x = y := by decide +kernel
    have hh := inj ⟨m,hm⟩ ⟨mask p,small p hp⟩ (fun i => H (.fwd i))
    exact (mask_mem_images _).mpr ⟨p,hp,(congrArg Fin.val hh).symm⟩

end Allen
