module

public import Allen.HostLimit

@[expose] public section

namespace Allen
open Function

/-- One mask for each row of the host table. The forward atom indices are
P, M, O, D, S, F in that order. -/
def hostRepresentatives : List ℕ := [0,1,12,13,60,61,63,28,29,17]

def representative : ℕ → ℕ
  | 4 | 8 | 16 | 32 => 1
  | 44 => 28
  | 45 => 29
  | 20 | 24 | 33 | 36 | 40 => 17
  | m => m

def Relabels (m n : ℕ) (b c : Atom → Atom) :=
  (∀ a, member m a = true → member n (b a) = true ∧ c (b a) = a) ∧
  (∀ a, member n a = true → member m (c a) = true ∧ b (c a) = a)

def checkRename (m n : ℕ) (p q : Array Atom) :=
  decide ((∀ a, member m a = true → member n (applyTable p a) = true ∧ applyTable q (applyTable p a) = a) ∧
    (∀ a, member n a = true → member m (applyTable q a) = true ∧ applyTable p (applyTable q a) = a))

private def renamePair : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (1, 1)
  | 4 => (42, 1)
  | 8 => (78, 1)
  | 12 => (23, 23)
  | 13 => (23, 23)
  | 16 => (114, 1)
  | 17 => (16, 16)
  | 20 => (57, 16)
  | 24 => (84, 130)
  | 28 => (29, 29)
  | 29 => (29, 29)
  | 32 => (120, 2)
  | 33 => (17, 5)
  | 36 => (64, 5)
  | 40 => (99, 5)
  | 44 => (75, 71)
  | 45 => (151, 150)
  | 60 => (30, 30)
  | 61 => (30, 30)
  | 63 => (32, 32)
  | _ => (0, 0)

theorem relabel_to_representative {m : ℕ} (hm : m ∈ images) :
    representative m ∈ hostRepresentatives ∧ representative m ∈ images ∧
      ∃ (b c : Atom → Atom), Realised b ∧ Realised c ∧ Relabels (representative m) m b c := by
  have check : images.all (fun m =>
      let w := renamePair m
      decide (representative m ∈ hostRepresentatives ∧ representative m ∈ images ∧
        w.1 < stageSize 6 ∧ w.2 < stageSize 6) &&
      checkRename (representative m) m (stageTable 6 w.1) (stageTable 6 w.2)) = true := by
    decide +kernel
  obtain ⟨a,test⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check m hm)
  obtain ⟨rep,im,i,j⟩ := of_decide_eq_true a
  exact ⟨rep,im,_,_,(realised_iff_enumerated _).mpr
    ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr i,rfl⟩,rfl⟩,
    (realised_iff_enumerated _).mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr j,rfl⟩,rfl⟩,
    by unfold Relabels; exact of_decide_eq_true test⟩

private theorem relabel_copy {m n : ℕ} {D : Type} {k : D → I}
    (hk : Injective k) (hm : HasMaskAge k m) (hh : HomogeneousCopy k)
    {b c : Atom → Atom} {f g : I → I}
    (hf : CanonicalTable f b) (hg : CanonicalTable g c) (ren : Relabels m n b c) :
    Injective (f ∘ k) ∧ HasMaskAge (f ∘ k) n ∧ HomogeneousCopy (f ∘ k) := by
  have inside (x y : D) : member m (pairType (k x) (k y)) = true := by
    let v : Fin 2 → D := ![x,y]
    exact (hm _ (k ∘ v)).mp ⟨v,fun _ _ => rfl⟩ 0 1
  have cancel (x y : D) : c (b (pairType (k x) (k y))) = pairType (k x) (k y) :=
    (ren.1 _ (inside _ _)).2
  have undo (x y : D) : c (pairType (f (k x)) (f (k y))) = pairType (k x) (k y) := by
    rw [hf,cancel]
  constructor
  · intro x y he
    have H := undo x y
    change f (k x) = f (k y) at he
    rw [he,type_self] at H
    exact hk ((pairType_eqv_iff _ _).mp (H.symm.trans (by simpa only [type_self] using undo x x)))
  constructor
  · intro V _ v
    constructor
    · rintro ⟨w,hw⟩ i j
      exact (hw i j) ▸ (hf _ _) ▸ (ren.1 _ (inside (w i) (w j))).1
    · intro ha
      have valid (i j) : member m (pairType (g (v i)) (g (v j))) = true := by
        rw [hg]; exact (ren.2 _ (ha i j)).1
      obtain ⟨w,hw⟩ := (hm _ (g ∘ v)).mpr valid
      refine ⟨w,fun i j => ?_⟩
      change pairType (f (k (w i))) (f (k (w j))) = _
      rw [hf,hw]
      exact (congrArg b (hg _ _)).trans (ren.2 _ (ha i j)).2
  · intro V _ x y same
    have old : Agree k k x y := fun i j =>
      (undo _ _).symm.trans ((congrArg c (same i j)).trans (undo _ _))
    obtain ⟨σ,hσ,he⟩ := hh V x y old
    exact ⟨σ,fun i j => (hf _ _).trans ((congrArg b (hσ _ _)).trans (hf _ _).symm),he⟩

/-- The selected mask can always be replaced by one of ten fixed
representatives. The relabelling acts on the basic pair relations, so the
resulting template is quantifier-free definable on that representative host. -/
theorem core_on_ten_hosts_certified {D : Type} [Countable D]
    (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {C : AllenCSP.Template s D} (h : I → D) (j : D → I)
    (hh : AllenCSP.Hom (foReduct s F) C h) (hj : AllenCSP.Hom C (foReduct s F) j)
    (lc : LocallyCore C) :
    ∃ m, WitnessMask F m ∧ representative m ∈ hostRepresentatives ∧ ∃ H : Set I, HasMaskAge (fun x : H => x.val) (representative m) ∧
      HomogeneousCopy (fun x : H => x.val) ∧ ∃ (b : Atom → Atom) (e : D ≃ ↥H),
      ∀ sym t, C.rel sym t ↔ (tableTemplate (fun x y : H => b (pairType x.val y.val)) F).rel sym (e ∘ t) := by
  obtain ⟨m,hm,_,transport⟩ := core_presentation_certified F h j hh hj lc
  obtain ⟨rep,im,b,c,⟨f,hf⟩,⟨g,hg⟩,ren⟩ := relabel_to_representative hm.mem_images
  obtain ⟨H,age,homog⟩ := homogeneous_mask im
  obtain ⟨inj,age',homog'⟩ := relabel_copy Subtype.val_injective age homog hf hg ren
  obtain ⟨e,he⟩ := transport (↥H) (f ∘ Subtype.val) inj age' homog'
  refine ⟨m,hm,rep,H,age,homog,b,e,fun sym t => ?_⟩
  simpa only [tableTemplate,inDiagram,Function.comp_apply,hf] using he sym t

theorem core_on_ten_hosts {D : Type} [Countable D]
    (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {C : AllenCSP.Template s D} (h : I → D) (j : D → I)
    (hh : AllenCSP.Hom (foReduct s F) C h) (hj : AllenCSP.Hom C (foReduct s F) j)
    (lc : LocallyCore C) :
    ∃ r ∈ hostRepresentatives, ∃ H : Set I, HasMaskAge (fun x : H => x.val) r ∧
      HomogeneousCopy (fun x : H => x.val) ∧ ∃ (b : Atom → Atom) (e : D ≃ ↥H),
      ∀ sym t, C.rel sym t ↔ (tableTemplate (fun x y : H => b (pairType x.val y.val)) F).rel sym (e ∘ t) := by
  obtain ⟨m,_,rep,H,age,homog,b,e,rels⟩ := core_on_ten_hosts_certified F h j hh hj lc
  exact ⟨_,rep,H,age,homog,b,e,rels⟩

theorem representatives_distinct_profiles :
    (hostRepresentatives.map hostProfile).Nodup ∧ hostRepresentatives.length = 10 := by decide +kernel

end Allen
