module

public import Allen.Transfer
public import Allen.PartialMaps

@[expose] public section

namespace Allen
open Function Order
variable {s : AllenCSP.Sig} {D E : Type}

structure RelAut (A : AllenCSP.Template s D) extends D ≃ D where
  rel : ∀ r t, A.rel r t ↔ A.rel r (toEquiv ∘ t)

def RelAut.trans {A : AllenCSP.Template s D} (f g : RelAut A) : RelAut A :=
  ⟨f.toEquiv.trans g.toEquiv,fun r t => (f.rel r t).trans (g.rel r _)⟩

def RelAut.id (A : AllenCSP.Template s D) : RelAut A := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
def RelAut.inv {A : AllenCSP.Template s D} (f : RelAut A) : RelAut A :=
  ⟨f.toEquiv.symm,fun r t => by simpa [Function.comp_def] using (f.rel r (f.toEquiv.symm ∘ t)).symm⟩

def LocallyCore (C : AllenCSP.Template s D) :=
  ∀ f : D → D, AllenCSP.Hom C C f → ∀ (V : Type) [Fintype V] (v : V → D),
    ∃ σ : RelAut C, ∀ i, σ.toEquiv (v i) = f (v i)

abbrev Agree {V : Type} (k : D → I) (j : E → I) (v : V → D) (w : V → E) :=
  ∀ a b, pairType (k (v a)) (k (v b)) = pairType (j (w a)) (j (w b))

def Aligns (A : AllenCSP.Template s D) (k : D → I) :=
  ∀ (V : Type) [Fintype V] (v w : V → D), Agree k k v w → ∃ σ : RelAut A, ∀ i, σ.toEquiv (v i) = w i

theorem locallyCore_aligns (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {C : AllenCSP.Template s D} (hc : LocallyCore C) {h : I → D} {k : D → I}
    (hh : AllenCSP.Hom (foReduct s F) C h) (hk : AllenCSP.Hom C (foReduct s F) k) : Aligns C k := by
  intro V _ v w same
  obtain ⟨e,he⟩ := (types_iff_orbit (k ∘ v) (k ∘ w)).mp same
  obtain ⟨α,hα⟩ := hc (h ∘ move e ∘ k) (fun r t ht => hh r _ (((F r).invariant e _).mpr (hk r t ht))) V v
  obtain ⟨β,hβ⟩ := hc (h ∘ k) (fun r t ht => hh r _ (hk r t ht)) V w
  refine ⟨α.trans β.inv,fun i => β.toEquiv.injective ?_⟩
  change β.toEquiv (β.toEquiv.symm (α.toEquiv (v i))) = β.toEquiv (w i)
  simpa only [Equiv.apply_symm_apply,hα,hβ,Function.comp_apply] using congrArg h (he i)

def Joint {V : Type} (A : AllenCSP.Template s D) (B : AllenCSP.Template s E)
    (k : D → I) (j : E → I) (v : V → D) (w : V → E) :=
  ∃ (α : RelAut A) (β : RelAut B), Agree k j (α.toEquiv ∘ v) (β.toEquiv ∘ w)

private theorem Joint.symm {V} {A : AllenCSP.Template s D} {B : AllenCSP.Template s E}
    {k : D → I} {j : E → I} {v : V → D} {w : V → E} (h : Joint A B k j v w) :
    Joint B A j k w v := by
  obtain ⟨α,β,h⟩ := h
  exact ⟨β,α,fun i l => (h i l).symm⟩

private theorem extendJoint {V : Type} [Fintype V] {m : ℕ} {A : AllenCSP.Template s D}
    {B : AllenCSP.Template s E} {k : D → I} {j : E → I} (ak : HasMaskAge k m) (aj : HasMaskAge j m)
    (al : Aligns B j) {v : V → D} {w : V → E} (hw : Joint A B k j v w) (a : D) :
    ∃ b : E, Joint A B k j (extendVal v a) (extendVal w b) := by
  obtain ⟨α,β,h⟩ := hw
  let x := α.toEquiv ∘ extendVal v a
  obtain ⟨y,hy⟩ := (aj _ (k ∘ x)).mpr ((ak _ (k ∘ x)).mp ⟨x,fun _ _ => rfl⟩)
  obtain ⟨γ,hγ⟩ := al _ (β.toEquiv ∘ w) (fun i => y (some i))
    (fun i l => (h i l).symm.trans (hy (some i) (some l)).symm)
  let δ := β.trans γ
  let b := δ.toEquiv.symm (y none)
  have he (i : Option V) : δ.toEquiv (extendVal w b i) = y i := by
    cases i with
    | none => exact δ.toEquiv.apply_symm_apply _
    | some i => exact hγ i
  exact ⟨b,α,δ,fun i l => (hy i l).symm.trans
    (congrArg₂ (fun p q => pairType (j p) (j q)) (he i).symm (he l).symm)⟩

theorem pairType_eqv_iff (x y : I) : pairType x y = .eqv ↔ x = y := by
  constructor
  · intro h
    obtain ⟨e,hx,hy⟩ := pair_orbit x y x x (h.trans (type_self x).symm)
    exact move_injective e (hx.trans hy.symm)
  · rintro rfl; exact type_self _

/-- Countable back-and-forth for two reducts presented by the same diagram
tables. Their embeddings can have different images in the interval domain. -/
theorem presentation_iso [Countable D] [Countable E]
    {A : AllenCSP.Template s D} {B : AllenCSP.Template s E} {k : D → I} {j : E → I}
    (ik : Injective k) (ij : Injective j) {m : ℕ} (ak : HasMaskAge k m) (aj : HasMaskAge j m)
    (ad : Aligns A k) (ae : Aligns B j)
    (tablesAgree : ∀ r v w, Agree k j v w → (A.rel r v ↔ B.rel r w)) :
    ∃ f : D ≃ E, ∀ r t, A.rel r t ↔ B.rel r (f ∘ t) := by
  classical
  let Good (p : Finset (D × E)) :=
    Joint A B k j (fun t : p => t.val.1) (fun t : p => t.val.2)
  let P := {p : Finset (D × E) // Good p}
  let empty : P := ⟨∅,RelAut.id _,RelAut.id _,fun (i : ↥(∅ : Finset (D × E))) => (Finset.notMem_empty i.val i.property).elim⟩
  have insertGood (p : P) (d : D) (e : E)
      (h : Joint A B k j (extendVal (fun t : p.val => t.val.1) d)
        (extendVal (fun t : p.val => t.val.2) e)) : Good (insert (d,e) p.val) := by
    obtain ⟨α,β,hh⟩ := h
    have lookup (t : ↥(insert (d,e) p.val)) : ∃ i : Option (↥p.val),
        extendVal (fun x : p.val => x.val.1) d i = t.val.1 ∧
        extendVal (fun x : p.val => x.val.2) e i = t.val.2 := by
      rcases Finset.mem_insert.mp t.property with he | hp
      · exact ⟨none,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
      · exact ⟨some ⟨t.val,hp⟩,rfl,rfl⟩
    choose i hi hj using lookup
    exact ⟨α,β,fun t u => by simpa only [Function.comp_apply,hi,hj] using hh (i t) (i u)⟩
  have forth (p : Finset (D × E)) (hp : Good p) (d : D) : ∃ e, Good (insert (d,e) p) := by
    obtain ⟨e,h⟩ := extendJoint ak aj ae hp d
    exact ⟨e,insertGood ⟨p,hp⟩ d e h⟩
  have back (p : Finset (D × E)) (hp : Good p) (e : E) : ∃ d, Good (insert (d,e) p) := by
    obtain ⟨d,h⟩ := extendJoint aj ak ad (Joint.symm hp) e
    exact ⟨d,insertGood ⟨p,hp⟩ d e h.symm⟩
  obtain ⟨f,_,many⟩ := finite_back_and_forth Good ∅ empty.property forth back (by
    intro p hp x y x' y' hm hn
    obtain ⟨α,β,hαβ⟩ := hp
    have he := hαβ ⟨(x,y),hm⟩ ⟨(x',y'),hn⟩
    change pairType (k (α.toEquiv x)) (k (α.toEquiv x')) =
      pairType (j (β.toEquiv y)) (j (β.toEquiv y')) at he
    have H := congrArg (· = Atom.eqv) he |>.to_iff
    simpa only [pairType_eqv_iff,ik.eq_iff,ij.eq_iff,α.toEquiv.injective.eq_iff,β.toEquiv.injective.eq_iff] using H)
  refine ⟨f,fun r v => ?_⟩
  obtain ⟨p,⟨α,β,he⟩,hp⟩ := many _ v
  exact ((α.rel r v).trans (tablesAgree r _ _ (fun i l =>
    he ⟨_,hp i⟩ ⟨_,hp l⟩))).trans (β.rel r (f ∘ v)).symm

theorem LocallyCore.embeds {C : AllenCSP.Template s D} (lc : LocallyCore C)
    (u : D → D) (hu : AllenCSP.Hom C C u) : Embeds C C u := by
  constructor
  · intro x y he
    obtain ⟨σ,hσ⟩ := lc u hu (Fin 2) (![x,y] : Fin 2 → D)
    exact σ.toEquiv.injective ((hσ 0).trans (he.trans (hσ 1).symm))
  · intro r t
    obtain ⟨σ,hσ⟩ := lc u hu _ t
    simpa only [show σ.toEquiv ∘ t = u ∘ t from funext hσ] using σ.rel r t

def HomogeneousCopy (j : E → I) :=
  ∀ (V : Type) [Fintype V] (v w : V → E), Agree j j v w → ∃ σ : E ≃ E,
    (∀ x y, pairType (j (σ x)) (j (σ y)) = pairType (j x) (j y)) ∧ ∀ i, σ (v i) = w i

/-- Each countable model-complete core of this reduct is isomorphic to the
diagram-table reduct of any countable homogeneous copy of its selected age. -/
theorem core_presentation_certified [Countable D] (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {C : AllenCSP.Template s D} (h : I → D) (j : D → I)
    (hh : AllenCSP.Hom (foReduct s F) C h) (hj : AllenCSP.Hom C (foReduct s F) j)
    (lc : LocallyCore C) :
    ∃ m, WitnessMask F m ∧ (∃ k : D → I, HasMaskAge k m) ∧
      ∀ (H : Type) [Countable H] (e : H → I), Injective e → HasMaskAge e m → HomogeneousCopy e →
      ∃ f : D ≃ H, ∀ r t, C.rel r t ↔ (tableTemplate (fun x y => pairType (e x) (e y)) F).rel r (f ∘ t) := by
  obtain ⟨m,k,hm,hk,ak⟩ := core_mask_age_certified F h j hh hj lc.embeds
  refine ⟨m,hm,⟨k,ak⟩,?_⟩
  intro H _ e ie ae homogeneous
  let B := tableTemplate (fun x y => pairType (e x) (e y)) F
  have align : Aligns B e := by
    intro V _ v w hw
    obtain ⟨σ,hσ,he⟩ := homogeneous _ v w hw
    refine ⟨⟨σ,fun r t => ?_⟩,he⟩
    change (fun i l => pairType (e (t i)) (e (t l))) ∈ _ ↔
      (fun i l => pairType (e (σ (t i))) (e (σ (t l)))) ∈ _
    simp only [hσ]
  apply presentation_iso hk.1 ie ak ae (locallyCore_aligns F lc hh (fun r t => (hk.2 r t).mp)) align
  intro r v w same
  have H := (hk.2 r v).trans (diagramTable_spec (F r) (k ∘ v)).symm
  apply H.trans
  change (fun i l => pairType (k (v i)) (k (v l))) ∈ _ ↔
    (fun i l => pairType (e (w i)) (e (w l))) ∈ _
  rw [funext (fun i => funext (same i))]

theorem core_presentation [Countable D] (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {C : AllenCSP.Template s D} (h : I → D) (j : D → I)
    (hh : AllenCSP.Hom (foReduct s F) C h) (hj : AllenCSP.Hom C (foReduct s F) j)
    (lc : LocallyCore C) :
    ∃ m ∈ images, (∃ k : D → I, HasMaskAge k m) ∧
      ∀ (H : Type) [Countable H] (e : H → I), Injective e → HasMaskAge e m → HomogeneousCopy e →
      ∃ f : D ≃ H, ∀ r t, C.rel r t ↔ (tableTemplate (fun x y => pairType (e x) (e y)) F).rel r (f ∘ t) := by
  obtain ⟨m,w,a,t⟩ := core_presentation_certified F h j hh hj lc
  exact ⟨m,w.mem_images,a,t⟩

end Allen
