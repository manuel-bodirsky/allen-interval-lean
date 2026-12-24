module

public import Allen.CoreAge

@[expose] public section

namespace Allen
variable {s : AllenCSP.Sig}

/-- Relations specified by lists of complete binary diagrams. The interpretation
also makes sense on arbitrary sets carrying a labelling of ordered pairs. -/
abbrev DiagramTable (n : ℕ) := Finset (Fin n → Fin n → Atom)

def inDiagram {D : Type} {n : ℕ} (T : DiagramTable n) (net : D → D → Atom) (v : Fin n → D) :=
  (fun i j => net (v i) (v j)) ∈ T

/-- Eliminate quantifiers by retaining the complete finite order diagrams
whose rational representatives satisfy the input formula. -/
def diagramTable {n : ℕ} (φ : Formula (Fin n)) : DiagramTable n :=
  let samples : Finset (Fin n → Interval (Fin (Fintype.card (Fin n × Bool)))) := Finset.univ
  (samples.filter (fun v => φ.eval (asRat ∘ v))).image (fun v i j => pairType (v i) (v j))

private theorem ratType {k : ℕ} (x y : Interval (Fin k)) :
    pairType (asRat x) (asRat y) = pairType x y := by
  apply atom_congr <;> first | exact Nat.cast_lt | exact Nat.cast_inj.trans Fin.val_inj

theorem diagramTable_spec {n : ℕ} (φ : Formula (Fin n)) (v : Fin n → I) :
    inDiagram (diagramTable φ) pairType v ↔ φ.Holds v := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
    have H (i j) := congrFun (congrFun he i) j
    obtain ⟨e,he'⟩ := (types_iff_orbit (asRat ∘ w) v).mp
      (fun i j => (ratType _ _).trans (H i j))
    have valid := (φ.eval_spec _).mp (Finset.mem_filter.mp hw).2
    exact (show move e ∘ asRat ∘ w = v from funext he') ▸ (φ.invariant e _).mpr valid
  · intro hv
    let w := compressed v
    have pat := pairType_congr (compressed_pattern v)
    obtain ⟨e,he⟩ := (types_iff_orbit (asRat ∘ w) v).mp
      (fun i j => (ratType _ _).trans (pat i j))
    have hh : move e ∘ asRat ∘ w = v := funext he
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (φ.eval_spec _).mpr ((φ.invariant e _).mp (hh ▸ hv))⟩,funext (fun i => funext (pat i))⟩

def tableTemplate {D : Type} (net : D → D → Atom)
    (F : (r : s.Symbol) → Formula (Fin (s.arity r))) : AllenCSP.Template s D :=
  ⟨fun r => inDiagram (diagramTable (F r)) net⟩

private theorem solution_transport {D E : Type} (net : D → D → Atom) (net' : E → E → Atom)
    (F : (r : s.Symbol) → Formula (Fin (s.arity r))) {n : ℕ} (X : AllenCSP.Instance s n)
    (v : Fin n → D) (w : Fin n → E) (hw : ∀ i j, net (v i) (v j) = net' (w i) (w j)) :
    AllenCSP.Solves (tableTemplate net F) X v ↔ AllenCSP.Solves (tableTemplate net' F) X w := by
  have H (c : AllenCSP.Constraint s n) :
      (fun i j => net (v (c.scope i)) (v (c.scope j))) =
        (fun i j => net' (w (c.scope i)) (w (c.scope j))) := by
    funext i j; apply hw
  exact forall_congr' (fun c => forall_congr' (fun _ => by
    change _ ∈ diagramTable (F c.sym) ↔ _ ∈ diagramTable (F c.sym)
    rw [H]))

/-- Any two copies of the mask age give exactly the same finite CSP instances
for every fixed table language. The two domains can be different. -/
theorem mask_csp_transfer {D E : Type} {m : ℕ} {k : D → I} {j : E → I}
    (hk : HasMaskAge k m) (hj : HasMaskAge j m) (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {n : ℕ} (X : AllenCSP.Instance s n) :
    AllenCSP.Sat (tableTemplate (fun x y => pairType (k x) (k y)) F) X ↔
      AllenCSP.Sat (tableTemplate (fun x y => pairType (j x) (j y)) F) X := by
  have forward {A B : Type} {g : A → I} {h : B → I}
      (hg : HasMaskAge g m) (hh : HasMaskAge h m)
      (sat : AllenCSP.Sat (tableTemplate (fun x y => pairType (g x) (g y)) F) X) :
      AllenCSP.Sat (tableTemplate (fun x y => pairType (h x) (h y)) F) X := by
    obtain ⟨v,hv⟩ := sat
    have allowed := (hg _ (g ∘ v)).mp ⟨v,fun _ _ => rfl⟩
    obtain ⟨w,hw⟩ := (hh _ (g ∘ v)).mpr allowed
    exact ⟨w,(solution_transport _ _ F X v w (fun i j => (hw i j).symm)).mp hv⟩
  exact ⟨forward hk hj,forward hj hk⟩

/-- A fixed core embedding selects one computed mask for every instance of the
CSP, including instances with repeated variables or nullary constraints. -/
theorem reduce_to_mask (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {D : Type} {C : AllenCSP.Template s D} (h : I → D) (j : D → I)
    (hh : AllenCSP.Hom (foReduct s F) C h) (hj : AllenCSP.Hom C (foReduct s F) j)
    (core : ∀ u : D → D, AllenCSP.Hom C C u → Embeds C C u) :
    ∃ m ∈ images, (∃ k : D → I, HasMaskAge k m) ∧ ∀ (E : Type) (e : E → I), HasMaskAge e m →
      ∀ n (X : AllenCSP.Instance s n), AllenCSP.Sat (foReduct s F) X ↔
        AllenCSP.Sat (tableTemplate (fun x y => pairType (e x) (e y)) F) X := by
  obtain ⟨m,k,hm,hk,age⟩ := core_mask_age F h j hh hj core
  refine ⟨m,hm,⟨k,age⟩,fun E e he n X => ?_⟩
  rw [AllenCSP.sat_iff_of_homs hh hj X,← mask_csp_transfer age he F X]
  apply exists_congr
  intro v
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  exact (hk.2 c.sym _).trans (diagramTable_spec _ _).symm

end Allen
