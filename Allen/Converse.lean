module

public import Allen.HostLimit
public import Allen.BasicSolver

@[expose] public section

namespace Allen
open Function
variable {s : AllenCSP.Sig} {V : Type}

def truth : Formula V := .ex (.eqv none none)
private theorem truth_spec (v : V → I) : truth.Holds v :=
  ⟨(⟨(0,1),by decide⟩ : I),rfl⟩

def allOf (l : List (Formula V)) : Formula V := l.foldr Formula.conj truth
def anyOf (l : List (Formula V)) : Formula V := .neg (allOf (l.map Formula.neg))

private theorem all_spec (l : List (Formula V)) (v : V → I) :
    (allOf l).Holds v ↔ ∀ φ ∈ l, φ.Holds v := by
  induction l with
  | nil => simp [allOf,truth_spec]
  | cons φ l ih => simpa only [allOf,List.foldr_cons,Formula.Holds,List.forall_mem_cons] using (and_congr Iff.rfl ih)

private theorem any_spec (l : List (Formula V)) (v : V → I) :
    (anyOf l).Holds v ↔ ∃ φ ∈ l, φ.Holds v := by
  classical
  simp [anyOf,Formula.Holds,all_spec]

/-- A table denotes a finite disjunction of complete atomic diagrams. -/
noncomputable def formulaOfTable {n : ℕ} (T : DiagramTable n) : Formula (Fin n) :=
  anyOf (T.toList.map fun row => allOf (((List.finRange n).product (List.finRange n)).map
    (fun p => Formula.rel (row p.1 p.2) p.1 p.2)))

theorem formulaOfTable_spec {n : ℕ} (T : DiagramTable n) (v : Fin n → I) :
    (formulaOfTable T).Holds v ↔ inDiagram T pairType v := by
  classical
  let rowFormula (row : Fin n → Fin n → Atom) := allOf (((List.finRange n).product (List.finRange n)).map
    (fun p => Formula.rel (row p.1 p.2) p.1 p.2))
  have row_spec (row : Fin n → Fin n → Atom) : (rowFormula row).Holds v ↔
      (fun i j => pairType (v i) (v j)) = row := by
    dsimp only [rowFormula]
    rw [all_spec]
    constructor
    · intro h
      funext i j
      exact h _ (List.mem_map_of_mem (List.mem_product.mpr ⟨List.mem_finRange i,List.mem_finRange j⟩))
    · intro he φ hφ
      obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hφ
      exact congrFun (congrFun he i) j
  change (anyOf (T.toList.map rowFormula)).Holds v ↔ _
  rw [any_spec]
  constructor
  · rintro ⟨φ,hφ,hv⟩
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hφ
    change (fun i j => pairType (v i) (v j)) ∈ T
    rw [(row_spec row).mp hv]
    exact Finset.mem_toList.mp hr
  · intro hm
    exact ⟨_,List.mem_map_of_mem (Finset.mem_toList.mpr hm),(row_spec _).mpr rfl⟩

/-- A reduct of a homogeneous host preserves every automorphism of the host.
This formulation covers all arities and permits an infinite signature. -/
def HostInvariant {H : Set I} (C : AllenCSP.Template s (↥H)) :=
  ∀ (σ : (↥H) ≃ (↥H)), (∀ x y, pairType (σ x).val (σ y).val = pairType x.val y.val) →
    ∀ r t, C.rel r t ↔ C.rel r (σ ∘ t)

/-- Conversely, each listed host admits a fold from the full interval domain.
Pulling a host reduct back along this fold produces an FO interval reduct with
homomorphisms in both directions. In particular this recovers any core on the host. -/
theorem host_reduct_pullback {m : ℕ} (hm : m ∈ images) :
    ∃ H : Set I, HasMaskAge (fun x : H => x.val) m ∧ HomogeneousCopy (fun x : H => x.val) ∧
      ∀ (s : AllenCSP.Sig) (C : AllenCSP.Template s (↥H)), HostInvariant C →
        ∃ (F : (r : s.Symbol) → Formula (Fin (s.arity r))) (h : I → H),
          AllenCSP.Hom (foReduct s F) C h ∧ AllenCSP.Hom C (foReduct s F) Subtype.val := by
  classical
  obtain ⟨H,age,homog,h,b,can,fix⟩ := homogeneous_mask_map hm
  refine ⟨H,age,homog,?_⟩
  intro s C invariant
  let T (r : s.Symbol) : DiagramTable (s.arity r) :=
    Finset.univ.filter (fun row => ∃ v, C.rel r v ∧
      (fun i j => b (pairType (v i).val (v j).val)) = row)
  have inside (x y : H) : member m (pairType x.val y.val) = true := by
    let v : Fin 2 → ↥H := ![x,y]
    exact (age _ (Subtype.val ∘ v)).mp ⟨v,fun _ _ => rfl⟩ 0 1
  let pre (r : s.Symbol) : DiagramTable (s.arity r) :=
    Finset.univ.filter (fun row => (fun i j => b (row i j)) ∈ T r)
  refine ⟨fun r => formulaOfTable (pre r),h,?_,?_⟩
  · intro r t ht
    have hh := (formulaOfTable_spec _ _).mp ht
    have row := (Finset.mem_filter.mp hh).2
    obtain ⟨v,hv,he⟩ := (Finset.mem_filter.mp row).2
    have same : Agree Subtype.val Subtype.val v (h ∘ t) := by
      intro i j
      have eq := congrFun (congrFun he i) j
      exact (fix _ (inside _ _)).symm.trans (eq.trans (can _ _).symm)
    obtain ⟨σ,hσ,eq⟩ := homog _ v (h ∘ t) same
    have hp := (invariant σ hσ r v).mp hv
    rwa [show σ ∘ v = h ∘ t from funext eq] at hp
  · intro r t ht
    apply (formulaOfTable_spec _ _).mpr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,t,ht,rfl⟩⟩

end Allen
