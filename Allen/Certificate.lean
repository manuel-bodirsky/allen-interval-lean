module

public import Allen.Transfer
public import Mathlib.Data.List.ProdSigma

@[expose] public section

namespace Allen
variable {s : AllenCSP.Sig}

abbrev RelationLists (s : AllenCSP.Sig) := (r : s.Symbol) → List (Fin (s.arity r) → Fin (s.arity r) → Atom)

noncomputable def compileLists (F : (r : s.Symbol) → Formula (Fin (s.arity r))) : RelationLists s :=
  fun r => (diagramTable (F r)).toList

/-- All tests performed by an exhaustive table lookup on one constraint. A
row returns one Boolean per ordered pair of arguments. -/
def rowTests {n : ℕ} (T : RelationLists s) (c : AllenCSP.Constraint s n)
    (v : Fin n → Interval (Fin (2*n))) : List (List Bool) :=
  (T c.sym).map fun row => ((List.finRange (s.arity c.sym)).product (List.finRange (s.arity c.sym))).map fun p =>
    pairType (v (c.scope p.1)) (v (c.scope p.2)) == row p.1 p.2

def certificateCheck {n : ℕ} (T : RelationLists s) (X : AllenCSP.Instance s n)
    (v : Fin n → Interval (Fin (2*n))) : Bool :=
  X.all fun c => (rowTests T c v).any (fun row => row.all id)

private theorem checkedRow {n : ℕ} (T : RelationLists s) (c : AllenCSP.Constraint s n)
    (v : Fin n → Interval (Fin (2*n))) :
    ((rowTests T c v).any fun row => row.all id) = true ↔
      (fun i j => pairType (v (c.scope i)) (v (c.scope j))) ∈ T c.sym := by
  simp only [rowTests,List.any_map,List.any_eq_true]
  constructor
  · rintro ⟨row,hr,h⟩
    have H (i j : Fin (s.arity c.sym)) := List.all_eq_true.mp h _
      (List.mem_map_of_mem (List.mem_product.mpr ⟨List.mem_finRange i,List.mem_finRange j⟩))
    have he : (fun i j => pairType (v (c.scope i)) (v (c.scope j))) = row :=
      funext (fun i => funext (fun j => beq_iff_eq.mp (H i j)))
    rwa [he]
  · intro hm
    refine ⟨_,hm,List.all_eq_true.mpr ?_⟩
    intro b hb
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hb
    exact beq_iff_eq.mpr rfl

theorem certificateCheck_spec (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {n : ℕ} (X : AllenCSP.Instance s n) :
    AllenCSP.Sat (foReduct s F) X ↔ ∃ v, certificateCheck (compileLists F) X v = true := by
  rw [sat_iff_ranks]
  apply exists_congr
  intro v
  rw [certificateCheck,List.all_eq_true]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  rw [checkedRow,compileLists,Finset.mem_toList]
  apply (diagramTable_spec _ _).symm.trans
  change _ ∈ diagramTable (F c.sym) ↔ _ ∈ diagramTable (F c.sym)
  have he (i j) : pairType (asRat (v (c.scope i))) (asRat (v (c.scope j))) =
      pairType (v (c.scope i)) (v (c.scope j)) := by
    apply atom_congr <;> first | exact Nat.cast_lt | exact Nat.cast_inj.trans Fin.val_inj
  exact iff_of_eq (congrArg (· ∈ diagramTable (F c.sym)) (funext (fun i => funext (he i))))

def inspectionCount {n} (T : RelationLists s) (X : AllenCSP.Instance s n) (v : Fin n → Interval (Fin (2*n))) :=
  (X.map fun c => (rowTests T c v).flatten.length).sum

def relationCost (T : RelationLists s) (r : s.Symbol) := (T r).length * (s.arity r * s.arity r)

theorem inspection_count_eq {n} (T : RelationLists s) (X : AllenCSP.Instance s n) (v : Fin n → Interval (Fin (2*n))) :
    inspectionCount T X v = (X.map (fun c => relationCost T c.sym)).sum := by
  have plen {α β : Type} (x : List α) (y : List β) : (x.product y).length = x.length * y.length := List.length_product x y
  simp [inspectionCount,rowTests,relationCost,List.length_flatten,plen,Function.comp_def]

/-- For a fixed finite signature, the number of Allen atom comparisons is
bounded by one fixed constant times the number of input constraints. -/
theorem inspection_count_bound [Fintype s.Symbol] {n} (T : RelationLists s)
    (X : AllenCSP.Instance s n) (v : Fin n → Interval (Fin (2*n))) :
    inspectionCount T X v ≤ X.length * Finset.univ.sup (relationCost T) := by
  rw [inspection_count_eq]
  induction X with
  | nil => simp
  | cons c X ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (Finset.le_sup (Finset.mem_univ c.sym)) ih).trans_eq (Nat.add_comm ..)

def rankWidth (n : ℕ) := (2*n).log2+1

/-- Exact fixed-width encoding by 2n binary words. -/
def encodeCertificate {n : ℕ} (c : Fin n → Interval (Fin (2*n))) :
    Fin n → Bool → BitVec (rankWidth n) :=
  fun i s => BitVec.ofNat _ (endpoint (c i).val s).val

theorem encodeCertificate_injective (n : ℕ) : Function.Injective (@encodeCertificate n) := by
  intro a b hab
  have H (i : Fin n) (s : Bool) : endpoint (a i).val s = endpoint (b i).val s := by
    have he := congrArg BitVec.toNat (congrFun (congrFun hab i) s)
    apply Fin.ext
    have bound (z : Fin (2*n)) : z.val < 2^(rankWidth n) := z.isLt.trans Nat.lt_log2_self
    simpa only [encodeCertificate,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound _)] using he
  funext i
  exact Subtype.ext (Prod.ext (H i false) (H i true))

end Allen
