module

public import Allen.BasicSolver
public import Allen.Decision
public import Allen.PP

@[expose] public section

namespace Allen.Examples
open AllenCSP AllenCSP.PP

def arrow {n : ℕ} (a : Atom) (i j : Fin n) : Constraint basicSig n :=
  ⟨a,![i,j]⟩

/-- Two consecutive meets form a valid network. Requiring the last interval
to precede the first creates a strict endpoint cycle. -/
example : OrdHorn.intervalSolve (n := 3) basicRules
    [arrow (.fwd 1) 0 1,arrow (.fwd 1) 1 2] = true := by decide +kernel
example : OrdHorn.intervalSolve (n := 3) basicRules
    [arrow (.fwd 1) 0 1,arrow (.fwd 1) 1 2,arrow (.fwd 0) 2 0] = false := by decide +kernel

abbrev nullSig : Sig := ⟨Unit,fun _ => 0⟩
def someInterval : Formula (Fin 0) := .ex (.eqv none none)
def nullInstance : Instance nullSig 0 := [⟨(),Fin.elim0⟩]
example : decideSat nullSig (fun _ => someInterval) nullInstance = true := by decide +kernel
example : decideSat nullSig (fun _ => .neg someInterval) nullInstance = false := by decide +kernel

/-- A single four-place FO relation on intervals with a dimension-two
pp-construction of K₃. An ordered pair has colour 0 if its entries coincide,
colour 1 if the first precedes the second, and colour 2 otherwise. -/
abbrev edgeSig : Sig := ⟨Unit,fun _ => 4⟩

def col (t : Fin 2 → I) : Fin 3 :=
  if pairType (t 0) (t 1) = .eqv then 0 else
    if pairType (t 0) (t 1) = .fwd 0 then 1 else 2

def colourTest (x y : Fin 4) (c : Fin 3) : Formula (Fin 4) :=
  if c = 0 then .rel .eqv x y else if c = 1 then .rel (.fwd 0) x y else
    .conj (.neg (.rel .eqv x y)) (.neg (.rel (.fwd 0) x y))

def edgeFormula : Formula (Fin 4) :=
  let exclude (c : Fin 3) := Formula.neg (.conj (colourTest 0 1 c) (colourTest 2 3 c))
  .conj (exclude 0) (.conj (exclude 1) (exclude 2))

private theorem edgeFormula_spec (t : Fin 4 → I) :
    edgeFormula.Holds t ↔ col ![t 0,t 1] ≠ col ![t 2,t 3] := by
  simp [edgeFormula,colourTest,Formula.Holds,col]
  split_ifs <;> simp_all

def B : Template edgeSig I := foReduct edgeSig (fun _ => edgeFormula)

def pairBody : Body edgeSig (Local 2 0) :=
  ⟨[⟨(),![Sum.inl (false,0),Sum.inl (false,1),Sum.inl (true,0),Sum.inl (true,1)]⟩],[]⟩

theorem edge_spec (x y : Fin 2 → I) : Edge pairBody B x y ↔ col x ≠ col y := by
  have E := edgeFormula_spec (![x 0,x 1,y 0,y 1] : Fin 4 → I)
  have ex (u : Fin 2 → I) : ![u 0,u 1] = u := by funext i; fin_cases i <;> rfl
  change (∃ z : Fin 0 → I, pairBody.Holds B (joint x y z)) ↔ _
  have one (z : Fin 0 → I) : pairBody.Holds B (joint x y z) ↔
      edgeFormula.Holds ![x 0,x 1,y 0,y 1] := by
    simp [pairBody,Body.Holds,B,foReduct]
    apply iff_of_eq
    apply congrArg edgeFormula.Holds
    funext i; fin_cases i <;> rfl
  simp only [one,exists_const]
  simpa [ex] using E

def int (a b : ℕ) (h : a < b) : I := ⟨(a,b),Nat.cast_lt.mpr h⟩
def colours (c : Fin 3) : Fin 2 → I :=
  let x := int 0 1 (by decide)
  let y := int 2 3 (by decide)
  if c = 0 then ![x,x] else if c = 1 then ![x,y] else ![y,x]

theorem colours_spec : ∀ c, col (colours c) = c := by decide +kernel

def hardWitness : K3Witness edgeSig I B where
  d := 2
  positive := by decide
  k := 0
  body := pairBody
  embedColours := colours
  colour := col
  toPower := fun i j h => (edge_spec ..).mpr (by simpa only [colours_spec] using h)
  toK3 := fun _ _ h => (edge_spec ..).mp h

theorem concrete_hard_reduction {n m} (H : Graph n m) :
    ThreeColourable H ↔ Sat B (compile (expand H pairBody)) :=
  threeColouring_reduction hardWitness H

end Allen.Examples
