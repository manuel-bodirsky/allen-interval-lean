module

public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# The ten homogeneous hosts for cores of interval reducts

An interval is a strictly increasing pair of rationals. A binary type is
equality, one of the six forward Allen relations (precedes, meets, overlaps,
during, starts, finishes), or its converse. Bit i of a host mask allows the
i-th forward relation and its converse. Equality is always allowed.

The first-order formulas below have no parameters. The local core hypothesis
says that on each finite tuple every endomorphism agrees with an automorphism.
The age assertion characterises exactly the finite interval diagrams occurring
in the host, including diagrams with repeated entries. Homogeneity extends
any isomorphism between finite substructures to an automorphism. For each
relation symbol the conclusion supplies a set of diagrams of its arity.
There are only finitely many such diagrams, so these give quantifier-free
definitions. The theorem concerns a supplied core and makes no complexity claim.
-/

namespace AllenCSP
structure Sig where
  Symbol : Type
  arity : Symbol -> Nat

structure Template (s : Sig) (D : Type) where
  rel : (r : s.Symbol) -> (Fin (s.arity r) -> D) -> Prop

variable {s : Sig} {D E : Type}
def Hom (A : Template s D) (B : Template s E) (h : D -> E) : Prop :=
  forall r t, A.rel r t -> B.rel r (fun i => h (t i))

end AllenCSP

namespace Allen
inductive Atom where
  | eqv | fwd (i : Fin 6) | rev (i : Fin 6)
  deriving DecidableEq, Repr
open Atom

/-- Reverse the order of the two arguments of an Allen relation. -/
def flip : Atom -> Atom
  | eqv => eqv
  | fwd i => rev i
  | rev i => fwd i

def atom {α : Type} [LT α] [DecidableLT α] [DecidableEq α] (x y : Prod α α) : Atom :=
  let (l,r) := x
  let (s,t) := y
  if r < s then fwd 0 else if t < l then rev 0
  else if r = s then fwd 1 else if t = l then rev 1
  else if l = s then
    if r < t then fwd 4 else if t < r then rev 4 else eqv
  else if r = t then (if s < l then fwd 5 else rev 5)
  else if l < s then (if r < t then fwd 2 else rev 3)
  else (if t < r then rev 2 else fwd 3)

abbrev Interval (α : Type) [LT α] := {p : α × α // p.1 < p.2}
abbrev I := Interval ℚ

abbrev pairType {α : Type} [LinearOrder α] (x y : Interval α) := atom x.val y.val

inductive Formula : Type → Type 1
  | eqv {V} (x y : V) : Formula V
  | rel {V} (a : Atom) (x y : V) : Formula V
  | neg {V} : Formula V → Formula V
  | conj {V} : Formula V → Formula V → Formula V
  | ex {V} : Formula (Option V) → Formula V

def extendVal {V D : Type} (v : V → D) (x : D) : Option V → D := Option.elim' x v

def Formula.Holds {V : Type} : Formula V → (V → I) → Prop
  | .eqv x y, v => v x = v y
  | .rel a x y, v => pairType (v x) (v y) = a
  | .neg φ, v => ¬φ.Holds v
  | .conj φ ψ, v => φ.Holds v ∧ ψ.Holds v
  | .ex φ, v => ∃ x, φ.Holds (extendVal v x)

def foReduct (s : AllenCSP.Sig) (F : (r : s.Symbol) → Formula (Fin (s.arity r))) :
    AllenCSP.Template s I := ⟨fun r => (F r).Holds⟩

variable {s : AllenCSP.Sig} {D E : Type}
structure RelAut (A : AllenCSP.Template s D) extends D ≃ D where
  rel : ∀ r t, A.rel r t ↔ A.rel r (toEquiv ∘ t)

def LocallyCore (C : AllenCSP.Template s D) :=
  ∀ f : D → D, AllenCSP.Hom C C f → ∀ (V : Type) [Fintype V] (v : V → D),
    ∃ σ : RelAut C, ∀ i, σ.toEquiv (v i) = f (v i)

abbrev Agree {V : Type} (k : D → I) (j : E → I) (v : V → D) (w : V → E) :=
  ∀ a b, pairType (k (v a)) (k (v b)) = pairType (j (w a)) (j (w b))

def member (m : Nat) : Atom -> Bool
  | eqv => true
  | fwd i | rev i => m.testBit i.val

def HasMaskAge {D : Type} (j : D → I) (m : ℕ) :=
  ∀ (V : Type) [Fintype V] (v : V → I),
    (∃ w : V → D, ∀ i j', pairType (j (w i)) (j (w j')) = pairType (v i) (v j')) ↔
      ∀ i j', member m (pairType (v i) (v j')) = true

def HomogeneousCopy (j : E → I) :=
  ∀ (V : Type) [Fintype V] (v w : V → E), Agree j j v w → ∃ σ : E ≃ E,
    (∀ x y, pairType (j (σ x)) (j (σ y)) = pairType (j x) (j y)) ∧ ∀ i, σ (v i) = w i

def hostRepresentatives : List ℕ := [0,1,12,13,60,61,63,28,29,17]

end Allen
/-- For a countable model-complete core supplied with homomorphisms both ways
to a parameter-free first-order reduct of the rational interval structure,
one of ten specified homogeneous interval hosts presents the entire core.
Each basic relation is a union of complete pair diagrams on that host. -/
theorem Allen.ten_host_presentation {s : AllenCSP.Sig} {D : Type} [Countable D]
    (F : (r : s.Symbol) → Allen.Formula (Fin (s.arity r)))
    (C : AllenCSP.Template s D) (h : Allen.I → D) (j : D → Allen.I)
    (hh : AllenCSP.Hom (Allen.foReduct s F) C h)
    (hj : AllenCSP.Hom C (Allen.foReduct s F) j) (lc : Allen.LocallyCore C) :
    ∃ m ∈ Allen.hostRepresentatives, ∃ H : Set Allen.I,
      Allen.HasMaskAge (fun x : H => x.val) m ∧
      Allen.HomogeneousCopy (fun x : H => x.val) ∧
      ∃ e : D ≃ H, ∀ r : s.Symbol,
        ∃ T : Set (Fin (s.arity r) → Fin (s.arity r) → Allen.Atom),
          ∀ t, C.rel r t ↔ (fun i j => Allen.pairType (e (t i)).val (e (t j)).val) ∈ T := by
  sorry
