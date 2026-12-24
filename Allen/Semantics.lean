module

public import Std

@[expose] public section

namespace AllenCSP

structure Sig where
  Symbol : Type
  arity : Symbol -> Nat

structure Template (s : Sig) (D : Type) where
  rel : (r : s.Symbol) -> (Fin (s.arity r) -> D) -> Prop

structure Constraint (s : Sig) (n : Nat) where
  sym : s.Symbol
  scope : Fin (s.arity sym) -> Fin n

abbrev Instance (s : Sig) (n : Nat) := List (Constraint s n)

variable {s : Sig} {D E : Type} {n : Nat}

def Solves (A : Template s D) (I : Instance s n)
    (v : Fin n -> D) : Prop :=
  forall c, List.Mem c I -> A.rel c.sym (fun i => v (c.scope i))

def Sat (A : Template s D) (I : Instance s n) : Prop :=
  Exists (Solves A I)

def Hom (A : Template s D) (B : Template s E) (h : D -> E) : Prop :=
  forall r t, A.rel r t -> B.rel r (fun i => h (t i))

theorem sat_map {A : Template s D} {B : Template s E} {h : D -> E}
    (hh : Hom A B h) {I : Instance s n} (hs : Sat A I) : Sat B I := by
  cases hs with
  | intro v hv =>
    exact Exists.intro (fun x => h (v x)) (fun c hc => hh _ _ (hv c hc))

theorem sat_iff_of_homs {A : Template s D} {B : Template s E}
    {h : D -> E} {g : E -> D} (ab : Hom A B h) (ba : Hom B A g)
    (I : Instance s n) : Sat A I <-> Sat B I :=
  Iff.intro (sat_map ab) (sat_map ba)

end AllenCSP
