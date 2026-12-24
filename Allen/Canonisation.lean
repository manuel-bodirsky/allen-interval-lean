module

public import Allen.Ramsey
public import Allen.Images

@[expose] public section

namespace Allen
open Atom

def liftInterval {k : ℕ} (u : Fin k → ℚ) (hu : StrictMono u) (x : Interval (Fin k)) : I :=
  ⟨(u x.val.1,u x.val.2),hu x.property⟩

def prototype (a : Atom) (s : Bool) : Interval (Fin 4) :=
  let p := if s then (examplePair a).2 else (examplePair a).1
  ⟨(Fin.ofNat 4 p.1,Fin.ofNat 4 p.2), by
    have H : ∀ a : Atom, ∀ s : Bool,
        let p := if s then (examplePair a).2 else (examplePair a).1
        Fin.ofNat 4 p.1 < Fin.ofNat 4 p.2 := by decide +kernel
    exact H a s⟩

def chainRat {k : ℕ} (x : Fin k) : ℚ := x.val
theorem chainRat_strict {k : ℕ} : StrictMono (@chainRat k) :=
  fun _ _ h => Nat.cast_lt.mpr h

def sample (a : Atom) (s : Bool) := liftInterval chainRat chainRat_strict (prototype a s)

private theorem sample_type (a : Atom) : pairType (sample a false) (sample a true) = a := by
  have H : ∀ a, pairType (prototype a false) (prototype a true) = a := by decide +kernel
  apply Eq.trans _ (H a)
  apply atom_congr <;> first | exact chainRat_strict.lt_iff_lt | exact chainRat_strict.injective.eq_iff

theorem pair_orbit (x y v w : I) (h : pairType x y = pairType v w) :
    ∃ e : ℚ ≃o ℚ, move e x = v ∧ move e y = w := by
  have pat : ∀ i j : Fin 2, pairType (![x,y] i) (![x,y] j) =
      pairType (![v,w] i) (![v,w] j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [type_self,h,type_flip x y,type_flip v w]
  obtain ⟨e,he⟩ := (types_iff_orbit _ _).mp pat
  exact ⟨e,he 0,he 1⟩

def palette (f : I → I) (u : Fin 4 → ℕ) (a : Atom) : Atom :=
  if hu : StrictMono u then
    let j (i : Fin 4) : ℚ := u i
    let hj : StrictMono j := fun _ _ h => Nat.cast_lt.mpr (hu h)
    pairType (f (liftInterval j hj (prototype a false))) (f (liftInterval j hj (prototype a true)))
  else eqv

/-- On each finite input, a single change of rational coordinates puts all
pair values of an arbitrary function on the same global table. -/
theorem finite_canonisation (f : I → I) : ∃ b : Atom → Atom,
    ∀ (V : Type) [Fintype V] (v : V → I), ∃ e : ℚ ≃o ℚ, ∀ i j,
      pairType (f (move e (v i))) (f (move e (v j))) = b (pairType (v i) (v j)) := by
  classical
  obtain ⟨b,hb⟩ := Ramsey.chainRamsey 4 (palette f)
  refine ⟨b,?_⟩
  intro V _ v
  let a (z : V × V) := pairType (v z.1) (v z.2)
  have alignment (z : V × V) := pair_orbit (sample (a z) false) (sample (a z) true)
      (v z.1) (v z.2) (sample_type _)
  choose align hx hy using alignment
  let J := (V × Bool) ⊕ ((V × V) × Fin 4)
  let pts : J → ℚ := Sum.elim (ends v) (fun zl => align zl.1 (chainRat zl.2))
  obtain ⟨u,hu,monoColour⟩ := hb (Fintype.card J)
  let q (l : J) : ℚ := u (ranks pts l)
  have pat : SamePattern pts q := fun i j =>
    (Nat.cast_le.trans (hu.le_iff_le.trans (ranks_le pts i j))).symm
  obtain ⟨e,he⟩ := samePattern_orbit pat
  refine ⟨e,fun i j => ?_⟩
  let z : V × V := (i,j)
  let slot (k : Fin 4) := ranks pts (.inr (z,k))
  have hs : StrictMono slot := fun i j hij =>
    (ranks_lt pts _ _).mpr ((align z).strictMono (chainRat_strict hij))
  let num (k : Fin 4) : ℚ := u (slot k)
  have hn : StrictMono num := fun _ _ h => Nat.cast_lt.mpr (hu (hs h))
  have eval (t : Interval (Fin 4)) : move e (move (align z) (liftInterval chainRat chainRat_strict t)) =
      liftInterval num hn t :=
    Subtype.ext (Prod.ext (he (.inr (z,t.val.1))) (he (.inr (z,t.val.2))))
  have H := congrFun (monoColour slot hs) (a z)
  simp only [palette,dif_pos (hu.comp hs)] at H
  have hx' := congrArg (move e) (hx z)
  have hy' := congrArg (move e) (hy z)
  exact (congrArg₂ (fun x y => pairType (f x) (f y)) (hx'.symm.trans (eval _))
    (hy'.symm.trans (eval _))).trans H

def Interpolates (g f : I → I) : Prop :=
  ∀ (V : Type) [Fintype V] (v : V → I), ∃ α β : ℚ ≃o ℚ, ∀ i, g (v i) = move β (f (move α (v i)))

/-- Unary canonisation on the full interval host. No assumption on f is
needed. The two order automorphisms work simultaneously on each finite input. -/
theorem canonisation (f : I → I) : ∃ (g : I → I) (b : Atom → Atom),
    Interpolates g f ∧ ∀ x y, pairType (g x) (g y) = b (pairType x y) := by
  obtain ⟨b,hb⟩ := finite_canonisation f
  obtain ⟨g,hg⟩ := network_realisation (fun x y => b (pairType x y)) (by
    intro v
    obtain ⟨e,he⟩ := hb _ v
    exact ⟨fun i => f (move e (v i)),he⟩)
  refine ⟨g,b,?_,hg⟩
  intro V _ v
  obtain ⟨α,hα⟩ := hb _ v
  obtain ⟨β,hβ⟩ := (types_iff_orbit (fun i => f (move α (v i))) (g ∘ v)).mp
    (fun i j => (hα i j).trans (hg _ _).symm)
  exact ⟨α,β,fun i => (hβ i).symm⟩

theorem Interpolates.preserves {g f : I → I} (h : Interpolates g f)
    {s : AllenCSP.Sig} (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    (hf : AllenCSP.Hom (foReduct s F) (foReduct s F) f) :
    AllenCSP.Hom (foReduct s F) (foReduct s F) g := by
  intro r t ht
  obtain ⟨α,β,he⟩ := h _ t
  change (F r).Holds (g ∘ t)
  rw [show g ∘ t = move β ∘ f ∘ move α ∘ t from funext he]
  exact ((F r).invariant β _).mpr (hf _ _ (((F r).invariant α t).mpr ht))

end Allen
