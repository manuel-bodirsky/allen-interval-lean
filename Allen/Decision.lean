module

public import Allen.Reduct
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

@[expose] public section

namespace Allen

abbrev Bound (V : Type) [Fintype V] := Fintype.card (V × Bool)
abbrev Small (V : Type) [Fintype V] := V → Interval (Fin (Bound V))

private theorem rat_pattern {V : Type} [Fintype V] (v : V → I) :
    SamePattern (ends (asRat ∘ compressed v)) (ends v) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  have H := compressed_pattern v (i,a) (j,b)
  cases a <;> cases b <;> exact Nat.cast_le.trans H

theorem tuple_orbit {V : Type} [Fintype V] {v w : V → I}
    (h : SamePattern (ends v) (ends w)) :
    ∃ e : ℚ ≃o ℚ, ∀ i, move e (v i) = w i := by
  obtain ⟨e,he⟩ := samePattern_orbit h
  exact ⟨e,fun i => Subtype.ext (Prod.ext (he (i,false)) (he (i,true)))⟩

def agrees {V : Type} [Fintype V] [DecidableEq V]
    (v : V → I) (w : Small (Option V)) : Bool :=
  decide (∀ i j : V × Bool, ends v i ≤ ends v j ↔
    ends (fun x => asRat (w (some x))) i ≤ ends (fun x => asRat (w (some x))) j)

private theorem agrees_spec {V : Type} [Fintype V] [DecidableEq V]
    (v : V → I) (w : Small (Option V)) : agrees v w = true ↔
    SamePattern (ends v) (ends (fun x => asRat (w (some x)))) := by
  unfold agrees SamePattern
  exact decide_eq_true_iff

/-- At a quantifier, enumerate the endpoint ranks of the old variables together
with one witness. Agreement on old variables is a test on two finite orders. -/
def Formula.eval {V : Type} : Formula V → [Fintype V] → [DecidableEq V] → (V → I) → Bool
  | .eqv x y, _, _, v => decide (v x = v y)
  | .rel a x y, _, _, v => decide (pairType (v x) (v y) = a)
  | .neg φ, _, _, v => !(φ.eval v)
  | .conj φ ψ, _, _, v => φ.eval v && ψ.eval v
  | .ex φ, _, _, v => decide (∃ w : Small (Option _),
      agrees v w = true ∧ φ.eval (asRat ∘ w) = true)

theorem Formula.eval_spec {V : Type} (φ : Formula V) [Fintype V] [DecidableEq V] (v : V → I) :
    φ.eval v = true ↔ φ.Holds v := by
  revert v
  revert ‹DecidableEq V›
  revert ‹Fintype V›
  induction φ with
  | eqv => intros; simp only [eval,Holds,decide_eq_true_eq]
  | rel => intros; simp only [eval,Holds,decide_eq_true_eq]
  | neg φ ih =>
    intro _ _ u
    simpa [eval,Holds] using (not_congr (ih u))
  | conj φ ψ ih jh =>
    intro _ _ u
    simp only [eval,Holds,Bool.and_eq_true,ih,jh]
  | ex φ ih =>
    rename_i V
    intro finV deqV v
    simp only [eval,Holds,decide_eq_true_eq]
    constructor
    · rintro ⟨w,ha,hw⟩
      obtain ⟨e,he⟩ := tuple_orbit (v := v) (w := fun i => asRat (w (some i))) ((agrees_spec v w).mp ha)
      let x := move e.symm (asRat (w none))
      have compat : move e ∘ extendVal v x = asRat ∘ w := by
        funext i
        cases i with
        | none => exact move_symm _ _
        | some a => exact he a
      exact ⟨x,(φ.invariant e _).mp (compat ▸ (ih _).mp hw)⟩
    · rintro ⟨x,hx⟩
      let u := extendVal v x
      let w := compressed u
      have pat := rat_pattern u
      have ha : agrees v w = true := (agrees_spec _ _).mpr (by
        rintro ⟨i,a⟩ ⟨j,b⟩
        exact (pat (some i,a) (some j,b)).symm)
      obtain ⟨e,he⟩ := tuple_orbit (v := asRat ∘ w) (w := u) pat
      have compat : move e ∘ (asRat ∘ w) = u := funext he
      exact ⟨w,ha,(ih _).mpr ((φ.invariant e _).mp (compat ▸ hx))⟩

/-- The checker visits each input constraint once. Its relation evaluations use
only the scopes of the fixed signature, irrespective of the size of the instance. -/
def verify (s : AllenCSP.Sig) (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {n : ℕ} (X : AllenCSP.Instance s n) (c : Fin n → Interval (Fin (2*n))) : Bool :=
  X.all fun d => (F d.sym).eval (fun i => asRat (c (d.scope i)))

theorem verify_spec (s : AllenCSP.Sig) (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {n : ℕ} (X : AllenCSP.Instance s n) :
    AllenCSP.Sat (foReduct s F) X ↔ ∃ c, verify s F X c = true := by
  rw [sat_iff_ranks]
  apply exists_congr
  intro c
  simp only [verify,List.all_eq_true]
  exact ⟨fun h d hd => (Formula.eval_spec _ _).mpr (h d hd),
    fun h d hd => (Formula.eval_spec _ _).mp (h d hd)⟩

def decideSat (s : AllenCSP.Sig) (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {n : ℕ} (X : AllenCSP.Instance s n) : Bool :=
  decide (∃ c, verify s F X c = true)

theorem decideSat_spec (s : AllenCSP.Sig) (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {n : ℕ} (X : AllenCSP.Instance s n) :
    decideSat s F X = true ↔ AllenCSP.Sat (foReduct s F) X :=
  decide_eq_true_iff.trans (verify_spec s F X).symm

end Allen
