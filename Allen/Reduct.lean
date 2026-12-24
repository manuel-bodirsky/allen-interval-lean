module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Encodable
public import Allen.Geometry
public import Allen.Semantics
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Allen
open Order Order.PartialIso

/-- Homogeneity of the rational order with the initial finite partial map prescribed. -/
theorem extendPartial (p : Order.PartialIso ℚ ℚ) :
    ∃ e : ℚ ≃o ℚ, ∀ a b, (a,b) ∈ p.val → e a = b := by
  let D : ℚ ⊕ ℚ → Order.Cofinal (Order.PartialIso ℚ ℚ) :=
    Sum.elim (definedAtLeft ℚ) (definedAtRight ℚ)
  let J := idealOfCofinals p D
  let F a := funOfIdeal a J (cofinal_meets_idealOfCofinals p D (.inl a))
  let G b := invOfIdeal b J (cofinal_meets_idealOfCofinals p D (.inr b))
  have comp : ∀ a b, cmp a (G b).val = cmp (F a).val b := by
    intro a b
    obtain ⟨f,hf,ha⟩ := (F a).prop
    obtain ⟨g,hg,hb⟩ := (G b).prop
    obtain ⟨m,_,fm,gm⟩ := J.directed _ hf _ hg
    exact m.prop _ (fm ha) _ (gm hb)
  refine ⟨OrderIso.ofCmpEqCmp (fun a => (F a).val) (fun b => (G b).val) comp, ?_⟩
  intro a b hab
  obtain ⟨f,hf,ha⟩ := (F a).prop
  obtain ⟨m,_,fm,pm⟩ := J.directed _ hf _ (mem_idealOfCofinals p D)
  exact (cmp_eq_eq_iff _ _).mp ((m.prop _ (fm ha) _ (pm hab)).symm.trans (cmp_self_eq_eq a))

theorem samePattern_orbit {ι : Type} [Fintype ι] {x y : ι → ℚ} (h : SamePattern x y) :
    ∃ e : ℚ ≃o ℚ, ∀ i, e (x i) = y i := by
  let S := Finset.univ.image (fun i => (x i,y i))
  have good : ∀ a ∈ S, ∀ b ∈ S, cmp a.1 b.1 = cmp a.2 b.2 := by
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    rcases lt_trichotomy (x i) (x j) with hl | he | hg
    · exact ((cmp_eq_lt_iff _ _).mpr hl).trans ((cmp_eq_lt_iff _ _).mpr ((h.lt _ _).mp hl)).symm
    · exact ((cmp_eq_eq_iff _ _).mpr he).trans ((cmp_eq_eq_iff _ _).mpr ((h.eq _ _).mp he)).symm
    · exact ((cmp_eq_gt_iff _ _).mpr hg).trans ((cmp_eq_gt_iff _ _).mpr ((h.lt _ _).mp hg)).symm
  obtain ⟨e,he⟩ := extendPartial ⟨S,good⟩
  exact ⟨e, fun i => he _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

def move (e : ℚ ≃o ℚ) (x : I) : I :=
  ⟨(e x.val.1,e x.val.2),e.strictMono x.property⟩

@[simp] theorem move_symm (e : ℚ ≃o ℚ) (x : I) : move e (move e.symm x) = x := by
  apply Subtype.ext
  simp [move]

theorem move_injective (e : ℚ ≃o ℚ) : Function.Injective (move e) := by
  intro x y h
  have h₁ := congrArg (fun z : I => z.val.1) h
  have h₂ := congrArg (fun z : I => z.val.2) h
  exact Subtype.ext (Prod.ext (e.injective h₁) (e.injective h₂))

theorem move_type (e : ℚ ≃o ℚ) (x y : I) : pairType (move e x) (move e y) = pairType x y := by
  apply atom_congr <;> first | exact e.lt_iff_lt | exact e.injective.eq_iff

/-- Parameter-free relational first-order formulas. Free variables have type V. -/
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

theorem Formula.invariant {V : Type} (φ : Formula V) (e : ℚ ≃o ℚ) (v : V → I) :
    φ.Holds (move e ∘ v) ↔ φ.Holds v := by
  induction φ with
  | eqv => exact (move_injective e).eq_iff
  | rel => simp [Holds, Function.comp, move_type]
  | neg _ ih => exact not_congr (ih v)
  | conj _ _ ih jh => exact and_congr (ih v) (jh v)
  | ex φ ih =>
    have compat (x : I) : move e ∘ extendVal v x = extendVal (move e ∘ v) (move e x) := by
      funext a
      cases a <;> rfl
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨move e.symm z, (ih _).mp ?_⟩
      simpa only [compat, move_symm] using hz
    · rintro ⟨z,hz⟩
      exact ⟨move e z, (compat z) ▸ (ih _).mpr hz⟩

def foReduct (s : AllenCSP.Sig) (F : (r : s.Symbol) → Formula (Fin (s.arity r))) :
    AllenCSP.Template s I := ⟨fun r => (F r).Holds⟩

def asRat {k : ℕ} (x : Interval (Fin k)) : I :=
  ⟨((x.val.1.val : ℚ),(x.val.2.val : ℚ)), by exact Nat.cast_lt.mpr x.property⟩

/-- Exact finite certificate bound, including the empty variable set. -/
theorem sat_iff_ranks (s : AllenCSP.Sig) (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {n : ℕ} (X : AllenCSP.Instance s n) :
    AllenCSP.Sat (foReduct s F) X ↔
      ∃ cert : Fin n → Interval (Fin (2*n)),
        AllenCSP.Solves (foReduct s F) X (asRat ∘ cert) := by
  constructor
  · rintro ⟨v,hv⟩
    have hc : Fintype.card (Fin n × Bool) = 2*n := by simp [Nat.mul_comm]
    let c := compressed v
    let cert (i : Fin n) : Interval (Fin (2*n)) :=
      ⟨((c i).val.1.cast hc,(c i).val.2.cast hc),(c i).property⟩
    have pat : SamePattern (ends (asRat ∘ cert)) (ends v) := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      have hh := compressed_pattern v (i,a) (j,b)
      cases a <;> cases b <;> apply Iff.trans Nat.cast_le <;> exact hh
    obtain ⟨e,he⟩ := samePattern_orbit pat
    have ev (i : Fin n) : move e (asRat (cert i)) = v i :=
      Subtype.ext (Prod.ext (he (i,false)) (he (i,true)))
    refine ⟨cert, ?_⟩
    intro d hd
    apply ((F d.sym).invariant e _).mp
    change (F d.sym).Holds (fun i => move e (asRat (cert (d.scope i))))
    simpa only [ev,foReduct] using hv d hd
  · rintro ⟨cert,h⟩
    exact ⟨_,h⟩

end Allen
