module

public import Allen.Decision
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Allen
open Filter

private theorem large_colour {C : Type} [Finite C] (f : ℕ → C) :
    ∃ c, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = c := by
  obtain ⟨c,hc⟩ := Ultrafilter.eq_pure_of_finite ((hyperfilter ℕ).map f)
  refine ⟨c,?_⟩
  change f ⁻¹' ({c} : Set C) ∈ (hyperfilter ℕ)
  rw [← Ultrafilter.mem_map, hc]
  exact Set.mem_singleton c

/-- A single colour admits increasing monochromatic chains of every finite length. -/
theorem finite_monochromatic_chains {C : Type} [Finite C] (f : ℕ → ℕ → C) :
    ∃ c, ∀ n : ℕ, ∃ u : Fin n → ℕ, StrictMono u ∧ ∀ i j, i < j → f (u i) (u j) = c := by
  classical
  choose row hrow using fun i => large_colour (f i)
  obtain ⟨c,hc⟩ := large_colour row
  have H (n : ℕ) : ∃ u : Fin n → ℕ, (∀ i, row (u i) = c) ∧
      ∀ i j, i < j → u i < u j ∧ f (u i) (u j) = c := by
    induction n with
    | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨u,hu,hu'⟩ := ih
      have tailGood : ∀ i : Fin n, ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
          u i < j ∧ f (u i) j = c := fun i =>
        Filter.Eventually.and (Nat.hyperfilter_le_atTop (eventually_gt_atTop (u i))) ((hu i) ▸ hrow (u i))
      obtain ⟨t,ht,ht'⟩ := (hc.and (eventually_all.mpr tailGood)).exists
      refine ⟨Fin.snoc u t,?_,?_⟩
      · intro i
        induction i using Fin.lastCases <;> simp [hu,ht]
      · intro i j
        induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp [ht',Fin.castSucc_lt_last,not_lt_of_ge (Fin.le_last _)]
        exact hu' _ _
  exact ⟨c,fun n => by
    obtain ⟨u,_,h⟩ := H n
    exact ⟨u,fun i j hij => (h i j hij).1,fun i j hij => (h i j hij).2⟩⟩

def natInterval (l r : ℕ) (h : l < r) : I :=
  ⟨((l : ℚ),(r : ℚ)),Nat.cast_lt.mpr h⟩

/-- Every homomorphism from an FO interval reduct to a finite template can
be replaced by a constant homomorphism to that same template. -/
theorem constant_hom_of_finite {s : AllenCSP.Sig}
    (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {D : Type} [Finite D] {B : AllenCSP.Template s D} (h : I → D)
    (hh : AllenCSP.Hom (foReduct s F) B h) :
    ∃ c : D, AllenCSP.Hom (foReduct s F) B (fun _ => c) := by
  let colour (i j : ℕ) := if hl : i < j then h (natInterval i j hl) else h (natInterval 0 1 (by decide))
  obtain ⟨c,chains⟩ := finite_monochromatic_chains colour
  refine ⟨c,fun r t ht => ?_⟩
  obtain ⟨u,hu,hc⟩ := chains (Fintype.card (Fin (s.arity r) × Bool))
  let w (i : Fin (s.arity r)) := natInterval (u (compressed t i).val.1)
    (u (compressed t i).val.2) (hu (compressed t i).property)
  have pat : SamePattern (ends w) (ends t) := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    have H := compressed_pattern t (i,a) (j,b)
    cases a <;> cases b <;> exact Nat.cast_le.trans (hu.le_iff_le.trans H)
  obtain ⟨e,he⟩ := tuple_orbit pat
  have hw : (F r).Holds w := (Formula.invariant _ e _).mp ((funext he : move e ∘ w = t) ▸ ht)
  have one (i) : h (w i) = c := by
    simpa only [colour,dif_pos (hu (compressed t i).property),w] using hc _ _ (compressed t i).property
  simpa only [one] using hh r w hw

theorem finite_core_subsingleton {s : AllenCSP.Sig}
    (F : (r : s.Symbol) → Formula (Fin (s.arity r))) {D : Type} [Finite D]
    {B : AllenCSP.Template s D} {h : I → D} {g : D → I}
    (hh : AllenCSP.Hom (foReduct s F) B h) (hg : AllenCSP.Hom B (foReduct s F) g)
    (core : ∀ f : D → D, AllenCSP.Hom B B f → Function.Injective f) : Subsingleton D := by
  obtain ⟨c,hc⟩ := constant_hom_of_finite F h hh
  have ce : AllenCSP.Hom B B (fun _ => c) := fun r t ht => hc _ _ (hg r t ht)
  exact ⟨fun _ _ => core _ ce rfl⟩

/-- In the constant-endomorphism case each symbol has a fixed truth value on
the diagonal. The decision procedure is one list traversal. -/
def diagonalCheck {s : AllenCSP.Sig} (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    (d : I) {n : ℕ} (X : AllenCSP.Instance s n) :=
  X.all fun r => (F r.sym).eval (fun _ => d)

theorem diagonalCheck_spec {s : AllenCSP.Sig} (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    (d : I) (hd : AllenCSP.Hom (foReduct s F) (foReduct s F) (fun _ => d))
    {n : ℕ} (X : AllenCSP.Instance s n) :
    diagonalCheck F d X = true ↔ AllenCSP.Sat (foReduct s F) X := by
  constructor
  · intro test
    exact ⟨fun _ => d, fun r hr => (Formula.eval_spec _ _).mp (List.all_eq_true.mp test r hr)⟩
  · rintro ⟨v,hv⟩
    exact List.all_eq_true.mpr (fun r hr => (Formula.eval_spec _ _).mpr (hd _ _ (hv r hr)))

end Allen
