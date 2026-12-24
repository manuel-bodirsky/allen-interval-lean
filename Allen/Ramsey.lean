module

public import Allen.FiniteCore
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Allen.Ramsey
open Filter

/-- Iterated largeness in the cofinite ultrafilter extension on the naturals.
The order of the coordinates matters. -/
def Large : (n : ℕ) → ((Fin n → ℕ) → Prop) → Prop
  | 0,P => P Fin.elim0
  | n+1,P => ∀ᶠ x in (hyperfilter ℕ : Filter ℕ), Large n (fun v => P (Fin.cons x v))

theorem mono {n : ℕ} {P Q : (Fin n → ℕ) → Prop} (h : ∀ v, P v → Q v) :
    Large n P → Large n Q := by
  induction n with
  | zero => exact h _
  | succ n ih => exact fun H => H.mono (fun x hx => ih (fun v => h _) hx)

theorem allLarge {T : Type} [Finite T] {n} (P : T → (Fin n → ℕ) → Prop)
    (h : ∀ i, Large n (P i)) : Large n (fun v => ∀ i, P i v) := by
  induction n with
  | zero => exact fun i => h i
  | succ n ih =>
    exact (eventually_all.mpr h).mono (fun x hx => ih (fun i v => P i (Fin.cons x v)) hx)

theorem largeExists {n} {P : (Fin n → ℕ) → Prop} (h : Large n P) : ∃ v, P v := by
  induction n with
  | zero => exact ⟨_,h⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := h.exists
    obtain ⟨v,hv⟩ := ih hx
    exact ⟨Fin.cons x v,hv⟩

private theorem topLarge (n : ℕ) : Large n (fun _ => True) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Eventually.of_forall (fun _ => ih)

theorem chooseColour {T : Type} [Finite T] {n} (c : (Fin n → ℕ) → T) :
    ∃ t, Large n (fun v => c v = t) := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    choose row hr using fun (x : ℕ) => ih (fun v => c (Fin.cons x v))
    obtain ⟨t,ht⟩ := Ultrafilter.eq_pure_of_finite ((hyperfilter ℕ).map row)
    have H : ∀ᶠ x in (hyperfilter ℕ : Filter ℕ), row x = t := by
      change row ⁻¹' ({t} : Set T) ∈ (hyperfilter ℕ)
      rw [← Ultrafilter.mem_map,ht]
      exact Set.mem_singleton t
    exact ⟨t,H.mono (fun x hx => hx ▸ hr x)⟩

theorem orderedLarge (n : ℕ) (lo : ℕ) :
    Large n (fun v => StrictMono v ∧ ∀ i, lo < v i) := by
  induction n generalizing lo with
  | zero => exact ⟨fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    have h : ∀ᶠ x in (hyperfilter ℕ : Filter ℕ), lo < x :=
      Nat.hyperfilter_le_atTop (eventually_gt_atTop lo)
    exact h.mono (fun x hx => mono (P := fun v => StrictMono v ∧ ∀ i, x < v i) (fun v hv => by
      constructor
      · intro i j
        induction i using Fin.cases <;> induction j using Fin.cases <;> simp [hv.2]
        exact fun h => hv.1 h
      · intro i
        induction i using Fin.cases with
        | zero => exact hx
        | succ i => exact hx.trans (hv.2 i)) (ih x))

/-- The ordered marginal of an iterated ultrafilter is the same iterated
ultrafilter on the selected coordinates. -/
theorem marginal {n k : ℕ} (e : Fin k → Fin n) (he : StrictMono e)
    (P : (Fin k → ℕ) → Prop) (h : Large k P) :
    Large n (fun v => P (v ∘ e)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa [Large,Subsingleton.elim (Fin.elim0 ∘ e) Fin.elim0] using h
    | succ k => exact (e 0).elim0
  | succ n ih =>
    cases k with
    | zero =>
      apply mono (P := fun _ => True) _ (topLarge _)
      intro v _
      exact (Subsingleton.elim (v ∘ e) Fin.elim0) ▸ h
    | succ k =>
      by_cases z : e 0 = 0
      · let e' (i : Fin k) := (e i.succ).pred (by
          have := he (show (0 : Fin (k+1)) < i.succ by exact Nat.zero_lt_succ _); rw [z] at this; exact ne_of_gt this)
        have eqe (i : Fin k) : (e' i).succ = e i.succ := Fin.succ_pred _ _
        have inc : StrictMono e' := by
          intro i j hij
          exact Fin.succ_lt_succ_iff.mp (by simpa only [eqe] using he (Fin.succ_lt_succ_iff.mpr hij))
        apply h.mono
        intro x hx
        apply mono _ (ih e' inc (fun v => P (Fin.cons x v)) hx)
        intro v hv
        have eqv : Fin.cons x v ∘ e = Fin.cons x (v ∘ e') := by
          funext i; induction i using Fin.cases with
          | zero => simp [z]
          | succ i => simp [← eqe i]
        change P (Fin.cons x v ∘ e)
        rw [eqv]
        exact hv
      · have nz (i : Fin (k+1)) : e i ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr z) (he.monotone (Fin.zero_le i)))
        let e' (i : Fin (k+1)) := (e i).pred (nz i)
        have eqe (i : Fin (k+1)) : (e' i).succ = e i := Fin.succ_pred _ _
        have inc : StrictMono e' := by
          intro i j hij
          exact Fin.succ_lt_succ_iff.mp (by simpa only [eqe] using he hij)
        apply Eventually.of_forall
        intro x
        apply mono _ (ih e' inc P h)
        intro v hv
        have eqv : Fin.cons x v ∘ e = v ∘ e' := by
          funext i; simp [← eqe i]
        change P (Fin.cons x v ∘ e)
        rw [eqv]
        exact hv

/-- Every finite colouring of increasing k-tuples has one colour admitting
arbitrarily long increasing chains homogeneous on all increasing k-subtuples. -/
theorem chainRamsey {T : Type} [Finite T] (k : ℕ) (c : (Fin k → ℕ) → T) :
    ∃ t, ∀ n : ℕ, ∃ v : Fin n → ℕ, StrictMono v ∧
      ∀ e : Fin k → Fin n, StrictMono e → c (v ∘ e) = t := by
  obtain ⟨t,ht⟩ := chooseColour c
  refine ⟨t,fun n => ?_⟩
  let E := {e : Fin k → Fin n // StrictMono e}
  have HH := allLarge (fun e : E => fun v => c (v ∘ e.val) = t)
    (fun e => marginal e.val e.property _ ht)
  let P (b : Bool) (v : Fin n → ℕ) := if b then StrictMono v else ∀ e : E, c (v ∘ e.val) = t
  have largeP (b : Bool) : Large n (P b) := by
    cases b
    · exact HH
    · exact mono (fun _ h => h.1) (orderedLarge n 0)
  obtain ⟨v,hv⟩ := largeExists (allLarge P largeP)
  exact ⟨v,hv true,fun e he => hv false ⟨e,he⟩⟩

end Allen.Ramsey
