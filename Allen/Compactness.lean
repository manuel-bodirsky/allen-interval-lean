module

public import Mathlib.Order.KonigLemma
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section

namespace Allen.Compactness
variable (G D : Type) [Group G] [MulAction G D]

def orbit (n : ℕ) : Setoid (Fin n → D) where
  r x y := ∃ g : G, ∀ i, g • x i = y i
  iseqv := {
    refl := fun x => ⟨1,fun i => one_smul G (x i)⟩
    symm := by
      rintro x y ⟨g,h⟩
      exact ⟨g⁻¹,fun i => by rw [← h i,inv_smul_smul]⟩
    trans := by
      rintro x y z ⟨g,h⟩ ⟨k,hk⟩
      exact ⟨k*g,fun i => by rw [mul_smul,h,hk]⟩ }

abbrev Orbits (n : ℕ) := Quotient (orbit G D n)

def Oligomorphic := ∀ n, Finite (Orbits G D n)

variable {D}
def project {i j : ℕ} (h : i ≤ j) (q : Orbits G D j) : Orbits G D i :=
  Quotient.map (fun v t => v (t.castLE h)) (by
    rintro _ _ ⟨g,hg⟩; exact ⟨g,fun t => hg (t.castLE h)⟩) q

/-- Compactness for a countable enumeration of inputs. At each finite prefix
the permitted partial assignments may depend on the prefix itself. -/
theorem compactness (olig : Oligomorphic G D)
    (good : (n : ℕ) → (Fin n → D) → Prop)
    (restrict : ∀ {i j} (h : i ≤ j) {v}, good j v → good i (fun t => v (t.castLE h)))
    (stable : ∀ {n v}, good n v → ∀ g : G, good n (fun t => g • v t))
    (localSol : ∀ n, ∃ v, good n v) :
    ∃ f : ℕ → D, ∀ n, good n (fun t => f t.val) := by
  classical
  let L (n : ℕ) := {q : Orbits G D n // ∃ v, good n v ∧ Quotient.mk _ v = q}
  letI (n : ℕ) : Finite (Orbits G D n) := olig n
  letI (n : ℕ) : Finite (L n) := Subtype.finite
  letI (n : ℕ) : Nonempty (L n) := by
    obtain ⟨v,hv⟩ := localSol n
    exact ⟨⟨Quotient.mk _ v,v,hv,rfl⟩⟩
  let proj {i j : ℕ} (h : i ≤ j) (q : L j) : L i := ⟨project G h q.val,by
    obtain ⟨v,hv,he⟩ := q.property
    exact ⟨_,restrict h hv,he ▸ rfl⟩⟩
  obtain ⟨branch,hb⟩ := exists_seq_forall_proj_of_forall_finite (α := L) (@proj)
    (by intro i q; apply Subtype.ext; obtain ⟨v,_,he⟩ := q.property
        change project G _ q.val = q.val
        rw [← he]; rfl)
    (by intro i j k hij hjk q; apply Subtype.ext
        obtain ⟨v,_,he⟩ := q.property
        change project G _ (project G _ q.val) = project G _ q.val
        rw [← he]; rfl)
    (fun _ _ => Set.toFinite _)
  let Rep (n : ℕ) := {v : Fin n → D // good n v ∧ Quotient.mk _ v = (branch n).val}
  have first : Nonempty (Rep 0) := by
    obtain ⟨v,hv,he⟩ := (branch 0).property
    exact ⟨⟨v,hv,he⟩⟩
  have liftRep (n : ℕ) (u : Rep n) : ∃ w : Rep (n+1), ∀ i, w.val i.castSucc = u.val i := by
    obtain ⟨v,hv,he⟩ := (branch (n+1)).property
    have hh := congrArg Subtype.val (hb (Nat.le_succ n))
    change project G _ (branch (n+1)).val = (branch n).val at hh
    rw [← he, ← u.property.2] at hh
    obtain ⟨g,hg⟩ := Quotient.exact hh
    let w (i : Fin (n+1)) := g • v i
    have hw : Quotient.mk (orbit G D _) w = (branch (n+1)).val :=
      (Quotient.sound (show (orbit G D _).r v w from ⟨g,fun _ => rfl⟩)).symm.trans he
    exact ⟨⟨w,stable hv g,hw⟩,hg⟩
  let seq : (n : ℕ) → Rep n := Nat.rec first.some (fun n u => (liftRep n u).choose)
  have succ (n : ℕ) (i : Fin n) : (seq (n+1)).val i.castSucc = (seq n).val i :=
    (liftRep n (seq n)).choose_spec i
  have compat {n k : ℕ} (h : n ≤ k) (t : Fin n) :
      (seq k).val (t.castLE h) = (seq n).val t := by
    induction h with
    | refl => rfl
    | step h ih => exact (succ _ (t.castLE h)).trans ih
  let f (i : ℕ) := (seq (i+1)).val ⟨i,Nat.lt_succ_self _⟩
  refine ⟨f,fun n => ?_⟩
  have H : (fun t : Fin n => f t.val) = (seq n).val := by
    funext t
    exact (compat (n := t.val+1) t.isLt ⟨t.val,Nat.lt_succ_self _⟩).symm
  rw [H]
  exact (seq n).property.1

end Allen.Compactness
