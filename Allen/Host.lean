module

public import Allen.Images
public import Allen.Decision

@[expose] public section

namespace Allen

abbrev CanonicalTable (f : I → I) (b : Atom → Atom) :=
  ∀ x y, pairType (f x) (f y) = b (pairType x y)

abbrev Uses (b : Atom → Atom) {V : Type} (x : V → I) :=
  ∀ i j, pairType (x i) (x j) ∈ Set.range b

/-- Amalgamation for the age given by an idempotent table. The two legs are
embeddings in the language of Allen atoms. Their images may intersect off the base. -/
theorem image_amalgamation {b : Atom → Atom} (hr : Realised b)
    (hi : ∀ a, b (b a) = b a) {U V W : Type} [Fintype W]
    (x : U → I) (y : V → I) (l : W → U) (r : W → V)
    (hx : Uses b x) (hy : Uses b y)
    (agree : ∀ i j, pairType (x (l i)) (x (l j)) = pairType (y (r i)) (y (r j))) :
    ∃ (x' : U → I) (y' : V → I), (∀ i, x' (l i) = y' (r i)) ∧
      (∀ i j, pairType (x' i) (x' j) = pairType (x i) (x j)) ∧
      (∀ i j, pairType (y' i) (y' j) = pairType (y i) (y j)) ∧
      Uses b (Sum.elim x' y') := by
  obtain ⟨f,hf⟩ := hr
  obtain ⟨e,he⟩ := (types_iff_orbit (x ∘ l) (y ∘ r)).mp agree
  have fix : ∀ a ∈ Set.range b, b a = a := fun _ ⟨a,ha⟩ => ha ▸ hi a
  refine ⟨f ∘ move e ∘ x,f ∘ y,fun i => congrArg f (he i),?_,?_,?_⟩
  · intro i j
    simp only [Function.comp_apply,hf,move_type,fix _ (hx i j)]
  · intro i j
    exact (hf _ _).trans (fix _ (hy i j))
  · intro i j
    cases i <;> cases j <;> exact ⟨_,(hf _ _).symm⟩

abbrev Samples (n : ℕ) := Fin n → Interval (Fin (Fintype.card (Fin n × Bool)))

/-- Test one basic relation against a proposed canonical table on finite order
patterns, even when its defining formula quantifies over all rational intervals. -/
def relationTest {n : ℕ} (φ : Formula (Fin n)) (b : Atom → Atom) :=
  decide (∀ v w : Samples n,
    (∀ i j, pairType (w i) (w j) = b (pairType (v i) (v j))) →
    φ.eval (asRat ∘ v) = true → φ.eval (asRat ∘ w) = true)

private theorem asRat_type {n : ℕ} (x y : Interval (Fin n)) :
    pairType (asRat x) (asRat y) = pairType x y := by
  apply atom_congr <;> first | exact Nat.cast_lt | exact Nat.cast_inj.trans Fin.val_inj

private theorem compression_orbit {V : Type} [Fintype V] (v : V → I) :
    ∃ e : ℚ ≃o ℚ, ∀ i, move e ((asRat ∘ compressed v) i) = v i :=
  (types_iff_orbit _ _).mp (fun i j => (asRat_type _ _).trans (pairType_congr (compressed_pattern v) i j))

private theorem orbit_invariant {V : Type} (φ : Formula V) {v w : V → I}
    {e : ℚ ≃o ℚ} (h : ∀ i, move e (v i) = w i) : φ.Holds v ↔ φ.Holds w := by
  simpa only [show move e ∘ v = w from funext h] using (φ.invariant e v).symm

theorem relationTest_spec {n : ℕ} (φ : Formula (Fin n)) {f : I → I} {b : Atom → Atom}
    (can : CanonicalTable f b) : relationTest φ b = true ↔ ∀ v, φ.Holds v → φ.Holds (f ∘ v) := by
  rw [relationTest,decide_eq_true_eq]
  constructor
  · intro test v hv
    let w := f ∘ v
    obtain ⟨α,hα⟩ := compression_orbit v
    obtain ⟨β,hβ⟩ := compression_orbit w
    have H (i j) : pairType (compressed w i) (compressed w j) =
        b (pairType (compressed v i) (compressed v j)) := by
      rw [pairType_congr (compressed_pattern w),pairType_congr (compressed_pattern v)]
      exact can _ _
    apply (orbit_invariant φ hβ).mp
    exact (φ.eval_spec _).mp (test _ _ H ((φ.eval_spec _).mpr ((orbit_invariant φ hα).mpr hv)))
  · intro preserve v w hw hv
    let x := asRat ∘ v
    have same : ∀ i j, pairType ((f ∘ x) i) ((f ∘ x) j) = pairType ((asRat ∘ w) i) ((asRat ∘ w) j) := by
      intro i j
      simp only [Function.comp_apply,x,can,asRat_type,hw]
    obtain ⟨e,he⟩ := (types_iff_orbit _ _).mp same
    exact (φ.eval_spec _).mpr ((orbit_invariant φ he).mp (preserve _ ((φ.eval_spec _).mp hv)))

def reductTables (s : AllenCSP.Sig) [Fintype s.Symbol]
    (F : (r : s.Symbol) → Formula (Fin (s.arity r))) :=
  tables.filter fun p => decide (∀ r, relationTest (F r) (applyTable p) = true)

/-- The filtered search is exact for endomorphisms of the supplied reduct. -/
theorem reductTables_spec {s : AllenCSP.Sig} [Fintype s.Symbol]
    (F : (r : s.Symbol) → Formula (Fin (s.arity r))) (b : Atom → Atom) :
    (∃ f, CanonicalTable f b ∧ AllenCSP.Hom (foReduct s F) (foReduct s F) f) ↔
      ∃ p ∈ reductTables s F, applyTable p = b := by
  constructor
  · rintro ⟨f,can,endo⟩
    obtain ⟨p,hp,rfl⟩ := (realised_iff_enumerated b).mp ⟨f,can⟩
    refine ⟨p,List.mem_filter.mpr ⟨hp,decide_eq_true (fun r => ?_)⟩,rfl⟩
    exact (relationTest_spec _ can).mpr (endo r)
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨ht,hs⟩ := List.mem_filter.mp hp
    obtain ⟨f,can⟩ := (realised_iff_enumerated _).mpr ⟨p,ht,rfl⟩
    exact ⟨f,can,fun r => (relationTest_spec (F r) can).mp ((of_decide_eq_true hs) r)⟩

end Allen
