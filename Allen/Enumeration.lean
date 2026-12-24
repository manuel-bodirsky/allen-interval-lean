module

public import Allen.Canonical

@[expose] public section

namespace Allen
open Atom

attribute [local instance] Fintype.decidableForallFintype

private theorem mem_atoms : ∀ a : Atom, a ∈ atoms := by decide +kernel
private theorem lookup_spec : ∀ a b c : Atom,
    permits (a,b,c) = true ↔ (a,b,c) ∈ triangles := fun a b c => (triangle_flag a b c).symm

def prefixOf (b : Atom → Atom) : ℕ → Array Atom
  | 0 => #[]
  | k+1 => (prefixOf b k).push (b (.fwd ⟨k % 6, Nat.mod_lt _ (by decide)⟩))

private theorem prefix_size (b : Atom → Atom) (k : ℕ) : (prefixOf b k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixOf, ih]

private theorem prefix_get (b : Atom → Atom) (k : ℕ) (i : Fin 6) (hi : i.val < k) :
    (prefixOf b k)[i.val]? = some (b (.fwd i)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : i.val < k
    · simpa [prefixOf, Array.getElem?_push, prefix_size, h, ne_of_lt h] using ih h
    · have he : i.val = k := by omega
      have hk : k < 6 := he ▸ i.isLt
      have hh : (⟨k % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = i := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt hk, he]
      rw [prefixOf, Array.getElem?_push, prefix_size, if_pos he, hh]

private theorem known_prefix (b : Atom → Atom) (k : ℕ)
    (he : b eqv = eqv) (hf : ∀ a, b (flip a) = flip (b a))
    (a : Atom) (h : known a ≤ k) : applyTable (prefixOf b k) a = b a := by
  cases a with
  | eqv => exact he.symm
  | fwd i => simp [applyTable,prefix_get b k i (by exact h)]
  | rev i =>
    change flip ((prefixOf b k)[i.val]?.getD eqv) = b (.rev i)
    rw [prefix_get b k i (by exact h)]
    exact (hf (fwd i)).symm

private theorem stages_six : stages 6 = tables := rfl

private theorem certsChecked : (List.range 6).all (fun k =>
    (List.range (stageSize k)).all (fun i => atoms.all (prefixCheck k i))) = true := by
  decide +kernel

theorem prefix_survives (b : Atom → Atom) (he : b eqv = eqv)
    (hf : ∀ a, b (flip a) = flip (b a)) (ht : MapsTriangles b)
    (k : ℕ) (hk : k ≤ 6) : prefixOf b k ∈ stages k := by
  induction k with
  | zero => simp [stages,stageSize,stageTable,prefixOf]
  | succ k ih =>
    obtain ⟨i,hi,heq⟩ := List.mem_map.mp (ih (by omega))
    let v := b (.fwd ⟨k % 6, Nat.mod_lt _ (by decide)⟩)
    have hq : (stageTable k i).push v = prefixOf b (k+1) := by rw [heq]; rfl
    have chk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      certsChecked k (List.mem_range.mpr (by omega))) i hi) v (atom_covered v)
    unfold prefixCheck at chk
    dsimp only at chk
    split at chk
    · obtain ⟨hj,eq⟩ := of_decide_eq_true chk
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr hj,eq.trans hq⟩
    · generalize H : readTriple (nextCert k i v) = t at chk
      obtain ⟨a,d,c⟩ := t
      obtain ⟨hpos,hneg⟩ := Bool.and_eq_true_iff.mp chk
      obtain ⟨hpos,hknown⟩ := Bool.and_eq_true_iff.mp hpos
      have hk' : max (known a) (max (known d) (known c)) ≤ k+1 := of_decide_eq_true hknown
      have good := (triangle_flag _ _ _).mp (ht _ ((triangle_flag _ _ _).mpr hpos))
      rw [hq, known_prefix b _ he hf a (by omega), known_prefix b _ he hf d (by omega),
        known_prefix b _ he hf c (by omega), good] at hneg
      contradiction

/-- Each listed table is a composition of triangle-preserving generators.
The closed checks verify the words on all thirteen inputs. -/
private def generators : List Nat := [157, 30, 40, 24, 27, 58, 77, 86, 3, 4, 5, 1, 114]
private def compositionWords : Array (List Nat) := #[
  [1, 157, 114],
  [1],
  [3, 3],
  [3],
  [4],
  [5],
  [157, 5, 157, 5],
  [3, 3, 86],
  [3, 86],
  [4, 86],
  [5, 86],
  [157, 5, 77, 157],
  [1, 77],
  [3, 77, 24],
  [3, 86, 77],
  [157, 4, 157],
  [5, 86, 77],
  [157, 5, 157],
  [3, 77, 27],
  [3, 77],
  [4, 77],
  [5, 77],
  [157, 5, 86, 157],
  [24, 157, 27, 157],
  [24],
  [24, 157, 24, 157],
  [27, 157, 27, 157],
  [27],
  [27, 157, 24, 157],
  [157, 27, 157],
  [30],
  [157, 24, 157],
  [],
  [24, 157, 27, 40, 157],
  [24, 40],
  [24, 157, 24, 40, 157],
  [27, 157, 27, 40, 157],
  [27, 40],
  [27, 157, 24, 40, 157],
  [157, 27, 40, 157],
  [40],
  [157, 24, 40, 157],
  [58, 1],
  [58, 3],
  [58, 4],
  [58, 5],
  [77, 5, 86],
  [58, 3, 86],
  [77, 4],
  [58, 5, 86],
  [77, 5],
  [77, 27, 77, 24],
  [58, 24],
  [77, 24, 77, 24],
  [77, 27, 77, 27],
  [58, 27],
  [77, 24, 77, 27],
  [77, 27, 77],
  [58],
  [77, 24, 77],
  [58, 1, 77],
  [58, 3, 77, 24],
  [77, 4, 77],
  [58, 5, 86, 77],
  [77, 5, 77],
  [58, 3, 77],
  [58, 4, 77],
  [58, 5, 77],
  [77, 5, 86, 77],
  [24, 77, 24],
  [27, 77, 24],
  [77, 24],
  [24, 77, 27],
  [27, 77, 27],
  [77, 27],
  [24, 77],
  [27, 77],
  [77],
  [86, 27, 157, 27, 157],
  [86, 27, 157, 24, 157],
  [86, 27],
  [86, 24, 157, 27, 157],
  [86, 24, 157, 24, 157],
  [86, 24],
  [86, 157, 27, 157],
  [86, 157, 24, 157],
  [86],
  [86, 1],
  [86, 4],
  [86, 3],
  [86, 5],
  [86, 77, 5],
  [86, 4, 86],
  [86, 3, 86],
  [86, 5, 86],
  [86, 77, 5, 86],
  [86, 27, 77, 24],
  [86, 24, 77, 24],
  [86, 77, 24],
  [86, 27, 77],
  [86, 24, 77],
  [86, 77],
  [86, 27, 77, 27],
  [86, 24, 77, 27],
  [86, 77, 27],
  [86, 1, 77],
  [86, 157, 4, 157],
  [86, 3, 77, 24],
  [86, 5, 86, 77],
  [86, 157, 5, 86, 157],
  [86, 4, 77],
  [86, 3, 77],
  [86, 5, 77],
  [86, 157, 5, 157],
  [114],
  [114, 3],
  [114, 3, 86],
  [114, 77],
  [114, 77, 24],
  [114, 77, 27],
  [157, 114],
  [157, 114, 3],
  [157, 114, 3, 86],
  [77, 114, 157],
  [77, 114, 157, 24],
  [77, 114, 3, 157],
  [1, 157],
  [3, 3, 157],
  [3, 157],
  [4, 157],
  [5, 157],
  [157, 5, 86, 77],
  [3, 157, 24],
  [3, 86, 157],
  [4, 86, 157],
  [5, 86, 157],
  [157, 5, 77],
  [157, 1],
  [3, 157, 4],
  [157, 3, 86],
  [157, 4],
  [5, 157, 5],
  [157, 5],
  [3, 157, 3],
  [157, 3],
  [4, 77, 157],
  [5, 77, 157],
  [157, 5, 86],
  [24, 157, 27],
  [27, 157, 27],
  [157, 27],
  [24, 157],
  [27, 157],
  [30, 157],
  [24, 157, 24],
  [27, 157, 24],
  [157, 24],
  [157],
  [24, 157, 27, 40],
  [27, 157, 27, 40],
  [157, 27, 40],
  [24, 40, 157],
  [27, 40, 157],
  [40, 157],
  [24, 157, 24, 40],
  [27, 157, 24, 40],
  [157, 24, 40],
  [58, 1, 157],
  [58, 3, 157],
  [58, 4, 157],
  [58, 5, 157],
  [77, 5, 86, 157],
  [58, 3, 86, 157],
  [77, 4, 157],
  [58, 5, 86, 157],
  [77, 5, 157],
  [58, 24, 157, 27],
  [58, 27, 157, 27],
  [58, 157, 27],
  [58, 24, 157],
  [58, 27, 157],
  [58, 157],
  [58, 24, 157, 24],
  [58, 27, 157, 24],
  [58, 157, 24],
  [58, 157, 1],
  [58, 157, 3, 86],
  [58, 157, 4],
  [77, 157, 5, 86],
  [58, 157, 5],
  [58, 157, 3],
  [77, 157, 4],
  [77, 157, 5],
  [58, 157, 5, 86],
  [24, 77, 24, 157],
  [24, 77, 27, 157],
  [24, 77, 157],
  [27, 77, 24, 157],
  [27, 77, 27, 157],
  [27, 77, 157],
  [77, 24, 157],
  [77, 27, 157],
  [77, 157],
  [86, 27, 157, 27],
  [86, 24, 157, 27],
  [86, 157, 27],
  [86, 27, 157, 24],
  [86, 24, 157, 24],
  [86, 157, 24],
  [86, 27, 157],
  [86, 24, 157],
  [86, 157],
  [86, 1, 157],
  [86, 4, 157],
  [86, 3, 157],
  [86, 5, 157],
  [86, 77, 5, 157],
  [86, 4, 86, 157],
  [86, 3, 86, 157],
  [86, 5, 86, 157],
  [86, 77, 5, 86, 157],
  [86, 27, 77, 24, 157],
  [86, 27, 77, 157],
  [86, 27, 77, 27, 157],
  [86, 24, 77, 24, 157],
  [86, 24, 77, 157],
  [86, 24, 77, 27, 157],
  [86, 77, 24, 157],
  [86, 77, 157],
  [86, 77, 27, 157],
  [86, 157, 1],
  [86, 157, 4],
  [86, 157, 3, 86],
  [86, 5, 157, 5],
  [86, 157, 5, 86],
  [86, 4, 77, 157],
  [86, 157, 3],
  [86, 5, 77, 157],
  [86, 157, 5],
  [114, 157],
  [114, 3, 157],
  [114, 157, 24],
  [114, 77, 157],
  [114, 157, 4],
  [114, 157, 3],
  [157, 114, 157],
  [157, 114, 3, 157],
  [157, 114, 157, 24],
  [77, 114],
  [77, 114, 3, 86],
  [77, 114, 3]]

private def action : List Nat → Atom → Atom
  | [] => id
  | g :: gs => applyTable (stageTable 6 g) ∘ action gs

private def preservesFlag (g : Nat) := triangles.all fun t =>
  let f := applyTable (stageTable 6 g)
  permits (f t.1,f t.2.1,f t.2.2)

private theorem generatorsChecked : generators.all preservesFlag = true := by decide +kernel

private theorem wordsChecked : (List.range (stageSize 6)).all (fun i =>
    let w := compositionWords[i]?.getD []
    w.all (fun g => generators.contains g) &&
      atoms.all fun a => applyTable (stageTable 6 i) a == action w a) = true := by decide +kernel

private theorem action_sound (w : List Nat) (hw : ∀ g ∈ w, g ∈ generators) :
    MapsTriangles (action w) := by
  induction w with
  | nil => exact fun _ h => h
  | cons g w ih =>
    have hg := List.all_eq_true.mp generatorsChecked g (hw g (by simp))
    have tail := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    intro t ht
    let u : Triangle := (action w t.1,action w t.2.1,action w t.2.2)
    let f := applyTable (stageTable 6 g)
    have hu : u ∈ triangles := tail t ht
    change triangles.all (fun d => permits (f d.1,f d.2.1,f d.2.2)) = true at hg
    change (f u.1,f u.2.1,f u.2.2) ∈ triangles
    have allTests : ∀ d ∈ triangles, permits (f d.1,f d.2.1,f d.2.2) = true :=
      List.all_eq_true.mp hg
    exact (triangle_flag (f u.1) (f u.2.1) (f u.2.2)).mpr (allTests u hu)

theorem table_sound : ∀ p ∈ tables, MapsTriangles (applyTable p) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hgens,ha⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp wordsChecked i hi)
  have heq : applyTable (stageTable 6 i) = action (compositionWords[i]?.getD []) := by
    funext a
    exact beq_iff_eq.mp (List.all_eq_true.mp ha a (atom_covered a))
  rw [heq]
  exact action_sound _ (fun g hg => List.contains_iff_mem.mp (List.all_eq_true.mp hgens g hg))

theorem apply_flip (p : Array Atom) (a : Atom) : applyTable p (flip a) = flip (applyTable p a) := by
  cases a with
  | eqv => rfl
  | fwd i => rfl
  | rev i => exact (flip_flip _).symm

theorem example_realised (a : Atom) : ∃ x y : I, pairType x y = a := by
  let e := examplePair a
  obtain ⟨hx,hy⟩ := example_valid a
  let x : I := ⟨((e.1.1 : ℚ),(e.1.2 : ℚ)),Nat.cast_lt.mpr hx⟩
  let y : I := ⟨((e.2.1 : ℚ),(e.2.2 : ℚ)),Nat.cast_lt.mpr hy⟩
  exact ⟨x,y,by simpa only [pairType,x,y,atom,Nat.cast_lt,Nat.cast_inj] using example_type a⟩

theorem realised_iff_enumerated (b : Atom → Atom) :
    Realised b ↔ ∃ p ∈ tables, applyTable p = b := by
  constructor
  · intro real
    obtain ⟨f,H⟩ := real
    obtain ⟨x,_,_⟩ := example_realised eqv
    have he : b eqv = eqv := by simpa only [type_self] using (H x x).symm
    have hf (a : Atom) : b (flip a) = flip (b a) := by
      obtain ⟨x,y,rfl⟩ := example_realised a
      rw [← type_flip x y, ← H, type_flip (f x) (f y), H]
    have ht := (table_realisation b he hf).mp ⟨f,H⟩
    refine ⟨prefixOf b 6,stages_six ▸ prefix_survives b he hf ht 6 le_rfl,?_⟩
    funext a
    apply known_prefix b 6 he hf a
    cases a <;> simp [known] <;> omega
  · rintro ⟨p,h,rfl⟩
    exact (table_realisation _ rfl (apply_flip p)).mpr (table_sound _ h)

theorem idempotent_iff_enumerated (b : Atom → Atom) :
    Realised b ∧ (∀ a, b (b a) = b a) ↔ ∃ p ∈ idem, applyTable p = b := by
  constructor
  · rintro ⟨hr,hi⟩
    obtain ⟨p,h,rfl⟩ := (realised_iff_enumerated _).mp hr
    exact ⟨p,List.mem_filter.mpr ⟨h,List.all_eq_true.mpr (fun a _ => beq_iff_eq.mpr (hi a))⟩,rfl⟩
  · rintro ⟨p,h,rfl⟩
    obtain ⟨ht,hi⟩ := List.mem_filter.mp h
    exact ⟨(realised_iff_enumerated _).mpr ⟨p,ht,rfl⟩,fun a =>
      beq_iff_eq.mp (List.all_eq_true.mp hi a (mem_atoms a))⟩

end Allen
