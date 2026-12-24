module

public import Allen.Diagrams
public import Mathlib.Data.Countable.Basic
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Antisymmetrization

@[expose] public section

namespace Allen

def LocalTriples {X : Type} (net : X → X → Atom) : Prop :=
  ∀ u : Fin 3 → X, ∃ v : Fin 3 → I, ∀ i j, pairType (v i) (v j) = net (u i) (u j)

def prescribedLE {X : Type} (net : X → X → Atom) (p q : X × Bool) :=
  diagram (net p.1 q.1) p.2 q.2 ≠ .gt

private theorem readLE {X : Type} {net : X → X → Atom} {u : Fin 3 → X} {v : Fin 3 → I}
    (h : ∀ i j, pairType (v i) (v j) = net (u i) (u j)) (i j : Fin 3) (a b : Bool) :
    prescribedLE net (u i,a) (u j,b) ↔ endpoint (v i).val a ≤ endpoint (v j).val b := by
  simp only [prescribedLE, ← h, diagram_pair, ne_eq, cmp_eq_gt_iff, not_lt]

/-- Every countable atomic network all of whose three-point restrictions have
rational realisations has a single simultaneous realisation. -/
theorem network_realisation {X : Type} [Countable X] (net : X → X → Atom)
    (loc : LocalTriples net) : ∃ f : X → I, ∀ x y, pairType (f x) (f y) = net x y := by
  classical
  let P := X × Bool
  let R : P → P → Prop := prescribedLE net
  have reflR (p : P) : R p p := by
    obtain ⟨v,h⟩ := loc (fun _ => p.1)
    exact (readLE h 0 0 p.2 p.2).mpr le_rfl
  have transR (p q r : P) (hp : R p q) (hq : R q r) : R p r := by
    obtain ⟨v,h⟩ := loc ![p.1,q.1,r.1]
    exact (readLE h 0 2 p.2 r.2).mpr
      (le_trans ((readLE h 0 1 p.2 q.2).mp hp) ((readLE h 1 2 q.2 r.2).mp hq))
  have totalR (p q : P) : R p q ∨ R q p := by
    obtain ⟨v,h⟩ := loc ![p.1,q.1,q.1]
    exact (le_total (endpoint (v 0).val p.2) (endpoint (v 1).val q.2)).imp
      (readLE h 0 1 _ _).mpr (readLE h 1 0 _ _).mpr
  letI : Preorder P := { le := R, le_refl := reflR, le_trans := transR }
  letI : @Std.Total P (· ≤ ·) := ⟨totalR⟩
  let Q := Antisymmetrization P (· ≤ ·)
  letI : Countable Q := by dsimp [Q,Antisymmetrization,P]; infer_instance
  let j : Q ↪o ℚ := (Order.embedding_from_countable_to_dense Q ℚ).some
  let val (p : P) := j (toAntisymmetrization (α := P) (· ≤ ·) p)
  have val_le (p q : P) : val p ≤ val q ↔ R p q := j.le_iff_le
  have inside (x : X) : val (x,false) < val (x,true) := by
    obtain ⟨v,h⟩ := loc (fun _ => x)
    apply lt_of_not_ge
    intro bad
    exact (not_le_of_gt (v 0).property) ((readLE h 0 0 true false).mp ((val_le _ _).mp bad))
  let f (x : X) : I := ⟨(val (x,false),val (x,true)),inside x⟩
  have atEnd (x : X) (s : Bool) : endpoint (f x).val s = val (x,s) := by cases s <;> rfl
  refine ⟨f, fun x y => diagram_ext _ _ (fun s t => ?_)⟩
  obtain ⟨v,h⟩ := loc ![x,y,y]
  have hxy : pairType (v 0) (v 1) = net x y := h 0 1
  rw [← hxy, diagram_pair, diagram_pair, atEnd, atEnd]
  exact cmp_congr_of_le ((val_le _ _).trans (readLE h 0 1 s t))
    ((val_le _ _).trans (readLE h 1 0 t s))

def MapsTriangles (b : Atom → Atom) :=
  ∀ t ∈ triangles, (b t.1,b t.2.1,b t.2.2) ∈ triangles

def Realised (b : Atom → Atom) :=
  ∃ e : I → I, ∀ x y, pairType (e x) (e y) = b (pairType x y)

theorem table_realisation (b : Atom → Atom) (heq : b .eqv = .eqv)
    (hc : ∀ a, b (flip a) = flip (b a)) : Realised b ↔ MapsTriangles b := by
  constructor
  · rintro ⟨e,he⟩ t ht
    obtain ⟨x,y,z,rfl⟩ := (mem_triangles_iff_rat t).mp ht
    exact (mem_triangles_iff_rat _).mpr ⟨e x,e y,e z,by simp [he]⟩
  · intro test
    apply network_realisation (fun x y => b (pairType x y))
    intro u
    let x := u 0; let y := u 1; let z := u 2
    let t := (pairType x y,pairType y z,pairType x z)
    obtain ⟨a,c,d,H⟩ := (mem_triangles_iff_rat _).mp
      (test t ((mem_triangles_iff_rat _).mpr ⟨x,y,z,rfl⟩))
    have h01 : pairType a c = b (pairType x y) := congrArg Prod.fst H
    have h12 : pairType c d = b (pairType y z) := congrArg (fun w : Triangle => w.2.1) H
    have h02 : pairType a d = b (pairType x z) := congrArg (fun w : Triangle => w.2.2) H
    have rev {a c x y : I} (h : pairType a c = b (pairType x y)) :
        pairType c a = b (pairType y x) := by exact (type_flip a c).trans ((congrArg flip h).trans ((hc _).symm.trans (congrArg b (type_flip x y).symm)))
    refine ⟨![a,c,d], ?_⟩
    intro i j
    fin_cases i <;> fin_cases j
    · simp [type_self,heq]
    · exact h01
    · exact h02
    · exact rev h01
    · simp [type_self,heq]
    · exact h12
    · exact rev h02
    · exact rev h12
    · simp [type_self,heq]

end Allen
