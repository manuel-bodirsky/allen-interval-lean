module

public import Mathlib.Order.Ideal
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Countable.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace Allen
open Order Function
variable {D E : Type}

/-- A finite starting graph can be prescribed in the countable
back-and-forth construction. Every finite part of the resulting bijection
occurs in a permitted extension of the starting graph. -/
theorem finite_back_and_forth [Countable D] [Countable E] [DecidableEq (D × E)] (Good : Finset (D × E) → Prop)
    (start : Finset (D × E)) (hs : Good start)
    (forth : ∀ p, Good p → ∀ x : D, ∃ y : E, Good (insert (x,y) p))
    (back : ∀ p, Good p → ∀ y : E, ∃ x : D, Good (insert (x,y) p))
    (unique : ∀ p, Good p → ∀ x y x' y', (x,y) ∈ p → (x',y') ∈ p → (x = x' ↔ y = y'))
    :
    ∃ f : D ≃ E, (∀ a b, (a,b) ∈ start → f a = b) ∧
      ∀ n (v : Fin n → D), ∃ p, Good p ∧ ∀ i, (v i,f (v i)) ∈ p := by
  classical
  let P := {p : Finset (D × E) // Good p}
  let first : P := ⟨start,hs⟩
  let coL (x : D) : Cofinal P := ⟨{p | ∃ y, (x,y) ∈ p.val},by
    intro p
    obtain ⟨y,h⟩ := forth _ p.property x
    exact ⟨⟨_,h⟩,⟨y,Finset.mem_insert_self ..⟩,Finset.subset_insert ..⟩⟩
  let coR (y : E) : Cofinal P := ⟨{p | ∃ x, (x,y) ∈ p.val},by
    intro p
    obtain ⟨x,h⟩ := back _ p.property y
    exact ⟨⟨_,h⟩,⟨x,Finset.mem_insert_self ..⟩,Finset.subset_insert ..⟩⟩
  let co : D ⊕ E → Cofinal P := Sum.elim coL coR
  letI : Encodable (D ⊕ E) := Encodable.ofCountable _
  let J := idealOfCofinals first co
  let graph (x : D) (y : E) := ∃ p ∈ J, (x,y) ∈ p.val
  have left (x : D) : ∃ y, graph x y := by
    obtain ⟨p,⟨y,hy⟩,hp⟩ := cofinal_meets_idealOfCofinals first co (.inl x)
    exact ⟨y,p,hp,hy⟩
  have right (y : E) : ∃ x, graph x y := by
    obtain ⟨p,⟨x,hx⟩,hp⟩ := cofinal_meets_idealOfCofinals first co (.inr y)
    exact ⟨x,p,hp,hx⟩
  have unified {x x' y y'} (h : graph x y) (h' : graph x' y') : x = x' ↔ y = y' := by
    obtain ⟨p,hp,hm⟩ := h
    obtain ⟨q,hq,hn⟩ := h'
    obtain ⟨u,_,pu,qu⟩ := J.directed _ hp _ hq
    exact unique u.val u.property _ _ _ _ (pu hm) (qu hn)
  choose f hf using left
  have bij : Bijective f := ⟨fun x y h => (unified (hf x) (hf y)).mpr h,fun y => by
    obtain ⟨x,h⟩ := right y
    exact ⟨x,(unified (hf x) h).mp rfl⟩⟩
  refine ⟨Equiv.ofBijective f bij,fun a b hab => (unified (hf a) (show graph a b from
    ⟨first,mem_idealOfCofinals ..,hab⟩)).mp rfl,?_⟩
  have many {n : ℕ} (v : Fin n → D) : ∃ p ∈ J, ∀ i, (v i,f (v i)) ∈ p.val := by
    induction n with
    | zero => exact ⟨first,mem_idealOfCofinals ..,fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨p,hp,h₁⟩ := hf (v 0)
      obtain ⟨q,hq,h₂⟩ := ih (fun i => v i.succ)
      obtain ⟨u,hu,pu,qu⟩ := J.directed _ hp _ hq
      exact ⟨u,hu,Fin.cases (pu h₁) (fun i => qu (h₂ i))⟩
  intro n v
  obtain ⟨p,_,hp⟩ := many v
  exact ⟨p.val,p.property,hp⟩

end Allen
