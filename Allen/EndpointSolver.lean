module

public import Allen.OrdHorn
public import Allen.Semantics
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace Allen.OrdHorn
variable {s : AllenCSP.Sig} {V W : Type}

def Clause.rename (c : Clause V) (f : V → W) : Clause W :=
  ⟨c.equalities.map (Prod.map f f), c.head.map (Prod.map f f)⟩

private theorem rename_sem (R : List (Clause V)) (f : V → W) (v : W → ℚ) :
    Models (R.map (fun c => c.rename f)) v ↔ Models R (v ∘ f) := by
  have head (h : Head V) : trueHead v (h.map (Prod.map f f)) ↔ trueHead (v ∘ f) h := by
    cases h <;> rfl
  constructor
  · intro hm c hc he
    apply (head _).mp
    apply hm (c.rename f) (List.mem_map_of_mem hc)
    intro e hh
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
    exact he p hp
  · intro hm c hc he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact (head _).mpr (hm d hd (fun e heq => he _ (List.mem_map_of_mem heq)))

/-- Enforce that an interval has two endpoints in strictly increasing order. -/
def proper {n : ℕ} (i : Fin n) : List (Clause (Fin n × Bool)) :=
  let p := ((i,false),(i,true))
  [⟨[],some p⟩,⟨[p],none⟩]

private theorem proper_spec {n} (i : Fin n) (v : Fin n × Bool → ℚ) :
    Models (proper i) v ↔ v (i,false) < v (i,true) := by
  constructor
  · intro h
    have le : v (i,false) ≤ v (i,true) := h _ (.head _) (by simp)
    have ne : v (i,false) ≠ v (i,true) := fun he => h _ (.tail _ (.head _)) (by simp [he])
    exact lt_of_le_of_ne le ne
  · intro h c hc he
    simp [proper] at hc
    rcases hc with rfl | rfl
    · exact h.le
    · exact h.ne (he _ (.head _))

abbrev EndpointLanguage (s : AllenCSP.Sig) := (r : s.Symbol) → List (Clause (Fin (s.arity r) × Bool))

def endpointReduct (R : EndpointLanguage s) : AllenCSP.Template s I :=
  ⟨fun r t => Models (R r) (ends t)⟩

def expandInstance (R : EndpointLanguage s) {n : ℕ} (X : AllenCSP.Instance s n) :
    List (Clause (Fin n × Bool)) :=
  (List.finRange n).flatMap proper ++ X.flatMap fun c =>
    (R c.sym).map (fun h => h.rename (fun p => (c.scope p.1,p.2)))

theorem expanded_spec (R : EndpointLanguage s) {n : ℕ} (X : AllenCSP.Instance s n)
    (v : Fin n × Bool → ℚ) :
    Models (expandInstance R X) v ↔
      (∀ i, v (i,false) < v (i,true)) ∧ ∀ c ∈ X, Models (R c.sym) (fun p => v (c.scope p.1,p.2)) := by
  change (∀ h ∈ _ ++ _, _) ↔ _
  constructor
  · intro H
    constructor
    · intro i
      exact (proper_spec i v).mp (fun h hh => H _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange i,hh⟩)))
    · intro c hc
      apply (rename_sem ..).mp
      exact fun h hh => H _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,hh⟩))
  · rintro ⟨hp,hr⟩ h hh
    rcases List.mem_append.mp hh with hl | hr'
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hl
      exact (proper_spec _ _).mpr (hp i) h hi
    · obtain ⟨c,hc,hi⟩ := List.mem_flatMap.mp hr'
      exact ((rename_sem (R c.sym) (fun p => (c.scope p.1,p.2)) v).mpr (hr c hc)) h hi

def intervalSolve (R : EndpointLanguage s) {n : ℕ} (X : AllenCSP.Instance s n) :=
  solve (expandInstance R X)

theorem intervalSolve_spec (R : EndpointLanguage s) {n : ℕ} (X : AllenCSP.Instance s n) :
    intervalSolve R X = true ↔ AllenCSP.Sat (endpointReduct R) X := by
  rw [intervalSolve,solve_spec]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨hp,hr⟩ := (expanded_spec _ _ _).mp hv
    let x (i : Fin n) : I := ⟨(v (i,false),v (i,true)),hp i⟩
    refine ⟨x, fun c hc => ?_⟩
    change Models _ (ends _)
    have he : ends (fun i => x (c.scope i)) = fun p => v (c.scope p.1,p.2) := by
      funext p; rcases p with ⟨i,(_|_)⟩ <;> rfl
    rw [he]; exact hr c hc
  · rintro ⟨v,hv⟩
    exact ⟨ends v,(expanded_spec _ _ _).mpr ⟨fun i => (v i).property,fun c hc => hv c hc⟩⟩

end Allen.OrdHorn
