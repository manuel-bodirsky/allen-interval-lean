module

public import Allen.EndpointSolver
public import Allen.Diagrams
public import Allen.Reduct

@[expose] public section

namespace Allen
open OrdHorn

def weak {V : Type} (x y : V) : Clause V := ⟨[],some (x,y)⟩
def different {V : Type} (x y : V) : Clause V := ⟨[(x,y)],none⟩

def cmpRules {V : Type} (t : Ordering) (x y : V) : List (Clause V) :=
  match t with
  | .lt => [weak x y,different x y]
  | .eq => [weak x y,weak y x]
  | .gt => [weak y x,different x y]

private theorem cmpRules_spec {V : Type} (v : V → ℚ) (t : Ordering) (x y : V) :
    Models (cmpRules t x y) v ↔ cmp (v x) (v y) = t := by
  cases t <;> simp [cmpRules,Models,weak,different,trueHead,cmp_eq_lt_iff,cmp_eq_eq_iff,
    cmp_eq_gt_iff] <;> grind

def basicSig : AllenCSP.Sig := ⟨Atom,fun _ => 2⟩

def basicRules : EndpointLanguage basicSig := fun a =>
  (([false,true] : List Bool).product [false,true]).flatMap fun p =>
    cmpRules (diagram a p.1 p.2) ((0 : Fin 2),p.1) ((1 : Fin 2),p.2)

def basicFormulas (a : basicSig.Symbol) : Formula (Fin (basicSig.arity a)) := .rel a (0 : Fin 2) (1 : Fin 2)

theorem basicRules_spec (a : Atom) (v : Fin 2 → I) :
    Models (basicRules a) (ends v) ↔ pairType (v 0) (v 1) = a := by
  constructor
  · intro hm
    apply diagram_ext
    intro s t
    rw [diagram_pair]
    apply (cmpRules_spec (ends v) (diagram a s t) ((0 : Fin 2),s) ((1 : Fin 2),t)).mp
    intro c hc
    exact hm c (List.mem_flatMap.mpr ⟨(s,t),by cases s <;> cases t <;> decide,hc⟩)
  · intro hv c hc
    obtain ⟨⟨s,t⟩,_,hh⟩ := List.mem_flatMap.mp hc
    apply ((cmpRules_spec (ends v) (diagram a s t) ((0 : Fin 2),s) ((1 : Fin 2),t)).mpr ?_) c hh
    rw [← hv,diagram_pair]; rfl

/-- Decide finite networks of all thirteen basic Allen relations. -/
theorem basicSolver_spec {n} (X : AllenCSP.Instance basicSig n) :
    intervalSolve basicRules X = true ↔ AllenCSP.Sat (foReduct basicSig basicFormulas) X := by
  rw [intervalSolve_spec]
  apply exists_congr
  intro v
  exact ⟨fun h c hc => (basicRules_spec _ _).mp (h c hc),
    fun h c hc => (basicRules_spec _ _).mpr (h c hc)⟩

end Allen
