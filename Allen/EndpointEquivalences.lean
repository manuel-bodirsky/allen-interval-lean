module

public import Allen.TenHosts
public import Allen.PP

@[expose] public section

namespace Allen
open Function
variable {s : AllenCSP.Sig}

/-- A pp formula defining a binary relation. The Boolean variables name the
two free arguments and the finite summand names the existential variables. -/
def PPBinary {D : Type} (A : AllenCSP.Template s D) (R : D → D → Prop) :=
  ∃ (k : ℕ) (body : AllenCSP.PP.Body s (Bool ⊕ Fin k)), ∀ x y, R x y ↔
    ∃ z, body.Holds A (Sum.elim (fun i => if i then y else x) z)

theorem PPBinary.preserved {D : Type} {A : AllenCSP.Template s D} {R : D → D → Prop}
    (defn : PPBinary A R) {f : D → D} (h : AllenCSP.Hom A A f) :
    ∀ x y, R x y → R (f x) (f y) := by
  obtain ⟨k,B,hB⟩ := defn
  intro x y he
  obtain ⟨z,hr,heq⟩ := (hB x y).mp he
  let v : Bool ⊕ Fin k → D := Sum.elim (fun i => if i then y else x) z
  have tr : Sum.elim (fun i : Bool => if i then f y else f x) (f ∘ z) = f ∘ v := by
    funext a
    rcases a with (_|_) | i <;> rfl
  apply (hB (f x) (f y)).mpr
  refine ⟨f ∘ z,?_⟩
  rw [tr]
  exact ⟨fun r mem => h r.sym _ (hr r mem),fun t mem => congrArg f (heq t mem)⟩

def sameEnd (side : Bool) (x y : I) := endpoint x.val side = endpoint y.val side

def preservesEnds (b : Atom → Atom) : Bool :=
  decide (∀ (a : Atom) (s : Bool), diagram a s s = .eq → diagram (b a) s s = .eq)

private theorem preservesEnds_of_map {b : Atom → Atom} {f : I → I}
    (can : CanonicalTable f b) (h : ∀ s x y, sameEnd s x y → sameEnd s (f x) (f y)) :
    preservesEnds b = true := by
  apply decide_eq_true
  intro a s ha
  obtain ⟨x,y,rfl⟩ := example_realised a
  rw [← can,diagram_pair,cmp_eq_eq_iff]
  apply h
  exact (cmp_eq_eq_iff _ _).mp ((diagram_pair x y s s).symm.trans ha)

/-- Singleton, dense order, grid, disjoint-colour intervals, full intervals. -/
def endpointHosts : List ℕ := [0,1,60,61,63]

theorem endpoint_witness_mask {F : (r : s.Symbol) → Formula (Fin (s.arity r))}
    (defs : ∀ side, PPBinary (foReduct s F) (sameEnd side)) {m : ℕ} (hm : WitnessMask F m) :
    representative m ∈ endpointHosts := by
  obtain ⟨p,hp,rfl,f,can,endo⟩ := hm
  have check : idem.all (fun q => !preservesEnds (applyTable q) ||
      endpointHosts.contains (representative (mask q))) = true := by decide +kernel
  have keeps := preservesEnds_of_map can (fun s => (defs s).preserved endo)
  have this := List.all_eq_true.mp check p hp
  simpa only [keeps,Bool.not_true,Bool.false_or,List.contains_iff_mem] using this

/-- Both endpoint equivalences are pp-definable in the original language.
Extract the restricted host and the isomorphism in that same language. -/
theorem core_on_endpoint_hosts {D : Type} [Countable D]
    (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    (defs : ∀ side, PPBinary (foReduct s F) (sameEnd side))
    {C : AllenCSP.Template s D} (h : I → D) (j : D → I)
    (hh : AllenCSP.Hom (foReduct s F) C h) (hj : AllenCSP.Hom C (foReduct s F) j)
    (lc : LocallyCore C) :
    ∃ r ∈ endpointHosts, ∃ H : Set I, HasMaskAge (fun x : H => x.val) r ∧
      HomogeneousCopy (fun x : H => x.val) ∧ ∃ (b : Atom → Atom) (e : D ≃ ↥H),
      ∀ sym t, C.rel sym t ↔ (tableTemplate (fun x y : H => b (pairType x.val y.val)) F).rel sym (e ∘ t) := by
  obtain ⟨m,w,_,H,age,homog,b,e,rels⟩ := core_on_ten_hosts_certified F h j hh hj lc
  exact ⟨_,endpoint_witness_mask defs w,H,age,homog,b,e,rels⟩

end Allen

