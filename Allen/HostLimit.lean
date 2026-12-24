module

public import Allen.BackAndForth
public import Allen.Equivalences

@[expose] public section

namespace Allen
open Function
variable {s : AllenCSP.Sig}

/-- Every listed image age has a countable homogeneous copy. The countable
network below is the union of copies of the range of an idempotent-table map
along its restriction to its range. Each finite tuple lies in a single stage. -/
theorem homogeneous_mask_map {m : ℕ} (hm : m ∈ images) :
    ∃ H : Set I, HasMaskAge (fun x : H => x.val) m ∧ HomogeneousCopy (fun x : H => x.val) ∧
      ∃ (h : I → H) (t : Atom → Atom), (∀ x y, pairType (h x).val (h y).val = t (pairType x y)) ∧
        ∀ a, member m a = true → t a = a := by
  classical
  obtain ⟨p,hp,rfl⟩ := (mask_mem_images _).mp hm
  let b := applyTable p
  obtain ⟨⟨f,can⟩,idemB⟩ := (idempotent_iff_enumerated b).mpr ⟨p,hp,rfl⟩
  let Y := Set.range f
  let put (x : I) : ↥Y := ⟨f x,x,rfl⟩
  let g (x : ↥Y) := put x.val
  let ty (x y : ↥Y) := pairType x.val y.val
  have fixed (a) (ha : member (mask p) a = true) : b a = a := by
    obtain ⟨t,rfl⟩ := (mask_spec hp a).mp ha
    exact idemB t
  have yInside (x y : ↥Y) : member (mask p) (ty x y) = true := by
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨v,hv⟩ := y.property
    exact (mask_spec hp _).mpr ⟨_,(can u v).symm.trans (congrArg₂ pairType hu hv)⟩
  have one (x y : ↥Y) : ty (g x) (g y) = ty x y := (can _ _).trans (fixed _ (yInside x y))
  have iter (n : ℕ) (x y : ↥Y) : ty (g^[n] x) (g^[n] y) = ty x y := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih => exact (ih (g x) (g y)).trans (one x y)
  let net (a b : ℕ × ↥Y) := ty (g^[b.1] a.2) (g^[a.1] b.2)
  have atLevel {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) (x y : ↥Y) :
      net (i,x) (j,y) = ty (g^[k-i] x) (g^[k-j] y) := by
    calc
      _ = ty (g^[k] (g^[j] x)) (g^[k] (g^[i] y)) := (iter k _ _).symm
      _ = ty (g^[i+j] (g^[k-i] x)) (g^[i+j] (g^[k-j] y)) := by
        simp only [← iterate_add_apply]
        rw [show i+j+(k-i) = k+j by omega,show i+j+(k-j) = k+i by omega]
      _ = _ := iter _ _ _
  obtain ⟨embed,hemb⟩ := network_realisation net (by
    intro v
    let k := Finset.univ.sup (fun i => (v i).1)
    have h (i : Fin 3) : (v i).1 ≤ k := Finset.le_sup (f := fun i => (v i).1) (Finset.mem_univ i)
    exact ⟨fun i => (g^[k-(v i).1] (v i).2).val,fun i j => (atLevel (h i) (h j) _ _).symm⟩)
  let H := Set.range embed
  let stage (n : ℕ) (x : ↥Y) : ↥H := ⟨embed (n,x),(n,x),rfl⟩
  have stageTy (n : ℕ) (x y : ↥Y) : pairType (stage n x).val (stage n y).val = ty x y := by
    apply (hemb _ _).trans
    simpa only [Nat.sub_self,iterate_zero,id_eq] using (atLevel (k := n) le_rfl le_rfl x y)
  have advance {n k : ℕ} (h : n ≤ k) (x : ↥Y) : stage n x = stage k (g^[k-n] x) := by
    apply Subtype.ext
    apply (pairType_eqv_iff _ _).mp
    exact (hemb _ _).trans ((atLevel h le_rfl x _).trans (by
      simp only [Nat.sub_self,iterate_zero,id_eq,ty,type_self]))
  have represent {V : Type} [Fintype V] (v : V → ↥H) :
      ∃ (n : ℕ) (u : V → ↥Y), ∀ i, stage n (u i) = v i := by
    choose reps eqs using fun i => (v i).property
    let n := Finset.univ.sup (fun i => (reps i).1)
    have h (i) : (reps i).1 ≤ n := Finset.le_sup (f := fun i => (reps i).1) (Finset.mem_univ i)
    refine ⟨n,fun i => g^[n-(reps i).1] (reps i).2,fun i => ?_⟩
    exact (advance (h i) _).symm.trans (Subtype.ext (eqs i))
  have inside (x y : ↥H) : member (mask p) (pairType x.val y.val) = true := by
    obtain ⟨n,u,he⟩ := represent (![x,y] : Fin 2 → ↥H)
    have xx : stage n (u 0) = x := he 0
    have yy : stage n (u 1) = y := he 1
    rw [← xx,← yy,stageTy]
    exact yInside _ _
  have age : HasMaskAge (fun x : ↥H => x.val) (mask p) := by
    intro V _ v
    constructor
    · rintro ⟨w,hw⟩ i j
      rw [← hw i j]; exact inside _ _
    · intro allowed
      exact ⟨fun i => stage 0 (put (v i)),fun i j =>
        (stageTy 0 _ _).trans ((can _ _).trans (fixed _ (allowed i j)))⟩
  have mapTy (x y : I) : pairType (stage 0 (put x)).val (stage 0 (put y)).val = b (pairType x y) :=
    (stageTy 0 _ _).trans (can x y)
  refine ⟨H,age,onePoint_homogeneous Subtype.val_injective ?_,stage 0 ∘ put,b,mapTy,fixed⟩
  intro V _ v w same x
  obtain ⟨n,u,hu⟩ := represent w
  have base (i j : V) : pairType (v i).val (v j).val = pairType (u i).val (u j).val := by
    calc _ = pairType (w i).val (w j).val := same i j
         _ = _ := by rw [← hu i,← hu j]; exact stageTy _ _ _
  obtain ⟨α,hα⟩ := (types_iff_orbit (fun i => (v i).val) (fun i => (u i).val)).mp base
  let source := extendVal v x
  let t (i : Option V) := put (move α (source i).val)
  let y := stage (n+1) (t none)
  have out (i : Option V) : stage (n+1) (t i) = extendVal w y i := by
    cases i with
    | none => rfl
    | some i =>
      change stage (n+1) (put (move α (v i).val)) = w i
      rw [hα]
      have h := advance (Nat.le_succ n) (u i)
      simpa only [show n.succ - n = 1 by omega,iterate_one,g] using h.symm.trans (hu i)
  refine ⟨y,fun i j => ?_⟩
  change pairType (source i).val (source j).val = pairType (extendVal w y i).val (extendVal w y j).val
  rw [← out,← out,stageTy]
  exact ((can _ _).trans ((congrArg b (move_type α _ _)).trans (fixed _ (inside _ _)))).symm

theorem homogeneous_mask {m : ℕ} (hm : m ∈ images) :
    ∃ H : Set I, HasMaskAge (fun x : H => x.val) m ∧ HomogeneousCopy (fun x : H => x.val) := by
  obtain ⟨H,age,homog,_⟩ := homogeneous_mask_map hm
  exact ⟨H,age,homog⟩

/-- The structural classification in terms of actual homogeneous hosts:
every countable model-complete core of any FO interval reduct is isomorphic
to the explicit diagram-table reduct of a homogeneous structure of a listed age. -/
theorem core_on_homogeneous_host {D : Type} [Countable D]
    (F : (r : s.Symbol) → Formula (Fin (s.arity r)))
    {C : AllenCSP.Template s D} (h : I → D) (j : D → I)
    (hh : AllenCSP.Hom (foReduct s F) C h) (hj : AllenCSP.Hom C (foReduct s F) j)
    (lc : LocallyCore C) :
    ∃ m ∈ images, ∃ H : Set I, HasMaskAge (fun x : H => x.val) m ∧
      HomogeneousCopy (fun x : H => x.val) ∧ ∃ e : D ≃ ↥H, ∀ r t,
        C.rel r t ↔ (tableTemplate (fun x y : H => pairType x.val y.val) F).rel r (e ∘ t) := by
  obtain ⟨m,hm,_,transport⟩ := core_presentation F h j hh hj lc
  obtain ⟨H,age,homog⟩ := homogeneous_mask hm
  exact ⟨m,hm,H,age,homog,transport (↥H) Subtype.val Subtype.val_injective age homog⟩

end Allen
