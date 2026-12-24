module

public import Allen.TenHosts

public section

/-- For a countable model-complete core supplied with homomorphisms both ways
to a parameter-free first-order reduct of the rational interval structure,
one of ten specified homogeneous interval hosts presents the entire core.
Each basic relation is a union of complete pair diagrams on that host. -/
theorem Allen.ten_host_presentation {s : AllenCSP.Sig} {D : Type} [Countable D]
    (F : (r : s.Symbol) → Allen.Formula (Fin (s.arity r)))
    (C : AllenCSP.Template s D) (h : Allen.I → D) (j : D → Allen.I)
    (hh : AllenCSP.Hom (Allen.foReduct s F) C h)
    (hj : AllenCSP.Hom C (Allen.foReduct s F) j) (lc : Allen.LocallyCore C) :
    ∃ m ∈ Allen.hostRepresentatives, ∃ H : Set Allen.I,
      Allen.HasMaskAge (fun x : H => x.val) m ∧
      Allen.HomogeneousCopy (fun x : H => x.val) ∧
      ∃ e : D ≃ H, ∀ r : s.Symbol,
        ∃ T : Set (Fin (s.arity r) → Fin (s.arity r) → Allen.Atom),
          ∀ t, C.rel r t ↔ (fun i j => Allen.pairType (e (t i)).val (e (t j)).val) ∈ T := by
  obtain ⟨m, hm, H, age, homogeneous, b, e, rel⟩ :=
    Allen.core_on_ten_hosts F h j hh hj lc
  refine ⟨m, hm, H, age, homogeneous, e, ?_⟩
  intro r
  exact ⟨{d | (fun i j => b (d i j)) ∈ Allen.diagramTable (F r)}, fun t => rel r t⟩
