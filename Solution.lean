module

public import Allen.TenHosts

public section

/-!
# Ten homogeneous structures for model-complete cores of first-order reducts of Allen’s interval algebra

Let $\mathfrak I$ be the structure on rational intervals $(a,b)$, where $a<b$, with the
thirteen basic Allen relations. A relational structure is *homogeneous* if every isomorphism
between two of its finite induced substructures extends to an automorphism. The structure
$\mathfrak I$ is homogeneous. Indeed, an isomorphism between two finite substructures of
$\mathfrak I$ induces an order-preserving bijection between their sets of endpoints, and
this bijection extends to an automorphism of $(\mathbb Q;<)$.

Write $P,M,O,D,S,F$ for *precedes*, *meets*, *overlaps*, *during*, *starts*, and *finishes*,
respectively. Together with their converses and equality, these are the thirteen basic Allen
relations. For each of the ten choices of $\mathcal C$ listed below, let $\mathfrak
H_{\mathcal C}$ denote the countable homogeneous structure whose finite induced
substructures are, up to isomorphism, precisely those finite induced substructures of
$\mathfrak I$ in which every pair of distinct intervals is related, in one direction or the
other, by a member of $\mathcal C$.
-/

/--
Let $\mathfrak A$ be a parameter-free first-order reduct of $\mathfrak I$, and let
$\mathfrak C$ be its countable model-complete core. Then $\mathfrak C$ is isomorphic to a
quantifier-free reduct of $\mathfrak H_{\mathcal C}$ for one of the following ten choices of
$\mathcal C$, where juxtaposition denotes a set of relations:

$$
\varnothing,\quad P,\quad OD,\quad POD,\quad ODSF,\quad PODSF,\quad PMODSF,\quad ODS,\quad PODS,\quad PS.
$$

Explicitly, there is a bijection $e\colon C\to H_{\mathcal C}$ such that, for every $n$-ary
basic relation $R$ of $\mathfrak C$, whether $R(c_1,\ldots,c_n)$ holds is determined by the
Allen relations between $e(c_i)$ and $e(c_j)$ for all $i,j$.

The Lean statement takes $\mathfrak C$ as given. It assumes that $\mathfrak C$ is countable,
that there are homomorphisms in both directions between $\mathfrak A$ and $\mathfrak C$, and
that for every endomorphism $f$ of $\mathfrak C$ and every finite subset $U\subseteq C$,
some automorphism of $\mathfrak C$ agrees with $f$ on $U$.
-/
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
