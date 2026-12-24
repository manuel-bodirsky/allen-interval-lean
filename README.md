# Ten homogeneous structures for model-complete cores of first-order reducts of Allen’s interval algebra

This Lean project accompanies Manuel Bodirsky’s manuscript *A complexity dichotomy for first-order reducts of Allen’s interval algebra*.

Let $\mathfrak I$ be the structure on rational intervals with the thirteen basic Allen relations. A relational structure is *homogeneous* if every isomorphism between two of its finite induced substructures extends to an automorphism. The structure $\mathfrak I$ is homogeneous.

Write $P,M,O,D,S,F$ for *precedes*, *meets*, *overlaps*, *during*, *starts*, and *finishes*, respectively. For each set $\mathcal C$ below, $\mathfrak H_{\mathcal C}$ is the countable homogeneous structure whose finite induced substructures are precisely, up to isomorphism, the finite substructures of $\mathfrak I$ in which every pair of distinct intervals is related in one direction or the other by a member of $\mathcal C$.

**Theorem 4.1 (forward implication).** The countable model-complete core of every parameter-free first-order reduct of $\mathfrak I$ is isomorphic to a quantifier-free reduct of $\mathfrak H_{\mathcal C}$ for one of the following sets (juxtaposition denotes a set of relations):

$$
\varnothing,\quad P,\quad OD,\quad POD,\quad ODSF,\quad PODSF,\quad PMODSF,\quad ODS,\quad PODS,\quad PS.
$$

Under this isomorphism, the Allen relations between the coordinates of a tuple determine whether the tuple belongs to a given basic relation of the core. The Lean statement assumes a countable core with homomorphisms in both directions between it and the reduct. For every endomorphism of the core and every finite subset of its domain, some automorphism must agree with the endomorphism on that subset.

## Read the statement and proof

- [Challenge.lean](Challenge.lean) gives the definitions and the precise statement of `Allen.ten_host_presentation`. The single deliberate proof hole is part of Palomar’s Challenge/Solution format.
- [Solution.lean](Solution.lean) supplies the proof under the same name. [TenHosts.lean](Allen/TenHosts.lean) contains the structural theorem and the relabellings that identify ten representatives among the 21 possible ages.
- [Canonical.lean](Allen/Canonical.lean) realises countable atomic networks from their three-point diagrams. [Canonisation.lean](Allen/Canonisation.lean) obtains a canonical map by Ramsey’s theorem. [HostLimit.lean](Allen/HostLimit.lean) constructs the homogeneous host and [Presentation.lean](Allen/Presentation.lean) transfers the core to it.
- [Finite.lean](Allen/Finite.lean), [Geometry.lean](Allen/Geometry.lean), [Enumeration.lean](Allen/Enumeration.lean) and [Images.lean](Allen/Images.lean) verify the finite calculation. Rational endpoint witnesses determine the admissible triples. For each partial table and each next atom, a certificate identifies a surviving extension or a triple on which it fails. For the converse direction, the listed tables are verified compositions of triangle-preserving generators.

The remaining modules include the hardness reduction from graph 3-colouring, an endpoint ORD-Horn solver, and lemmas about quotient polymorphisms and endpoint incidence. The reduction of arbitrary minimal presentations to the row cases and the tractability algorithms on all row hosts still require formalisation.

The optional standard-library Python script [check_certificates.py](check_certificates.py) independently regenerates the packed certificates from the fifteen intervals on six ordered points. It reports 409 triangle types, 251 tables, 63 idempotents, 21 masks and ten representatives.

## Build

The toolchain is Lean 4.35.0. The Lake manifest pins Mathlib and its dependencies. From the project root, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[comparator.json](comparator.json) identifies the theorem for independent comparison. Palomar builds the statement and proof in separate environments, compares their types and audits the proof dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Manuel Bodirsky directed the project. OpenAI Codex assisted with the mathematical text, proof development and the port to kernel-checked finite certificates. The code is distributed under [Apache-2.0](LICENSE).
