# Ten homogeneous hosts for reducts of Allen’s interval algebra

This Lean project accompanies Manuel Bodirsky’s manuscript *A complexity dichotomy for first-order reducts of Allen’s interval algebra*. The declaration submitted for comparison is the forward implication of Theorem 4.1.

Given a countable model-complete core of a parameter-free first-order reduct of the rational interval algebra, the theorem presents the core as a reduct of one of ten homogeneous hosts. It takes homomorphisms in both directions as inputs. The local core hypothesis says that on each finite tuple, every endomorphism agrees with an automorphism. The host has exactly the finite diagrams permitted by its mask. On that host each basic relation of the core is a union of complete pair diagrams. The full P versus NP-complete dichotomy remains partially formalised.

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
