# Prior work and source adaptations

Kassie Archer and Noel Bourne prove the rotation-sum decomposition for permutations avoiding 312 and 321 in Lemma 3.1 of [*Pattern avoidance in compositions and powers of permutations*](https://doi.org/10.46298/dmtcs.17199). Their Section 5 poses the higher-power and chain questions. [Section 5](https://arxiv.org/html/2505.05218v3#S5)

The trureturing project formalized the rotation-sum equivalence and previously solved the case of one 2143 restriction at an arbitrary positive power. The local package adapts excerpts of the Apache-2.0 Lean sources at commit `7b64cef0618d670686d1dcafdc47236cb7a8b312`. [Project exposition](https://the-omega-institute.github.io/trureturing-mdbook/Library/Dynamics/archer2026pattern.html) · [License](LICENSE-trureturing.txt)

- `UpstreamDecomposition.lean` adapts lines 1–920 of [ArcherBourneDecomposition.lean](https://github.com/the-omega-institute/trureturing/blob/7b64cef0618d670686d1dcafdc47236cb7a8b312/D5/S3/ConceptDynamics/PatternAvoidance/ArcherBourneDecomposition.lean). The local file uses flattened imports and makes `composition_index_sum` available to the new proof. It also includes the original definition of classical pattern containment from lines 36–38 of [DerangementRatioNonconvergence.lean](https://github.com/the-omega-institute/trureturing/blob/7b64cef0618d670686d1dcafdc47236cb7a8b312/D5/S1/Words/Patterns/DerangementRatioNonconvergence.lean).
- `UpstreamRotation.lean` adapts lines 1–44, 98–104, 213–239 and 246–347 of [RotationSumPowerPatternAvoidance.lean](https://github.com/the-omega-institute/trureturing/blob/7b64cef0618d670686d1dcafdc47236cb7a8b312/D5/S3/ConceptDynamics/PatternAvoidance/RotationSumPowerPatternAvoidance.lean). The local copy uses flattened imports and exposes the tagged positions, order, rotation map, and blockwise lemmas needed to connect the new finite-state computation to permutation powers.

The remaining five Lean modules implement the arbitrary-family argument in this package. Mathlib and its transitive packages retain their respective licenses.

