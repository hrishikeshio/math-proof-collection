# Item 21 · The leading coefficient for integer tetrahedra

**Hrishikesh Huilgolkar.** AI tools assisted with the formalization and verification.

Lean disproves the proposed value of the leading coefficient in East, Hendriksen and Park’s Conjecture 4.1. For the number of congruence classes of nondegenerate integer-edge tetrahedra of perimeter $n$, the limit of the count divided by $n^5$ is strictly smaller than $1/229024$. The authors’ labeled coefficient $3/28628$ in Conjecture 4.2 is also too large. The paper describes its proposed denominator as tentative. [Original conjectures, §4](https://arxiv.org/pdf/2112.00899#page=12) · [Published paper](https://doi.org/10.1016/j.comgeo.2022.101915)

The proof counts positive integer edge assignments that arise from a real tetrahedron with nonzero volume. The unlabeled count identifies two assignments if a single permutation of the four vertices carries one to the other. This is the source’s orbit model. The proof also checks that two ordered realizations with the same six lengths are related by an orthogonal transformation after translation. [Orbit model, equation (2.2)](https://arxiv.org/pdf/2112.00899#page=4)

## Proof and attribution

1. The labeled lattice count divided by $n^5$ tends to $p/120$, where $p$ is the probability that six independent unit-exponential lengths form a tetrahedron on six specified edges. The proof takes the lattice limit over the unit simplex and verifies the Gram-determinant boundary has measure zero.
2. The Schwinger integral and a three-dimensional matrix-gamma integral give Vamshi Jandhyala’s integral representation for $p$. Jandhyala had already derived the representation and computed $p\approx0.0125749944167$ numerically. His derivation and numerical estimates are credited here. [Jandhyala’s account and code](https://vamshij.com/research/broken-stick-feynman/)
3. The 720 orderings of the six edges reduce to 30 integrals over five ratios. Each admits a positive quadrature upper bound. Lean checks the reduction, the variable-by-variable inequalities including boundary nodes, and all 30 finite arithmetic bounds. In units of $2^{-65}$, the directed-rounded integer sum is exactly 7591170150416193, before the normalization $192/\pi$.
4. The nonidentity permutations of the vertices contribute only $O(n^4)$ fixed edge assignments. East, Hendriksen and Park used this argument to prove the labeled and unlabeled conjectures equivalent. The Lean proof derives the limit $p/2880$ for the actual quotient count. [Authors’ comparison, §4](https://arxiv.org/pdf/2112.00899#page=13)

Lean also proves that the actual positive denominator exceeds the exact rational value 229024.59. The theorem is `TetrahedronFinal.true_perimeter_denominator`.

The manuscript gives the two-sided numerical enclosure $229025.9466171<C<229025.9466185$ for the actual denominator $C$. The Lean disproof only requires a directed upper bound for $p$. [Manuscript and two-sided certificate](../../integer-tetrahedra/perimeter-constant.md)

## Reproduce the formal proof

[TetrahedronExclusion.lean](TetrahedronExclusion.lean) contains the full proof in a single source file. Use Lean 4.33.1 and a built mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that Lake project, run the following command. The finite upper certificate accounts for most of the check time. [Pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

```console
lake env lean -j 2 /path/to/TetrahedronExclusion.lean
```

The final theorems are `TetrahedronFinal.ehp_conjecture_4_1_false` and `TetrahedronFinal.ehp_conjecture_4_2_false`. Both also appear in the equivalent ratio-to-one formulation with the suffix `_ratio_false`. Each axiom report contains only `propext`, `Classical.choice` and `Quot.sound`. The [SHA-256 manifest](SHA256SUMS) identifies the complete proof and the four independently checkable component sources.

The component files remain available for readers interested only in the [geometric lattice limit](TetrahedronGeometry.lean), [finite certificate](TetrahedronCertificate.lean), [Schwinger identity](TetrahedronSchwinger.lean) or [Feynman integral](TetrahedronFeynman.lean).
