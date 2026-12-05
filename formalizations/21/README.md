# Item 21 · Fixed-perimeter integer tetrahedra

Hrishikesh Huilgolkar

**Partial Lean formalization.** Lean proves that the actual labeled tetrahedron count has a limit after division by $n^5$ and identifies that limit with a six-dimensional Feynman integral. It also checks an exact rational quadrature inequality. The step bounding that integral by the checked quadrature remains open in this package. The collection manuscript supplies the mathematical argument for excluding the proposed integer denominator. [Manuscript and certified interval](../../integer-tetrahedra/perimeter-constant.md)

East, Hendriksen and Park's Conjecture 4.1 proposes that the number of congruence classes of integer tetrahedra of perimeter n is asymptotic to $n^5/229024$. Their equivalent Conjecture 4.2 predicts $3n^5/28628$ for labeled tetrahedra. The paper describes the denominator as tentative. [Original conjectures, §4](https://arxiv.org/pdf/2112.00899#page=12) · [Published paper](https://doi.org/10.1016/j.comgeo.2022.101915)

## What Lean proves

- **The count limit.** Let p be the mass of the realizability region under six independent unit exponential edge densities. The labeled count divided by $n^5$ tends to $p/120$. The proof builds the geometric tetrahedron from three independent real edge vectors, identifies its Gram matrix, proves the region boundary has measure zero, and takes the limit of the integer perimeter grids. The final theorem is `TetrahedronGeometry.labeled_exp_asymptotic`. [Geometry source](TetrahedronGeometry.lean)
- **The finite certificate.** `TetrahedronQuadrature.exact_cubature_below_prediction` proves that the specified unrounded cubature is strictly smaller than $2880/229024$, the value of p predicted by Conjecture 4.2. The integer upper sum is 7591170150416193 at scale $2^{65}$, before multiplying by $192/\pi$. The file also proves one-coordinate comparison inequalities and checks the reduction of 720 edge orders to 30 representatives. [Certificate source](TetrahedronCertificate.lean)
- **A scalar integral.** For every positive edge length the Gaussian substitution in `TetrahedronSchwinger.schwinger` proves the Schwinger identity used in the change to a Feynman integral. [Integral source](TetrahedronSchwinger.lean)
- **Jandhyala’s Feynman integral.** `TetrahedronTransform.feynman_mass` proves that $p$ is $4/\pi$ times the integral of $e^{-\sum\beta_i}\prod\sqrt{\beta_i}/U(\beta)^2$ over six positive real coordinates. The 16 terms of $U$ correspond to complements of spanning trees of the tetrahedral graph. The derivation proves the Schwinger formula, the rank-three matrix-gamma normalization $\pi^2/(2\det(A)^2)$, and the Jacobians through to the six Feynman parameters. [Self-contained Feynman source](TetrahedronFeynman.lean)

Vamshi Jandhyala published the Feynman integral transformation in October 2026 and reported $p\approx0.0125749944167$ from two numerical calculations. His account identifies the analytic inputs quoted in his own Lean work. The remaining formal comparison here must pass from his integral to ordered sectors of five ratios, apply the one-coordinate inequalities across each sector, and identify the result with the certified finite sum. [Jandhyala’s preprint and code](https://vamshij.com/research/broken-stick-feynman/)

## Reproduction

Use Lean 4.33.1 with mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. From a Lake project with that toolchain and built dependency, run each file independently, supplying its path from the project directory. The Feynman source includes its geometric and scalar dependencies. The certificate performs its finite arithmetic in the Lean kernel and takes considerably longer than the other files. [Pinned mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

```text
lake env lean -j 2 path/to/TetrahedronGeometry.lean
lake env lean -j 2 path/to/TetrahedronCertificate.lean
lake env lean -j 2 path/to/TetrahedronSchwinger.lean
lake env lean -j 2 path/to/TetrahedronFeynman.lean
```

Each file includes `#print axioms` for its public results. The checked proofs use only `propext`, `Classical.choice`, and `Quot.sound`.

| File | SHA-256 |
| --- | --- |
| TetrahedronGeometry.lean | `567eb39abaff762335b5bd084a20d22db6bc92bb79d690ae33f6d816aefc90b7` |
| TetrahedronCertificate.lean | `4883f78baea51756ec9f6267867be5261bbdafcc85b3adbd30c8d953ac0ff34c` |
| TetrahedronSchwinger.lean | `55f958c9bf3cf97308792fede9ebfd292d0cf013c4ad60e4c67d0dab203d2a81` |
| TetrahedronFeynman.lean | `0fa93222b1a673ef7a67d6bbf1ecf2764240dde265d49a4ee5cc3a4693a0fb94` |

