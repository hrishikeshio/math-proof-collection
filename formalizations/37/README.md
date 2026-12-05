# Item 37. Derangement proportions in permutation classes

Hrishikesh Huilgolkar · AI-assisted mathematics and Lean formalization

**Verified result.** Every rational number in [0,1] occurs as the limiting proportion of fixed-point-free permutations in an infinite permutation class. For 0<p<q the class has exactly q permutations and p derangements at every sufficiently large length. The identity class gives 0. Cyclic shifts of the increasing permutation give 1.

Vincent Vatter asks which proportions are attainable immediately after Question 4.3. The numbered question asks which infinite classes have a limit. Vatter gives 1/e for all permutations and 9/16 for permutations avoiding 123. His update credits Wenlin Zhang and Haobo Ma with the values k/(k+1). [Journal paper, printed p. 18](https://dmtcs.episciences.org/en/articles/17543/download#page=18) · [Update, printed p. 32](https://dmtcs.episciences.org/en/articles/17543/download#page=32)

## What Lean checks

| Source | Result |
| --- | --- |
| `RationalDerangements.lean` | `VatterRange.rational_attainment`, `VatterRange.limit_zero`, `VatterRange.limit_one` for actual permutations of `Fin n` with classical pattern containment. |
| `PermutationDiagram.lean` | Injective integer coordinates define a standardized permutation, and containment preserves both coordinate orders. |
| `TwoChainBound.lean` | Permutations covered by two increasing subsequences form a class with at most 4ⁿ members of length n. |
| `ForkAntichain.lean` | The double-ended fork and its isolated padding give any prescribed finite number of independent choices at every sufficiently large length. Forks have a two-chain cover. The two branch vertices determine the length of the spine under containment. |
| `SelectablePatterns.lean` | `VatterFork.continuum_weights` realizes each real weight in an overlapping digit interval as the normalized tail of the ordinary counting series of a hereditary permutation class. |
| `RealWeight.lean` | Geometric digit expansion with overlapping digits, successive cutoff interpolation, and a dominated-convergence ratio theorem. |
| `PositiveRenewal.lean` | A recurrence with positive coefficients on consecutive lags summing to one converges to a positive limit from positive bounded initial data. |

**Remaining formalization.** The paper constructs classes with every real *derangement proportion*. For irrational targets this release verifies the class construction for series weights. The step making those weights equal the limiting proportions of derangements in the final skew-sum classes remains outside this certificate. [Full manuscript](../../derangement-proportions/all-real-limits.md)

Albert, Brignall and Vatter supplied the double-ended-fork antichain used here. The formalization uses a fixed fork and pads its two ends with isolated singleton summands to obtain several choices per length. The two-chain estimate uses the colors of the positions and of the values. [Original antichain construction, §2](https://arxiv.org/abs/1212.3346)

## Reproduction

The package pins Lean and Mathlib at v4.33.1. In a checkout with the matching toolchain run

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

`Audit.lean` prints the axioms of the main theorems and their supporting lemmas. The expected output contains only `propext`, `Classical.choice`, and `Quot.sound`. SHA256SUMS records the file hashes.
