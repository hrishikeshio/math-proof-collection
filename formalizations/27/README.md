# Item 27. Counting permutations that avoid 12–34

**Partial Lean formalization by Hrishikesh Huilgolkar.** Bevan, Cheon and Kitaev published the rank counting rule in §3.1. Their Conjectures 13 and 14 in §3.2 ask for the exponential growth rate and the full asymptotic equivalent of the permutation counts. [Journal article](https://doi.org/10.1016/j.ejc.2024.104117) · [Authors’ preprint](https://arxiv.org/abs/2311.08023)

In an occurrence of 12–34, two disjoint adjacent pairs both rise, and all four values increase in positional order. The theorem `SeparatedRises.count_eq_production` equates the number of avoiding permutations of `Fin n` with an integer recurrence for every `n`, including zero. Its two state variables are the lowest ascent top seen so far and the last rank. The proof shows that every permutation has a unique last-rank insertion and verifies exactly which insertions preserve avoidance. It uses zero-based ranks.

`LogarithmicRate.lean` proves that the normalized coefficients of the manuscript’s logarithmic recurrence have exponential rate exactly (1/log 4). At radii below (log 4), the exponential convolution kernel bounds the rescaled coefficients above. At radii above (log 4), finite partial sums of that kernel bound the logarithmic derivative coefficients away from zero. The proof transfers these estimates to the coefficient sequence `SeparatedRises.Analytic.b 1`. [Manuscript and recurrence](../../vincular-pair-ascents/exact-asymptotics.md)

**Remaining identity for Conjecture 13.** A Lean proof must still show, for every natural number `n`, that `SeparatedRises.Analytic.b 1 n = (SeparatedRises.count n : ℝ) / n.factorial`. The manuscript obtains this identity from the generating function of valid continuations. Conjecture 14 additionally requires the stretched-exponential term and its prefactor. Neither conjecture has a complete Lean proof in these two files.

From the root of a Lean 4.33.1 project with Mathlib, copy the two Lean files into the project and run:

```sh
lake env lean SeparatedRises.lean
lake env lean LogarithmicRate.lean
```

Each file prints the dependencies of its main theorem: `propext`, `Classical.choice`, and `Quot.sound`.
