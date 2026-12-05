# The generating function for permutations avoiding 1–23–4

**Hrishikesh Huilgolkar.** AI tools assisted with the formalization. Sergi Elizalde asked how quickly the number of these permutations grows. David Callan proved a recurrence for the exact counts. The Lean result here gives a formula for their ordinary generating function. The multiplicative asymptotic in the numbered manuscript still needs a complete formal proof. [Elizalde, §§6–7](https://arxiv.org/pdf/math/0505254#page=10) · [Callan’s enumeration](https://arxiv.org/abs/1008.2375) · [Manuscript](../../powered-catalan-binary/full-asymptotic.md)

Write $a_n$ for the number of permutations of $n$ entries with no increasing subsequence of four whose middle two entries occupy adjacent positions. Let $A(z)=\sum_{n\ge0} a_n z^n$. Set

$$P_m(z)=\prod_{i=0}^{m-1}(1-iz)^{-1},\qquad Q_j(z)=\sum_{k\ge0} P_{j+k}(z)/k!.$$

Lean proves the formal power series identity

$$A(z)\bigl(Q_0(z)-zQ_1(z)\bigr)=Q_0(z).$$

The constant coefficient of the factor multiplying $A(z)$ is $e$, so the identity determines every $a_n$. Each coefficient of the infinite sum defining $Q_j$ converges absolutely. The proof uses the actual finite permutations at each size, including the empty permutation. [Checked Lean source](PoweredCatalanGeneratingFunction.lean)

The main declarations are `PoweredCatalanSeries.avoidance_generating_function`, `product_series_factors` and `denominator_constant`. The file also proves that the factorial-ratio correction in the manuscript tends to $e^{-1}$. The saddle-point estimate and its transfer to the coefficients of $A$ remain to be checked.

The single file includes its permutation-counting dependencies. In the collection’s pinned Lean 4.33.1 and Mathlib environment, run `lake env lean -DwarningAsError=true PoweredCatalanGeneratingFunction.lean`. [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
