# Precise asymptotics for permutations avoiding 1–23–4

**Hrishikesh Huilgolkar.** AI tools assisted with the formalization. Sergi Elizalde asked how quickly the number of these permutations grows. David Callan proved a recurrence for their exact counts. Lean proves a multiplicative equivalent with an explicit leading constant. [Elizalde, §§6–7](https://arxiv.org/pdf/math/0505254#page=10) · [Callan’s enumeration](https://arxiv.org/abs/1008.2375) · [Manuscript](../../powered-catalan-binary/full-asymptotic.md)

Write $a_n$ for the number of permutations of $n$ entries with no increasing subsequence of four whose middle two entries occupy adjacent positions. With $T_n(x)=\sum_{k=0}^n S(n,k)x^k$ the classical Touchard polynomial, Lean proves

$$\lim_{n\to\infty}\frac{a_{n+2}}{\sqrt{T_n(e)T_{n+1}(e)}}=\frac{e^{e-2}}{\sqrt{2\pi}}.$$

Here $S(n,k)$ is a Stirling number of the second kind. The denominator uses two finite sums in $e$ and these integers. The proof connects them to Poisson moments, bounds the variance after weighting those moments by powers of the index, and compares the resulting half-integer moment to the original permutation counts. The declaration is `PoweredCatalanSeries.avoidance_touchard_polynomials`. [Lean proof](PoweredCatalanGeneratingFunction.lean)

The manuscript also gives a Lambert $W$ expression. Its last step uses the large-degree expansion of the classical Touchard polynomials. The finite-polynomial equivalent above is unconditional in Lean. The separate analytic conversion to the Lambert expression is given in the manuscript. [R. B. Paris, Theorem 1](https://arxiv.org/pdf/1606.07883#page=8) · [Calculation](../../powered-catalan-binary/full-asymptotic.md#A-finite-polynomial-equivalent)

## Generating function and moment estimates

Let $A(z)=\sum_{n\ge0}a_nz^n$. Set

$$P_m(z)=\prod_{i=0}^{m-1}(1-iz)^{-1},\qquad Q_j(z)=\sum_{k\ge0} P_{j+k}(z)/k!.$$

Lean proves the formal power series identity

$$A(z)\bigl(Q_0(z)-zQ_1(z)\bigr)=Q_0(z).$$

The constant coefficient of the factor multiplying $A(z)$ is $e$, so the identity determines every $a_n$. Each coefficient of the infinite sum defining $Q_j$ converges absolutely. The proof uses the actual finite permutations at each size, including the empty permutation. [Checked Lean source](PoweredCatalanGeneratingFunction.lean)

Write $b_m=[z^m]Q_1(z)$. Lean also verifies formula (3) of the manuscript, which expresses every $b_m$ as a sum of powers of nonnegative integers with fixed positive weights. In particular, $b_{m+1}^2\le b_m b_{m+2}$, and $b_{m+1}/b_m$ tends to infinity. The file checks the Stirling estimate for each weight, proves that the convolution error in formal division is negligible, and concludes that $a_{m+1}/b_m$ tends to $1/e$. [Manuscript, formulas (3)–(7)](../../powered-catalan-binary/full-asymptotic.md)

The main declarations are `PoweredCatalanSeries.avoidance_generating_function`, `Q_one_moment`, `Q_one_logconvex`, `stirling_weight_limit`, `successive_Q_growth` and `denominator_negligible`.

The single file includes its permutation-counting dependencies. In the collection’s pinned Lean 4.33.1 and Mathlib environment, run `lake env lean -DwarningAsError=true PoweredCatalanGeneratingFunction.lean`. [Pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
