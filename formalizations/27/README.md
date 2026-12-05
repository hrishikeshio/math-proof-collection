# Item 27. The exponential rate for permutations avoiding 12–34

**Hrishikesh Huilgolkar.** The standalone Lean proof in **BevanCheonKitaevGrowth.lean** establishes Conjecture 13 of Bevan, Cheon and Kitaev. If $A_n$ counts permutations of length $n$ avoiding two disjoint adjacent rises with all four values increasing, then

$$\lim_{n\to\infty}(A_n/n!)^{1/n}=\frac{1}{\log 4}.$$

The theorem is named **SeparatedRises.Direct.bevan_cheon_kitaev_conjecture_13**. It has no hypotheses. The proof checks the cardinalities of the actual permutations, the equality with the probability for independent uniform draws, and the one-dimensional integral recurrence for their valid continuations. It proves $A_n/n!\ge(\log 4)^{-n}$ for every $n$, and for each $0<r<\log 4$ gives $A_n/n!\le C_r r^{-n}$ for every $n$. The authors previously proved a lower bound in their Proposition 12. [Journal article, §3.2](https://doi.org/10.1016/j.ejc.2024.104117) · [Authors’ preprint](https://arxiv.org/abs/2311.08023)

## Checked results toward Conjecture 14

**BevanCheonKitaevGeneratingFunction.lean** identifies the actual permutation series $G(z)=\sum_{n\ge0}(A_n/n!)z^n$ throughout $0\le z<R=\log 4$. With $E=e^z$, Lean proves

$$
G(z)=\exp\left(\frac z2+\frac12\int_1^E\frac{E}{v^2-Ev+E}\,dv\right),
\qquad
G(z)\sim 2e^{-3}\exp\left(\frac{\pi}{\sqrt{R-z}}\right)\quad (z\uparrow R).
$$

The theorems are **SeparatedRises.Exact.hasSum_actual** and **SeparatedRises.Analytic.generating_singularity**. The proof evaluates the real integral and verifies the first-order differential equation for $\log G$. Conjecture 14 concerns the asymptotic of each individual coefficient. Its complex coefficient-extraction argument is given in the research manuscript and remains outside these Lean theorems. [Research manuscript](../../vincular-pair-ascents/exact-asymptotics.md)

**BevanCheonKitaevStretchedGrowth.lean** also proves a sharp upper limit for individual coefficients. With $p_n=A_n/n!$, its theorem **SeparatedRises.Asymptotic.stretched_limsup** states

$$\limsup_{n\to\infty}\frac{\log(R^n p_n)}{n^{1/3}}=3\left(\frac{\pi}{2\sqrt R}\right)^{2/3}.$$

Every larger threshold eventually bounds the sequence from above, and every smaller threshold is exceeded at arbitrarily large lengths. The proof tests the positive series at radii approaching $R$. An all-length lower asymptotic, the power $n^{-5/6}$ and the multiplicative constant remain to be formalized.

Two independent checks are also included. **SeparatedRises.lean** formalizes the authors’ §3.1 rank production for every length. **LogarithmicRate.lean** proves the same exponential constant for the manuscript’s shorter logarithmic recurrence. The direct proof of Conjecture 13 uses the integral comparison and does not require identifying this shorter recurrence with the permutation counts. The new generating-function file establishes the differential equation for the actual series. The separate logarithmic recurrence file and its coefficient definitions have not been formally identified with that differential equation.

## Reproduce the checks

Copy each file to the root of a Lean 4.33.1 project with the matching Mathlib. The files are self-contained and can be checked independently.

```sh
lake env lean BevanCheonKitaevGrowth.lean
lake env lean BevanCheonKitaevGeneratingFunction.lean
lake env lean BevanCheonKitaevStretchedGrowth.lean
lake env lean SeparatedRises.lean
lake env lean LogarithmicRate.lean
```

Each file prints its theorem’s axiom dependencies. They are **propext**, **Classical.choice**, and **Quot.sound**.
