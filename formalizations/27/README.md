# Item 27. The full asymptotic count for permutations avoiding 12–34

**Hrishikesh Huilgolkar.** Let $A_n$ count permutations of length $n$ avoiding two disjoint adjacent rises with all four values increasing. Put $p_n=A_n/n!$, $R=\log 4$ and $k=(\pi/(2\sqrt R))^{2/3}$. The standalone Lean proof in **BevanCheonKitaevStretchedGrowth.lean** establishes Conjecture 14 of Bevan, Cheon and Kitaev with exact constants.

$$p_n\sim\frac{2e^{-3}\sqrt{k}}{\sqrt{3\pi}}\,n^{-5/6}R^{-n}\exp(3k n^{1/3}).$$

The main theorem is **SeparatedRises.Asymptotic.bevan_cheon_kitaev_conjecture_14**. It proves that the ratio of $p_n$ to the displayed expression tends to one. In the authors’ notation $A=2e^{-3}\sqrt{k}/\sqrt{3\pi}$, $\mu=\exp(3k)$ and $\beta=-5/6$. The values are approximately $0.03570604$, $37.92669$ and $-0.83333$, respectively. [Journal article, §3.2](https://doi.org/10.1016/j.ejc.2024.104117) · [Authors’ preprint, §3.2](https://arxiv.org/html/2311.08023#S3.SS2) · [Research manuscript](../../vincular-pair-ascents/exact-asymptotics.md)

## Checked steps

**BevanCheonKitaevGeneratingFunction.lean** identifies the actual permutation series $G(z)=\sum_{n\ge0}p_nz^n$ throughout $0\le z<R$. With $E=e^z$, Lean proves

$$
G(z)=\exp\left(\frac z2+\frac12\int_1^E\frac{E}{v^2-Ev+E}\,dv\right),
\qquad
G(z)\sim 2e^{-3}\exp\left(\frac{\pi}{\sqrt{R-z}}\right)\quad (z\uparrow R).
$$

The theorems are **SeparatedRises.Exact.hasSum_actual** and **SeparatedRises.Analytic.generating_singularity**. The proof evaluates the real integral and verifies the first-order differential equation for $\log G$.

**BevanCheonKitaevStretchedGrowth.lean** establishes the complex continuation of $G(Rw)$ on $|w|<1$, verifies the amplitude at $w=1$ uniformly within the disk, and extracts the coefficients with Cauchy’s formula. Its Gaussian angular limit gives the leading constant and the factor $n^{-5/6}$. The file also includes the independent real-variable estimate **SeparatedRises.Asymptotic.stretched_limit**.

$$\lim_{n\to\infty}\frac{\log(R^n p_n)}{n^{1/3}}=3k.$$

The proof of this logarithmic limit uses three real radii to estimate cumulative coefficients and a lower bound on the coefficients of the logarithmic derivative. The theorem **SeparatedRises.Taylor.scaled_actual**, in the same file, identifies the manuscript’s shorter logarithmic recurrence with $t^n p_n$ for every real $t$ and every length $n$.

**BevanCheonKitaevGrowth.lean** gives the direct proof of Conjecture 13, namely $(p_n)^{1/n}\to1/R$. **SeparatedRises.lean** formalizes the authors’ §3.1 rank production for every length. **LogarithmicRate.lean** gives rate estimates for the shorter recurrence.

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
