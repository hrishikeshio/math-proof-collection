# Item 27. The exponential rate for permutations avoiding 12–34

**Hrishikesh Huilgolkar.** The standalone Lean proof in **BevanCheonKitaevGrowth.lean** establishes Conjecture 13 of Bevan, Cheon and Kitaev. If $A_n$ counts permutations of length $n$ avoiding two disjoint adjacent rises with all four values increasing, then

$$\lim_{n\to\infty}(A_n/n!)^{1/n}=\frac{1}{\log 4}.$$

The theorem is named **SeparatedRises.Direct.bevan_cheon_kitaev_conjecture_13**. It has no hypotheses. The proof checks the cardinalities of the actual permutations, the equality with the probability for independent uniform draws, and the one-dimensional integral recurrence for their valid continuations. It proves $A_n/n!\ge(\log 4)^{-n}$ for every $n$, and for each $0<r<\log 4$ gives $A_n/n!\le C_r r^{-n}$ for every $n$. The authors previously proved a lower bound in their Proposition 12. [Journal article, §3.2](https://doi.org/10.1016/j.ejc.2024.104117) · [Authors’ preprint](https://arxiv.org/abs/2311.08023)

**Conjecture 14 remains unformalized.** It asks for the stretched-exponential term and polynomial prefactor. The research manuscript gives an explicit equivalent and a proof. The standalone Lean result above proves the exponential rate. [Research manuscript](../../vincular-pair-ascents/exact-asymptotics.md)

Two independent checks are also included. **SeparatedRises.lean** formalizes the authors’ §3.1 rank production for every length. **LogarithmicRate.lean** proves the same exponential constant for the manuscript’s shorter logarithmic recurrence. The direct proof of Conjecture 13 uses the integral comparison and does not require identifying this shorter recurrence with the permutation counts. That coefficient identity remains unformalized.

## Reproduce the checks

Copy each file to the root of a Lean 4.33.1 project with the matching Mathlib. The files are self-contained and can be checked independently.

```sh
lake env lean BevanCheonKitaevGrowth.lean
lake env lean SeparatedRises.lean
lake env lean LogarithmicRate.lean
```

Each file prints its theorem’s axiom dependencies. They are **propext**, **Classical.choice**, and **Quot.sound**.
