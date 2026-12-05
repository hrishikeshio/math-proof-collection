# The limiting red fraction in a Pólya urn with a two-draw delay

**Hrishikesh Huilgolkar** · Lean formalization with AI assistance

An urn starts with $a$ red balls and $g$ green balls. Each draw samples from the balls currently in the urn and returns the sampled ball. A new ball of the sampled color enters immediately before the draw two steps later. The first two draws therefore use the original urn.

The distribution of the active red fraction converges to a probability measure with density

$$
\frac{ag\,\Gamma(a+g)}{a+g}\,
\frac{x^{a-1-x}(1-x)^{g-2+x}}{\Gamma(a+1-x)\,\Gamma(g+x)},\qquad 0<x<1 .
$$

The limiting distribution gives probability zero to both endpoints. The proof applies to all positive integer starting counts and, more generally, to all real starting masses $a,g\geq1$. Lean constructs a probability measure at each finite time by following the draw and reinforcement rules. The theorem `DelayedUrn.weak_convergence` proves convergence in mathlib’s topology on probability measures. [Probability measures and theorem](UrnMeasure.lean)

Matjaž Krnc asked how delays affect the red fraction for arbitrary delay distributions. Henry published numerical results for the two-draw example. This proof identifies the law for that particular delay. The written manuscript also gives an explicit variance when the two starting counts are one. [Original question](https://mathoverflow.net/q/347210) · [Henry’s answer](https://mathoverflow.net/a/518099) · [Broader Left to Solve entry](https://lefttosolve.com/p/mo-347210) · [Written argument](../../delayed-polya-urn/two-step-density.md)

On 1 December 2026 Dev Singh reported almost-sure convergence, variance bounds and a Gaussian limit as the delay grows. The preprint explicitly leaves the exact distribution at a fixed delay open. The formula above addresses that question at delay two. [Singh’s preprint, abstract](https://isitsolved.com/journal/2612.00602/a-polya-urn-with-delayed-reinforcement-variance-bounds)

The proof distinguishes the two possible colors waiting to enter the urn. The corresponding densities satisfy the exact transition rule. Comparing them with ordinary beta densities bounds their integrated error as the total number of balls grows. These bounds identify the limiting probability measure. [Transition rule](UrnKernel.lean) · [Beta comparison](BetaComparison.lean) · [Integral bounds](ErrorIntegral.lean)

Use Lean 4.33.1 and the mathlib revision in `lake-manifest.json`. Run `lake exe cache get` followed by `lake --wfail build`. The complete single-file proof can also be checked with `lake env lean DelayedUrnProof.lean`. [Single-file proof](DelayedUrnProof.lean)
