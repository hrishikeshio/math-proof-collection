# Item 38. Cowan’s separable derangement conjectures

Hrishikesh Huilgolkar prepared this Lean formalization with AI assistance.

Write \(s_n=|\operatorname{Av}_n(2413,3142)|\), \(d_n\) for the number of derangements in that class, and \(q_n=d_n/s_n\). The target in the [manuscript](../../derangement-proportions/separable-derangement-constant.md) is \((\log n)^2q_n\to F(0)(1+1/a(0))/2>0\), with \(F\) a normalized positive harmonic function for the killed integer walk. The proposed \(1/\log n\) scale and constant \(1/[\pi(3\sqrt2-4)]\) are Cowan’s Conjectures 11–12. Davis established the zero limit, excluded fixed power laws, and gave bounds between inverse powers of the logarithm. [Cowan](https://doi.org/10.5281/zenodo.22044502) · [Davis, limit and supporting proofs](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/) · [Davis, logarithmic bounds](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/)

## Lean scope

- [SeparableSource.lean](SeparableSource.lean) defines the actual permutation counts. It proves the exhaustive and exclusive direct-or-skew root classification, the unique standardized split at each specified cut, and a bijection with the least-cut binary expressions. The bijection gives exact counts with or without a specified displacement, using the shift identities for direct and skew sums. The file also proves the equal sign weights and derives the main-diagonal limit and both negative answers from the two actual signed limits.
- [SeparableHarmonic.lean](SeparableHarmonic.lean) proves existence and uniqueness for an abstract kernel with the required comparison functions and summability.
- [SeparableSurvival.lean](SeparableSurvival.lean) converts weighted endpoint concentration and a conserved harmonic moment into the corresponding survival limit.
- [SeparableTransfer.lean](SeparableTransfer.lean) bounds the probability transfer on good records by the absolute early error plus the conditional late error times the early surviving mass. A second bound controls residual hits from joint atom bounds and the expected range at each remaining size.

- [SchroederChildren.lean](SchroederChildren.lean) constructs the alternating Schröder tree, counts the ways to complete a finite record by a permutation of the required size, and tracks displacement at every recorded node. Cinna Davis previously formalized finite record counts and direct and skew displacement identities. [Davis’s verification history, 26 November](https://itsdavis.com/solved-conjectures/history/#2026-11-26-verify-finite-spine-record-counts-for-separable-derangements)
- [SchroederInterior.lean](SchroederInterior.lean) proves an exact test for a diagonal hit inside a recorded branch. If the tree has $n$ leaves and the side branches account for $l$ of them, every displacement with $|d| \le n-2l$ can be tested using the direct side branches and one translated displacement in the remaining tree. [Verification and hashes](Verification-SchroederInterior.txt)

### Size law and finite records

At size $n\ge2$ the number of separable permutations with either specified root sign is the small Schröder number $b_n$. Lean proves this for the actual permutations used in the conjecture. Davis and the CKZ development previously verified the corresponding enumerations. [Tree and permutation counts](SchroederTreeCount.lean) · [Davis’s formalization](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/formalization/) · [Earlier CKZ cardinality theorem](https://github.com/1337isnot1337/solved-conjectures/blob/f80374b50ee926c3324ab5b2e51ea6b87f142292/lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/ActualCardinality.lean)

Write $R=3-2\sqrt2$ and $w_n=b_n R^n$. The checked inequalities give $1/48\le n\sqrt n\,w_n\le1/4$ at each $n\ge2$. For $2\le m\le n$ they also give $1\le w_m/w_n\le n(n-1)/(m(m-1))$. This directly compares a finite record with its critical weight, including when the two sizes are close. [Coefficient identity](SchroederSizeSeries.lean) · [Catalan estimates](SchroederCriticalMass.lean) · [Size bounds](SchroederSizeBounds.lean) · [Size ratio](SchroederSizeRatio.lean)

For $H\ge1$ independent critical side trees, the probability that their total number of leaves equals any particular integer is at most $16384/H^2$. Lean checks the generating function, normalization and Fourier inversion for these tree counts. [Fourier estimates](SchroederAtoms.lean) · [Actual size distribution](SchroederLaw.lean)

To refute Cowan's conjectures it would suffice to bound the chance that the direct side branches all miss the diagonal through an initial segment of the tree. Lean proves the transfer from such a bound with exponent $3/2$, together with a polynomial bound for excluded records, to $(\log n)q_n\to0$. The finite count comparison in this transfer is unconditional. [Finite record proof](SeparableUpper.lean) · [Precise hypotheses and conclusion](SeparableUpperConcrete.lean) · [Verification and source hashes](Verification-SizeLaws.txt)

The square-log limit for the actual counts remains open in Lean. Davis proved two-sided occupation estimates up to constant factors. The candidate proof needs a sharp estimate with a controlled error to obtain the logarithmic barriers for the concrete walk. It also needs endpoint concentration and the expected range at each finite size and root sign. [Davis’s logarithmic bounds, §1](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/)

### A shorter route to the original conjectures

Both conjectures would fail if the chance that a random separable permutation moves every card, multiplied by the logarithm of its size, tends to zero. Lean now reduces this conclusion to a single inequality on the actual permutations. In the formula below, $a(x)$ is the probability that every side branch at a direct root misses diagonal $x$. The random integer $J$ is the shift at a skew root. One needs some $\beta>1$ and $C\ge0$ such that $a(x)\,\mathbb E[f(x+J)]\le f(x)$ for every integer $x$, where $f(x)=C+\log(2+|x|)^\beta$. This inequality remains to be proved. [Conditional Cowan theorem](SchroederCowanBarrier.lean) · [Actual transition and survival](SchroederPrefixLaw.lean) · [Checked source hashes](Verification-Barrier.txt)

Lean checks the normalization of the record distribution, the bound on the probability of excluded records, and the Fourier transform of the actual shifts. These results justify the passage from a finite permutation to the inequality above. The occupation calculation also gives a lower bound from four moments, conditional on their asymptotics. [Record coverage](SchroederRecordCoverage.lean) · [Shift transform](SchroederPrefixFourier.lean) · [Occupation moments](SchroederOccupationMoments.lean) · [Walk and cutoff checks](Verification-WalkCoverage.txt)

It suffices to establish the inequality with $C=0$ outside a finite set. Each remaining displacement can be reached by a concrete side branch, which allows a constant to handle the finite set. Lean also checks the sharp leading coefficient of the shift probability and the exact formula relating a branch hit to the killing probability $1-a(x)$. [Finite set](SchroederBarrierCore.lean) · [Shift tail](SchroederSkewLaw.lean) · [Killing probability](SchroederKillingFromOccupation.lean) · [Verification](Verification-Sharp.txt)

For the specific choice $\beta=1.01$, Lean bounds the increase in $f$ caused by an actual skew step. If $b=\lim_{k\to\infty}k^{3/2}\Pr(J=k)$, it is sufficient to prove $\sqrt{|x|}\log(2+|x|)(1-a(x))\ge 8.2b$ at all sufficiently large displacements. Lean also proves that four precise estimates for the unscaled number of points on a diagonal would imply this bound. The four estimates are hypotheses of that theorem. [Paired drift and sufficient lower bound](SchroederOccupationCriterion.lean) · [Four-moment criterion](SchroederMomentScaling.lean) · [Drift verification](Verification-Drift.txt) · [Moment verification](Verification-MomentCriterion.txt)

The [analytical audit](Analytic-audit.md) derives the required constants from Davis’s renewal identities on paper. It also gives a shorter proof of the upper bound on the number of occupied diagonals. The audit identifies which Green-function and Fourier estimates still need a formal proof for these permutations.

## Reproduce the checks

Use Lean `leanprover/lean4:v4.33.1` with mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory in a project at that revision, the following POSIX command rebuilds the finite record and size-law modules in dependency order. [Original verification](Verification.txt) · [Schröder-tree verification](Verification-Schroeder.txt) · [Size-law verification](Verification-SizeLaws.txt)

```sh
lake env sh -eu -c '
  export LEAN_PATH=".:${LEAN_PATH}"
  for module in SeparableSource SchroederChildren SchroederInterior SchroederTreeCount \
    SchroederCriticalMass SchroederSizeSeries SchroederSizeBounds SchroederSizeRatio \
    SchroederAtoms SchroederLaw SeparableUpper SeparableUpperConcrete \
    SchroederWalk SchroederRootLaw SchroederRecordCutoff SchroederRecordCoverage \
    SeparableDriftIntegral SchroederDisplacementLaw SchroederUpperSurvival \
    SchroederPrefixLaw SchroederPrefixFourier SchroederThreeHalves \
    SchroederBarrierEndpoint SchroederCowanBarrier SchroederOccupationMoments SchroederConcaveDrift \
    SchroederTail SchroederSkewTail SchroederSkewLaw SchroederBarrierCore SchroederKillingFromOccupation \
    SchroederDriftTail SchroederPairedDrift SchroederDriftCoefficient SchroederAveragePair \
    SchroederOccupationCriterion SchroederFourMomentCriterion SchroederMomentScaling
  do
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
'
```

From the Left to Solve Windows workspace these commands use the installed pinned toolchain and the shared research CPU limit.

```powershell
. ./Limit-ResearchCpu.ps1
./formal-submissions/Check-Manuscript.ps1 .publication-work/proof-collection-2026-12-05/formalizations/38/SeparableSource.lean
./formal-submissions/Check-Manuscript.ps1 .publication-work/proof-collection-2026-12-05/formalizations/38/SeparableHarmonic.lean
./formal-submissions/Check-Manuscript.ps1 .publication-work/proof-collection-2026-12-05/formalizations/38/SeparableSurvival.lean
./formal-submissions/Check-Manuscript.ps1 .publication-work/proof-collection-2026-12-05/formalizations/38/SeparableTransfer.lean
```

## Size of the transfer error in the manuscript

The two-stage estimate in the [manuscript](../../derangement-proportions/separable-derangement-constant.md) gives an explicit error rate for the main diagonal. Set \(H_0=\lfloor n^{1/4}\rfloor\), \(H=\lfloor\sqrt n/\log^{1/8}n\rfloor\), and \(u=n/\log^{1/8}n\). Discard early records of total side size above \(n^{3/4}\). Their probability is \(O(n^{-1/8})\) under the infinite law, and the ratio of the finite and infinite masses of each remaining record is \(1+O(n^{-1/4})\). Summing that ratio also bounds the discarded finite mass by \(O(n^{-1/8})\).

Given a retained early record of side size \(l\le n^{3/4}\), the remaining finite tree is uniform at size \(m=n-l\) with its specified root sign. Discard late records with new side size exceeding \(u\). The infinite probability of that event is \(O(H/\sqrt u)=O(\log^{-1/16}n)\). The probability ratio on the retained late records is \(1+O(u/n)\), uniformly in the early record, so the discarded finite mass and the difference in the continuation probabilities are both \(O(\log^{-1/16}n)\). On these records the side size at all levels together is \(o(n)\). At each skew level the displacement of a side leaf has magnitude at least \(n-4(l+u)\), since the continuing child accounts for at least \(n-l-u\) leaves and bounds the skew shift from below up to the other side sizes, ancestor shifts, and the internal displacement. Hence no skew-side leaf can contribute a main-diagonal hit.

For each retained early record the joint atom for late side size and shift is at most \(O(H^{-4})\), and the finite-to-infinite ratio is bounded by two for large \(n\). At a specified late side size \(\ell\le u\), summing the residual hitting probability over all shifts gives its expected range at size \(m-\ell\). The uniform \(O(n/\log n)\) range bound therefore gives a conditional residual error at most \(O(H^{-4}n^2/\log n)=O(\log^{-1/2}n)\). Both conditional errors matter only on early records with no direct-side hit. The barrier gives those records mass \(O(1/\log^2 n)\) for either root sign. The resulting absolute difference between the finite avoidance probability and the infinite-spine survival probability at depth \(2H\) is \(O(n^{-1/8}+\log^{-33/16}n)=o(1/\log^2 n)\). The harmonic endpoint argument controls the infinite-spine survival probability at this same scale.

## What would certify a numerical constant

Cowan’s proposed numerical value is for \(\lim_n (\log n)q_n\). The manuscript’s square-log theorem would make that limit zero. Its own positive constant \(A\) is at scale \((\log n)^{-2}\) and is specified by the harmonic boundary problem.

For a numerical certificate for \(A\), fix \(M\) and let \(F_M\) solve the finite Dirichlet problem on \((-M,M)\) with exterior values \(L(x)^2\), where \(L(x)=\log(2+|x|)\). An effective relative barrier bound \(|F(x)/L(x)^2-1|\le\epsilon_M\) for \(|x|\ge M\) implies \((1-\epsilon_M)F_M(0)\le F(0)\le(1+\epsilon_M)F_M(0)\) by comparison. The manuscript’s barriers give a convergent choice \(\epsilon_M=O(\log L(M)/L(M))\). Numerical enclosures require explicit constants in that bound.

At each fixed displacement, a cutoff on the size of the Boltzmann side tree bounds the error in its occupation probability by the omitted Boltzmann mass. That mass equals one minus the exact partial mass from the Schröder series at \(R\). The same enclosures then give \(a(x)\), including \(a(0)\). The coefficients of \((1-Q)^{-1}\) determine the transition kernel, with power-law coefficient bounds controlling its omitted tail even against the exterior log-square boundary values. Enclosing the resulting finite linear system is valid because its nonnegative interior transition matrix has maximum row sum below one. These ingredients would give error bounds for \(A=F(0)(1+1/a(0))/2\).
