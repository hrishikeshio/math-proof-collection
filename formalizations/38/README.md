# Item 38. Cowan’s separable derangement conjectures

Hrishikesh Huilgolkar prepared this Lean formalization with AI assistance.

Write \(s_n=|\operatorname{Av}_n(2413,3142)|\), \(d_n\) for the number of derangements in that class, and \(q_n=d_n/s_n\). The target in the [manuscript](../../derangement-proportions/separable-derangement-constant.md) is \((\log n)^2q_n\to F(0)(1+1/a(0))/2>0\), with \(F\) a normalized positive harmonic function for the killed integer walk. The proposed \(1/\log n\) scale and constant \(1/[\pi(3\sqrt2-4)]\) are Cowan’s Conjectures 11–12. Davis established the zero limit, excluded fixed power laws, and gave bounds between inverse powers of the logarithm. [Cowan](https://doi.org/10.5281/zenodo.22044502) · [Davis, limit and supporting proofs](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/) · [Davis, logarithmic bounds](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/)

## Result for Cowan’s Conjectures 11 and 12

Choose a separable permutation of size $n$ uniformly at random. Let $q_n$ be the chance that every element moves. Lean proves that $q_n\log n$ tends to **zero**. Cowan predicted a positive limit in Conjecture 11 and proposed its value in Conjecture 12. The theorem rules out both predictions. The stronger square-log limit in the manuscript still needs a full formal proof. [Theorem](SchroederMomentConstants.lean) · [Verification](Verification-Cowan.txt) · [Mathematical argument and prior work](Moment-route.md)

The standalone submission states Cowan’s original positive-limit conjecture. Lean verified its negation and the stronger zero-limit theorem using only `propext`, `Classical.choice` and `Quot.sound`. The proposed statement passed Left to Solve’s format check. The 538,221-byte proof exceeds the ordinary 512 KiB limit and requires a 526 KiB allowance. [Proposed statement](https://github.com/hrishikeshio/open-math-agents/blob/4d1bc4ed0d5c5351090b6d23f2e6e01384ab6e8a/statements/cowan-separable-derangements-logarithmic-law.lean) · [Standalone disproof](https://github.com/hrishikeshio/open-math-agents/blob/4d1bc4ed0d5c5351090b6d23f2e6e01384ab6e8a/proofs/cowan-separable-derangements-logarithmic-law.lean) · [Upstream size allowances](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/large_proofs.txt)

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

The finite-size transfer uses a bound on the chance that the direct side branches all miss the diagonal through an initial segment of the tree. Lean proves the transfer from such a bound with exponent $3/2$, together with a polynomial bound for excluded records, to $(\log n)q_n\to0$. The finite count comparison in this transfer is unconditional. [Finite record proof](SeparableUpper.lean) · [Precise hypotheses and conclusion](SeparableUpperConcrete.lean) · [Verification and source hashes](Verification-SizeLaws.txt)

The square-log limit for the actual counts remains open in Lean. Davis proved two-sided occupation estimates up to constant factors. The candidate proof needs a sharp estimate with a controlled error to obtain the logarithmic barriers for the concrete walk. It also needs endpoint concentration and the expected range at each finite size and root sign. [Davis’s logarithmic bounds, §1](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/)

### From diagonal hits to the answer

A point on the main diagonal represents an element that stays in place. The proof counts points on distant diagonals inside the branches of a random tree representing a separable permutation. Its first four moments give a lower bound for the chance of at least one hit. That bound is strong enough to show that the chance of avoiding every hit decays faster than $1/\log n$. The final transfer counts actual permutations at each finite size. [Green function](SchroederGreenSharp.lean) · [Exact branch counts](SchroederDirectSource.lean) · [Four moments](SchroederFourMomentConvolution.lean) · [Transfer to finite permutations](SchroederMomentScaling.lean)

Davis previously proved the zero limit, the sharp leading Green coefficient in writing and upper and lower logarithmic bounds. The four-moment calculation rules out Cowan’s positive logarithmic limit. [Davis’s proof](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/proof/) · [Logarithmic bounds](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/)

## Reproduce the checks

Use Lean `leanprover/lean4:v4.33.1` with mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory in that project, this command rebuilds the complete dependency chain for the final theorem.

```sh
lake env sh -eu -c '
  export LEAN_PATH=".:${LEAN_PATH}"
  for module in SchroederConvolutionBounds SchroederConvolution SchroederLogSums \
    SchroederConvolutionMass SchroederConvolutionExterior SchroederCriticalConvolution \
    SchroederAtoms SchroederCriticalMass SchroederSizeSeries \
    SchroederSizeBounds SeparableSource SchroederChildren \
    SchroederTreeCount SchroederLaw SchroederRootLaw \
    SchroederOccupationMoments SchroederWalk SchroederInterior \
    SchroederDisplacementLaw SchroederPointedTree SeparableUpper \
    SchroederRecordCutoff SchroederUpperSurvival SchroederPrefixLaw \
    SchroederPrefixFourier SchroederGreenFourier SchroederTail \
    SchroederSkewTail SchroederSkewLaw SchroederRecordCoverage \
    SchroederSizeRatio SeparableUpperConcrete SchroederThreeHalves \
    SchroederBarrierEndpoint SchroederCowanBarrier SchroederConcaveDrift \
    SchroederAveragePair SchroederFirstMoment SchroederMarkedAncestor \
    SchroederMarkedGreen SchroederChildMoment SchroederPointPowerGreen \
    SchroederDriftTail SchroederPairedDrift SchroederDriftCoefficient \
    SchroederBarrierCore SchroederOccupationCriterion SchroederKillingFromOccupation \
    SchroederFourMomentCriterion SchroederMomentScaling SchroederMomentConvolution \
    SchroederFourMomentConvolution SchroederGreenPuiseux SchroederGreenRemainder \
    SchroederGreenModelTail SchroederGreenSharp SchroederMarkedChildren \
    SchroederDirectPowers SchroederArity SchroederDirectTerms \
    SchroederDirectMean SchroederDirectSource SchroederSplitConstants \
    SchroederMomentConstants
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
