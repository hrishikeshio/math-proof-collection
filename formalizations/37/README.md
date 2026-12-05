# Item 37. Every limiting derangement proportion is attainable

**Hrishikesh Huilgolkar** · AI-assisted mathematics and Lean formalization

Every real number in `[0,1]` is the limiting proportion of fixed-point-free permutations in some infinite permutation class. The theorem `VatterRange.attainable_iff` in [AttainableRange.lean](AttainableRange.lean) quantifies over actual permutations, defines classical pattern containment by an increasing selection of positions, and requires the class to have a member at every length.

Vincent Vatter asks which probabilities are attainable in the unnumbered follow-up immediately after Question 4.3. The numbered question asks which classes have a limit. Vatter gives the limits 1/e for all permutations and 9/16 for permutations avoiding 123. His update credits Wenlin Zhang and Haobo Ma with the values k/(k+1). A separate TrureTuring note proves that there is no largest attainable value below one. [Vatter, printed p. 18](https://dmtcs.episciences.org/en/articles/17543/download#page=18) · [Published update, p. 32](https://dmtcs.episciences.org/en/articles/17543/download#page=32) · [TrureTuring](https://www.trureturing.org/research/vatter-largest-derangement-limit-below-one/)

## How the proof works

1. Fix a block-length bound L. Every permutation assembled by direct sums of indecomposable blocks of length at most L has a unique first block. The resulting finite recurrence gives a number z for which the counts multiplied by zⁿ converge to a positive constant. Forbidding displacement k, for any k < L, removes a positive-weight block and makes the normalized count converge to zero. [BoundedBlocks.lean](BoundedBlocks.lean) · [BlockWeights.lean](BlockWeights.lean) · [PositiveRenewal.lean](PositiveRenewal.lean) · [BlockCritical.lean](BlockCritical.lean) · [RootChoice.lean](RootChoice.lean)
2. Take the skew sum of a permutation from a hereditary class A and a bounded-block permutation. A fixed point in a long right factor corresponds to displacement equal to the length of the left factor. Choosing the least valid cut counts each permutation exactly once, including those with several short representations. Dominated convergence then gives the limiting probability as the fraction of the weight of A carried by lengths at least L. [SkewBlocks.lean](SkewBlocks.lean) · [SkewLayers.lean](SkewLayers.lean) · [SkewLimit.lean](SkewLimit.lean)
3. To prescribe that fraction, the construction uses a double-ended-fork antichain, based on Albert, Brignall and Vatter. Padding its two ends gives independent integer choices at each sufficiently large length. A second hereditary class supplies the weight needed between successive cutoffs. The proof tunes the resulting convergent series to the desired real number. [Original antichain, §2](https://arxiv.org/abs/1212.3346) · [ForkAntichain.lean](ForkAntichain.lean) · [SelectablePatterns.lean](SelectablePatterns.lean) · [Reservoir.lean](Reservoir.lean) · [CriticalSupply.lean](CriticalSupply.lean)
4. Identity permutations give the endpoint zero and cyclic rotations give one. For a rational p/q strictly between them, a separate construction gives exactly p derangements and q total permutations at every sufficiently large length. [RationalDerangements.lean](RationalDerangements.lean)

The Lean construction uses bounded direct-sum blocks for the right factors. The paper and companion note give the underlying constructions. [All-real manuscript](../../derangement-proportions/all-real-limits.md) · [Skew-sum variant](../../derangement-proportions/single-skew-limits.md) · [Rational construction](../../derangement-proportions/rational-limits.md)

## Reproduction

The package pins Lean and Mathlib to v4.33.1. Run inside this directory.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) prints the axioms of the all-real theorem and the supporting results. The only expected axioms are `propext`, `Classical.choice`, and `Quot.sound`. [SHA256SUMS](SHA256SUMS) records hashes for all the package sources and metadata.
