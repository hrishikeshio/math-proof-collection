# Finite pattern chains in permutation powers

Hrishikesh Huilgolkar. Lean formalization with AI assistance. Archer and Bourne ask for counts of permutations avoiding 312 and 321 when specified higher powers must avoid specified classical patterns. The theorem gives a rational ordinary generating function for every finite family of tests. [Archer and Bourne, §5](https://arxiv.org/html/2505.05218v3#S5) · [Published paper](https://doi.org/10.46298/dmtcs.17199) · [Companion manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/main/archer-bourne-chains/finite-pattern-chains.md)

## The theorem

Each test consists of a natural exponent and a permutation of an arbitrary finite length. At size `n`, `PatternChains.permutations T n` is the finite set of actual permutations of `Fin n` that avoid 312 and 321 and whose indicated powers avoid each test pattern. The conditions can overlap, and the same power can occur in several tests.

`PatternChains.finite_pattern_chain_enumeration` proves that the series whose coefficients are these cardinalities satisfies `denominator * generatingSeries = numerator`, with polynomials over the rationals and denominator taking the value 1 at zero. Thus the two explicit polynomials determine every coefficient. `PatternChains.exact_count` and `PatternChains.machine_recurrence` also give a recurrence on a fixed finite state space. `PatternChains.scalar_recurrence` gives the eventual constant-coefficient relation on the permutation counts themselves. It applies for every size above the numerator degree and at least the denominator degree. The definitions allow an empty test family, exponent zero, length zero and permutations of size zero, using the ordinary empty-pattern convention.

## Construction

Archer and Bourne’s Lemma 3.1 identifies each 312/321-avoider with a unique composition. The entries in a powered block comprise a high increasing run followed by a low increasing run. For each test, the machine stores the subsets of its positions that can already be matched. When it prepends a block, two subsets can be joined if their positions and values satisfy the direct-sum inequalities. The same calculation with descending value order joins the two increasing runs inside a block. `composition_contains` proves that matching the full set of positions is exactly a classical occurrence in the actual powered permutation.

A finite counter caps a pending block size after all pattern transitions stabilize. There are two ways to allocate the next unit of size, by closing the pending block or extending it. The resulting two transition maps define a polynomial matrix with identity constant term. Applying its adjugate gives the numerator, and its determinant gives the denominator. This implementation uses subset profiles. The manuscript gives a smaller matrix using indecomposable-prefix states, a sparsity bound and worked examples. Those refinements remain in the manuscript.

## Reproduce

Install the toolchain specified by `lean-toolchain`. From this directory run:

```sh
lake exe cache get
lake --wfail build
```

The included `lake-manifest.json` pins Mathlib and its dependencies. This workspace uses its existing dependency cache and applies the processor limit before each build.

## Dependencies and credits

The two upstream modules retain the checked composition decomposition, the single-block power law and the definition of containment. trureturing also previously proved the single-pattern 2143 case for arbitrary powers. The finite-family encoding and the rational-series proof are in the other five modules. See [upstream source and license details](THIRD-PARTY.md).


[Complete single-file Lean proof, including the prior source licence](FinitePatternChainProof.lean)
