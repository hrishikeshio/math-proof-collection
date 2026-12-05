# Singleton endpoints in one-cycle 132/213-avoiding permutations

Hrishikesh Huilgolkar. Lean formalization with AI assistance.

Robert Laudone's Question 4.13 asks whether requiring a final singleton block preserves the exponential growth rate and leaves a positive lower limiting proportion among single-cycle permutations avoiding 132 and 213. **Lean proves an unconditional exponential lower bound for final-singleton permutations. Both conclusions of the question follow from one remaining upper bound on the total count.** The collection manuscript supplies a handwritten argument for that bound. [Laudone, §4, Question 4.13](https://arxiv.org/html/2607.21466v1#S4.SS1) · [Collection manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/main/cyclic-composition-growth/laudone-question-4-13.md) · [Folded path argument, §§1–4](https://github.com/hrishikeshio/math-proof-collection/blob/main/cyclic-composition-growth/balanced.md).

## The counted permutations

In size $m+1$, `total` counts actual permutations of the finite ordered set with one orbit containing every site. The forbidden triples are expressed by their defining inequalities. An avoiding permutation splits into increasing blocks, each above all later blocks. A final singleton is equivalent to the last site mapping to zero, and an initial singleton is equivalent to the first site mapping to the maximum. `first_last_equal` identifies the two endpoint counts by inversion, and `twice_final_le` bounds the final-singleton proportion by one half for sizes at least three. The rise encoding and the criterion for the number of odd blocks are due to Brice Huang. [Huang, §§2 and 4](https://doi.org/10.1016/j.disc.2019.02.011).

## Unconditional lower bound and finite certificate

Write $E_n$ for the count with a final singleton and $B=3001/1000$. For all nonnegative $s,j$, the checked theorem `CyclicEndpoints.Fold.final_supercritical_lower` gives

$$B^j\le B^{12} E_{s+4j+1}.$$

The proof inserts a pair of avoiding permutations on the sides of a smaller permutation. For a letter of weight $k$ the insertion adds $4k$ sites. The first simultaneous cut read from the two ends recovers the weight, both side permutations and the smaller permutation. The theorem `CyclicEndpoints.Collar.all_sizes_splice` transfers the weighted word count to the endpoint count at every positive size.

`CyclicEndpoints.Fold.mask_card_le` injects the manuscript's disjoint binary-cut pairs into this alphabet. If $U,V$ are the cuts, $K_U,K_V$ their block reversals and $S$ the cyclic shift, the test requires $S K_U K_V$ to have one orbit. The proof doubles the sites and identifies the resulting left and right return maps. `CyclicEndpoints.Fold.certified_prefix` proves that the first twelve alphabet sizes are at least

```text
1, 1, 4, 7, 22, 41, 113, 261, 608, 1525, 3601, 8975.
```

The four `MaskEntr*.lean` modules contain positive witnesses for these bounds. Each integer packs an increasing list of cut-pair identifiers. The checker verifies disjointness, traces each shifted orbit, and proves that every site was visited. Strictly increasing identifiers prevent duplicates. The Lean kernel checks the data by reduction. These lower bounds suffice for the weighted estimate. The formalization makes no claim that its lists exhaust the finite classes.

## The remaining upper bound

`CyclicEndpoints.Fold.question_of_global_fold` has one mathematical hypothesis. Write $C_n$ for the unrestricted count and $F_j$ for the count of words of total weight $j$ over the genuine collar alphabet. The hypothesis asks for a constant $A>0$ such that, for every $m\ge0$ and $q=\lfloor m/4\rfloor$,

$$C_{m+1}\le A\sum_{k=0}^{q}(1+k^5)3^k F_{q-k}.$$

Given this bound, Lean proves both the existence of the same positive limiting nth root for $E_n,C_n$ and the existence of a positive lower bound on $E_n/C_n$ for all $n\ge1$. Constructing and counting a complete encoding of the full folded diagram remains open in Lean.

Several geometric steps toward this upper bound are checked. A transitive product of two involutions has two fixed sites between them, counted with multiplicity. Cut parity follows from the number of fixed sites on one side. Opposite cuts cannot coincide before the midpoint, and the coordinates where their allowed parities differ form an interval. The theorem `CyclicEndpoints.Fold.segment_letter` extracts a genuine collar letter between two consecutive paired cuts, given the boundary positions and absence of internal fixed sites. Theorems `Window.prefix_iff` and `Window.suffix_iff` recover its original boundary bits. The alphabet of weight $k+1$ has at most $3^k$ elements. [Huang, §4](https://doi.org/10.1016/j.disc.2019.02.011) · [Collection proof of the global encoding, §4](https://github.com/hrishikeshio/math-proof-collection/blob/main/cyclic-composition-growth/balanced.md).

## Reproduce

From this directory with `elan` installed, run `lake exe cache get` and then `lake --wfail build`. The toolchain pins Lean v4.33.1 and the manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. In the research workspace the build process inherits the affinity set by the root `Limit-ResearchCpu.ps1` script. The printed theorems depend only on the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.
