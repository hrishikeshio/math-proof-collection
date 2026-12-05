# Which permutation classes keep their cyclic descent sets under rotation?

**Hrishikesh Huilgolkar** · Lean formalization with AI assistance

Write a permutation in a circle, and mark each position whose value exceeds the next value. Adin, Hegedüs and Roichman asked which cycle types let every such pattern of marks move one place clockwise and still occur in the same class. Their Propositions 7.10 and 7.11 deal with equal cycle lengths and with a single moving cycle. The full prediction appears in Conjecture 7.12. [Original paper, pp. 1586–1587](https://www.numdam.org/item/10.5802/alco.323.pdf#page=31)

Lean proves that **every class with at least two moving cycles fails the rotation condition**, including all the mixed cycle types left open by those propositions. It also proves failure for every fixed-point-free class, the identity when there is more than one position, and a single moving cycle with at least two fixed points. The formal statement compares the actual sets of cyclic descents for permutations in the same conjugacy class. [Theorems and definitions](CyclicClassification.lean)

An increasing subsequence must miss a position in each moving cycle. When it misses exactly one position per cycle and contains a fixed point, every image stays on the same side of that fixed point. Relabeling an arbitrary permutation by the distance to a selected point of each orbit gives a representative with a long increasing prefix. Rotating its pattern creates either an impermissibly long rise or a crossing of a separating fixed point. [Increasing subsequences and fixed points](CyclicDescents.lean) · [Relabeling the cycles](CycleCoordinates.lean)

The earlier single-cycle proposition supplies the remaining exclusions in the written classification. The written proof gives explicit witnesses for the two exceptions, the transpositions on three letters and the three-cycles on four. The Lean theorem `not_closed_two_cycles` states the general obstruction. It can be checked without assuming the earlier propositions. [Written proof and witnesses](../../archer-bourne-chains/cellini-cyclic-descent-classification.md)

The project pins Lean 4.33.1 and [mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). Run `lake exe cache get` and `lake --wfail build` in this directory. The printed axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

[Complete single-file Lean source](CyclicDescentProof.lean)
