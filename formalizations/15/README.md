# Which permutation classes keep their cyclic descent sets under rotation?

**Hrishikesh Huilgolkar** · Lean formalization with AI assistance

Write a permutation in a circle, and mark each position whose value exceeds the next value. Adin, Hegedüs and Roichman asked which cycle types let every such pattern of marks move one place clockwise and still occur in the same class. Their Propositions 7.10 and 7.11 deal with equal cycle lengths and with a single moving cycle. The full prediction appears in Conjecture 7.12. [Original paper, pp. 1586–1587](https://www.numdam.org/item/10.5802/alco.323.pdf#page=31)

For every size from two onward, the only classes closed under rotating the marks are **the transpositions on three letters and the three-cycles on four letters**. The Lean theorem `rotation_classification` proves both directions for every permutation, using its actual conjugacy class and cyclic descent sets. [Full classification](Classification.lean)

An increasing subsequence must miss a position in each moving cycle. When it misses exactly one position per cycle and contains a fixed point, every image stays on the same side of that fixed point. Relabeling an arbitrary permutation by the distance to a selected point of each orbit gives a representative with a long increasing prefix. Rotating its pattern creates either an impermissibly long rise or a crossing of a separating fixed point. [Increasing subsequences and fixed points](CyclicDescents.lean) · [Relabeling the cycles](CycleCoordinates.lean)

The proof of the single moving cycle case follows the published argument of Adin, Hegedüs and Roichman. The two positive cases use finite sets of three and four letters, verified by the Lean kernel. The multiple-cycle obstruction covers the cases left open by the authors. [Single-cycle obstruction](LastCycle.lean) · [Multiple-cycle obstruction](CyclicClassification.lean) · [Written proof and examples](../../archer-bourne-chains/cellini-cyclic-descent-classification.md)

The project pins Lean 4.33.1 and [mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). Run `lake exe cache get` and `lake --wfail build` in this directory. The printed axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

[Complete single-file Lean source](CyclicDescentProof.lean)
