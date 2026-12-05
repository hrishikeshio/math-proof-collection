# Counting α-colorings of a specified admissible tableau

**Hrishikesh Huilgolkar.** Lean 4 formalization with AI assistance.

Problem 6.9 asks for the number of α-colorings of the canonical tableau of a given shape and, more generally, of an arbitrary admissible recording tableau. The theorem `TableauColoring.problem_6_9` gives a column recurrence for both. The input is the list of physical columns of the ordinary recording tableau, read top to bottom, and an indexed list of cycle lengths. Lean reverses the columns to form the paper’s reflected tableau. Its only input hypothesis is that labels across the columns are distinct, which holds for every standard Young tableau. [Original problem](https://arxiv.org/html/2412.18058v1#S6) · [Source manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/main/archer-bourne-chains/admissible-tableau-coloring-transfer.md)

The first half of the problem also has a shape-only entry point. `problem_6_9_canonical` constructs the canonical recording tableau directly from its column heights. `problem_6_9_for_cells` accepts a bijection on column/row cell coordinates, the same indexing convention as in the separate formalization of Problem 6.8. [TableauInput.lean](TableauInput.lean)

## What is counted

A coloring assigns a named part to each box and uses that name the specified number of times. In each color, the arrow list reads top and bottom alternately among the remaining sites of each occupied column. It reserves the bottom site in any nonfinal occupied column with at least two sites, and visits the reserved sites from right to left. An arrow from a site with input $u$ to a site with input $v$ puts $u$ in the output box of $v$. A coloring is valid precisely when these moves give a tableau that increases across rows and down columns. [Construction 3.4](https://arxiv.org/html/2412.18058v1#S3) · [Definition 4.1](https://arxiv.org/html/2412.18058v1#S4)

`colorings` is a finite set of box assignments. The proof of `unique_output` shows that each valid assignment has exactly one output witness. A singleton color fixes its own entry. The proof of `output_permutation` shows that the output preserves all input labels with their multiplicities. [ColoringSemantics.lean](ColoringSemantics.lean) · [OutputPermutation.lean](OutputPermutation.lean)

## Column recurrence

Start at the empty right suffix with multiplicity one. For each color keep the number of its processed sites. If it is active, keep the label required by the first arrow, the label supplied by the last arrow, and whether the internal arrow equations hold. The table also keeps the nearest output column for row comparisons and whether the processed tableau increases.

For each possible coloring and output of the next column, adjoin its forward list on the left of that color’s suffix and its possible reserved site on the right. Each join compares the two labels at the join. Aggregate all equal resulting states by addition. At the last step accept exactly the states with the prescribed sizes, increasing rows and columns, and equal closing labels on all valid strands. `count_from_histogram` proves that the accepted entry of this sparse table is the cardinality of `colorings`. [TableauColoring.lean](TableauColoring.lean) · [SparseTransfer.lean](SparseTransfer.lean)

The construction applies to repeated part sizes and any number of fixed points. With unnamed equal parts, divide the named count by $\prod_s m_s!$, where $m_s$ is the number of parts of size $s$. If only the $f$ singleton names are forgotten, the factor is $f!$. These factors follow from a free relabeling action. The paper’s Definition 4.1 indexes the colors, while permuting names of equal-length parts preserves the associated permutation. [ColorNames.lean](ColorNames.lean)

The Lean transition ranges over all local color and output choices in one column. The manuscript also compresses those choices by recovering them from guessed local endpoints, giving a polynomial bound for fixed numbers of moving colors. The verified result here is exact enumeration. The running-time bound belongs to the manuscript.

## Reproduce

With the pinned Lean toolchain and Mathlib cache, run the following in this directory.

```text
lake exe cache get
lake --wfail build
```

The checked-in Lake manifest pins Mathlib and its dependencies. The main theorem and the companion count theorems print their axiom lists when built. [Lean toolchain](lean-toolchain) · [Lake manifest](lake-manifest.json)

The regression in [SourceExample.lean](SourceExample.lean) checks the two specific inverse-arrow cycles and the resulting coloring printed in the authors’ 13-site Figure 4.1. The source definitions, problem and example are due to Martha Du Preez, William Q. Erickson, Jonathan Feigert, Markus Hunziker, Jonathan Meddaugh, Mitchell Minyard, Mark R. Sepanski and Kyle Rosengartner. [Paper](https://arxiv.org/abs/2412.18058) · [Journal article](https://doi.org/10.1016/j.jcta.2026.106180)

[Complete single-file Lean source](TableauColoringProof.lean)
