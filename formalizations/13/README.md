# An integer determinant for the number of admissible tableaux

Hrishikesh Huilgolkar. Lean formalization with AI assistance.

Problem 6.8 of Du Preez, Erickson, Feigert, Hunziker, Meddaugh, Minyard, Sepanski and Rosengartner asks for the number of admissible standard tableaux of each shape. Their Definition 3.1 requires the ordinary standard conditions and the row inequalities after the columns are slid down to a common bottom. The Lean theorem computes the number of bijective labelings satisfying exactly these comparisons. [Definition 3.1 and Problem 6.8](https://arxiv.org/html/2412.18058v1) · [Published paper](https://doi.org/10.1016/j.jcta.2026.106180)

## The formula

Read the labels from smallest to largest. A state is the set of unfilled cells. A valid state is closed upwards under all required comparisons. A move respecting only the bottom-aligned rows removes the leftmost remaining cell of one row. The boundary consists of all invalid states obtainable in a single such move from a valid state. Write $B$ for this finite set.

For unfilled sets $s$ and $t$, the entry $K(s,t)$ is zero unless $t$ is contained in $s$. Otherwise it is the multinomial coefficient of the numbers of cells of $s\setminus t$ in each bottom-aligned row. These coefficients count all possible interleavings of the rows. Form a square matrix indexed by $B$ and one additional index. Its boundary rows are $K(b,b')$ with last entry $K(b,\varnothing)$. The last row is $K(U,b')$, ending with $K(U,\varnothing)$, where $U$ is the entire diagram.

`AdmissibleTableaux.TableauFirstExit.admissible_tableau_determinant` proves that this determinant equals the number of admissible tableaux, including for the empty diagram. The theorem holds for all column-height vectors with the stated comparisons, and in particular for every ordinary Young shape. Its entries and index set depend only on the heights. For bottom-aligned rows of lengths 2 and 3, the first exits in occupied-row coordinates are (0,1) and (1,2). The three matrix rows are (1,2,6), (0,1,2), (1,3,10), giving determinant 2.

## Proof and scope

`AdmissibleTableaux.lean` gives the separate deletion recurrence. `FirstExitDeterminant.lean` proves that the boundary determinant vanishes on first exits, equals one at the terminal state and satisfies the unrestricted first-step recursion elsewhere. `AdmissibleDeterminant.lean` deduces the exact count of valid label orders. `ChainShuffle.lean` evaluates the entries by interleaving chains, and `TableauFirstExit.lean` gives the formula on actual tableau cells.

The construction formalizes the companion manuscript’s single first-exit determinant. The collection also gives a different sum of products of skew-tableau determinants. Each uses a different index set. Searles and Daugherty describe the equivalent extended-tableau and shin-tableau objects. [First-exit manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/main/archer-bourne-chains/admissible-tableaux-first-exit.md) · [Skew-tableau determinant sum](https://github.com/hrishikeshio/math-proof-collection/blob/main/archer-bourne-chains/admissible-tableaux.md) · [Daugherty](https://fpsac2024.rub.de/public/extended_abstracts/daugherty.pdf)

## Reproduce

Use the provided Lean 4.33.1 toolchain and Mathlib manifest. In this directory run:

```sh
lake exe cache get
lake --wfail build
```


[Single-file checked proof](AdmissibleTableauDeterminant.lean) · [Scope and prior work](SCOPE-AND-PRIOR-WORK.md)
