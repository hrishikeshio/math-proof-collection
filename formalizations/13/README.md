# Determinant formulas for admissible tableaux

Hrishikesh Huilgolkar. Lean formalization with AI assistance.

Problem 6.8 of Du Preez, Erickson, Feigert, Hunziker, Meddaugh, Minyard, Sepanski and Rosengartner asks for the number of admissible standard tableaux of each shape. Their Definition 3.1 requires the ordinary standard conditions and the row inequalities after the columns are slid down to a common bottom. The Lean theorem computes the number of bijective labelings satisfying exactly these comparisons. [Definition 3.1 and Problem 6.8](https://arxiv.org/html/2412.18058v1) · [Published paper](https://doi.org/10.1016/j.jcta.2026.106180)

## The staged sum of skew-tableau determinants

`AdmissibleTableaux.Residual.HeightGroups.admissible_tableau_staged_formula_of_antitone` proves the numbered manuscript's formula for every nonempty sequence of positive, nonincreasing column heights. The empty shape has count one by `AdmissibleTableaux.Residual.HeightGroups.empty_shape`.

For consecutive groups with heights \(h_1>\cdots>h_s>0\) and multiplicities \(m_j\), let \(\eta_1=(h_1^{m_1})\). Sum over residual partitions \(\nu_j\subseteq\eta_j\) with parts at most \(h_{j+1}-1\). The first placement in the next group gives \(\eta_{j+1}=(h_{j+1}^{m_{j+1}-1},h_{j+1}-1,\nu_j)\). With \(\nu_s=\varnothing\), each summand is the product of Aitken's skew-tableau weights \(F(\eta_j,\nu_j)\). The Lean recurrence sums backwards over the same intermediate partitions. Its vectors store parts from left to right, so its determinant reverses the indices. Padding with zero parts leaves the determinant unchanged, since the appended rows are zero below the diagonal and one on the diagonal. [Numbered manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/main/archer-bourne-chains/admissible-tableaux.md) · [Aitken](https://www.cambridge.org/core/journals/proceedings-of-the-royal-society-of-edinburgh-section-a-mathematics/article/abs/xxvithe-monomial-expansion-of-determinantal-symmetric-functions/1C0E3396C9D2AAE86312FFBD1E509263) · [Krattenthaler and Schlosser, slide 40](https://www.mat.univie.ac.at/~kratt/vortrag/skewsyt.pdf#page=40)

`AitkenChains.lean` proves the factorial determinant for strict-chamber walks. `TableauResidual.lean` connects available label placements to column residuals, and `TableauSkewStages.lean` connects the walks to legal label placements between two residual partitions. `MarkedStages.lean` splits orders at a designated mandatory cell. `TableauGroupGeometry.lean` and `TableauGroupSplit.lean` identify the first cell of each shorter group and reindex the split by the manuscript's residual partitions. `TableauStagedFormula.lean` assembles the sum. `TableauShapeCoverage.lean` proves that every nonempty Young shape admits the required grouping.

## The single first-exit determinant

Read the labels from smallest to largest. A state is the set of unfilled cells. A valid state is closed upwards under all required comparisons. A move respecting only the bottom-aligned rows removes the leftmost remaining cell of one row. The boundary consists of all invalid states obtainable in a single such move from a valid state. Write $B$ for this finite set.

For unfilled sets $s$ and $t$, the entry $K(s,t)$ is zero unless $t$ is contained in $s$. Otherwise it is the multinomial coefficient of the numbers of cells of $s\setminus t$ in each bottom-aligned row. These coefficients count all possible interleavings of the rows. Form a square matrix indexed by $B$ and one additional index. Its boundary rows are $K(b,b')$ with last entry $K(b,\varnothing)$. The last row is $K(U,b')$, ending with $K(U,\varnothing)$, where $U$ is the entire diagram.

`AdmissibleTableaux.TableauFirstExit.admissible_tableau_determinant` proves that this determinant equals the number of admissible tableaux, including for the empty diagram. The theorem holds for all column-height vectors with the stated comparisons, and in particular for every ordinary Young shape. Its entries and index set depend only on the heights. For bottom-aligned rows of lengths 2 and 3, the first exits in occupied-row coordinates are (0,1) and (1,2). The three matrix rows are (1,2,6), (0,1,2), (1,3,10), giving determinant 2.

`AdmissibleTableaux.lean` gives the separate deletion recurrence. `FirstExitDeterminant.lean` proves that the boundary determinant vanishes on first exits, equals one at the terminal state and satisfies the unrestricted first-step recursion elsewhere. `AdmissibleDeterminant.lean` deduces the exact count of valid label orders. `ChainShuffle.lean` evaluates the entries by interleaving chains, and `TableauFirstExit.lean` gives the formula on actual tableau cells.

The first-exit formula applies the classical lattice-path determinant method to gravity-row states. Searles and Daugherty describe the equivalent extended-tableau and shin-tableau objects. [First-exit manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/main/archer-bourne-chains/admissible-tableaux-first-exit.md) · [Daugherty](https://fpsac2024.rub.de/public/extended_abstracts/daugherty.pdf)

The [scope and prior-work assessment](SCOPE-AND-PRIOR-WORK.md) gives the precise connection with the classical Lindström–Gessel–Viennot lemma, the published coefficient description and the separate skew-tableau formula.

## Reproduce

Use the provided Lean 4.33.1 toolchain and Mathlib manifest. In the Left to Solve workspace, run `. .\Limit-ResearchCpu.ps1` from the workspace root before changing into the package directory. From the directory containing `lakefile.toml`, run the following commands.

```powershell
lake exe cache get
lake --wfail build
```

The 5 December 2026 build completed with warnings treated as errors, using Lean 4.33.1 and the Mathlib manifest revision `0df444a360eaa60ab8c11dca51a86af692955474`. The all-shapes staged theorem, empty-shape result, and single first-exit determinant report only `propext`, `Classical.choice`, and `Quot.sound` in their axiom checks.
