# Singleton endpoints in one-cycle 132/213-avoiding permutations

Hrishikesh Huilgolkar. Lean formalization with AI assistance.

**Lean verifies both parts of Robert Laudone’s Question 4.13.** Among one-cycle permutations avoiding 132 and 213, those with a final singleton block have the same exponential growth rate as the whole class. Their proportion has a positive lower limit. The proof gives a uniform positive lower bound at every positive size. [Laudone, §4, Question 4.13](https://arxiv.org/html/2607.21466v1#S4.SS1) · [Collection manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/main/cyclic-composition-growth/laudone-question-4-13.md).

## Statement and conventions

Write $C_n$ for the whole class and $E_n$ for the final-singleton subclass, using counts in both formulas. The public declarations in [LaudoneQuestion.lean](LaudoneQuestion.lean) are

- `CyclicEndpoints.Fold.question_4_13` proves that $E_n^{1/n}$ and $C_n^{1/n}$ converge to the same positive real number and that $E_n/C_n$ is bounded below by a positive constant for all $n\ge1$.
- `CyclicEndpoints.Fold.final_proportion_liminf` proves $\liminf_{n\to\infty}E_n/C_n>0$ directly.

[CyclicEndpoints.lean](CyclicEndpoints.lean) defines the counts on actual permutations of `Fin (m+1)`, with $n=m+1$. Eligibility requires a single orbit containing every site, and the two forbidden patterns are expressed by inequalities at three increasing positions. The avoiding permutations split into increasing blocks, each above all subsequent blocks. A final singleton means that the last site maps to zero. Inversion gives equality with the initial-singleton count. For $n\ge3$ each of these counts is at most half the total. The rise encoding and the criterion involving the number of odd blocks use Huang’s description. The stronger residue-class limits discussed in the collection manuscript are outside this formalization. [Huang, §§2 and 4](https://doi.org/10.1016/j.disc.2019.02.011).

## The lower bound

In [CollarLanguage.lean](CollarLanguage.lean), an insertion of weight $k$ adds $4k$ sites to an initial-singleton permutation while preserving its single orbit. The first simultaneous cut recovers the two inserted permutations and the original smaller permutation. This gives an injection from words of insertions into genuine endpoint permutations.

[FiniteMaskBridge.lean](FiniteMaskBridge.lean) injects disjoint pairs of cut masks into the insertion alphabet. With $K_U,K_V$ the block reversals of a pair and $S$ a cyclic shift, the certificate checks that $SK_UK_V$ has one orbit. The four modules whose names start with `MaskEntr` give positive witnesses for the first twelve alphabet sizes, in increasing weight order.

```text
1, 1, 4, 7, 22, 41, 113, 261, 608, 1525, 3601, 8975
```

Each packed integer encodes a strictly increasing list of distinct pairs. The Lean kernel verifies disjointness and checks that the shifted orbit visits every site. These numbers are certified lower bounds. With $B=3001/1000$, `CyclicEndpoints.Fold.final_supercritical_lower` gives $B^j\le B^{12} E_{s+4j+1}$ for every $s,j\ge0$. [CertifiedPrefix.lean](CertifiedPrefix.lean).

## The upper bound

Let $F_j$ count insertion words of total weight $j$ and $q=\lfloor m/4\rfloor$. The theorem `CyclicEndpoints.Fold.global_fold` proves the following inequality for every $m\ge0$,

$$C_{m+1}\ \le\ (32\cdot1081600)\sum_{k=0}^q(1+k^5)3^k F_{q-k}.$$

The block reversal has at most two marked sites. Fold the boundary positions into two rows and group consecutive positions into pairs. After reflection if necessary, a single word of insertions determines every boundary between the first and last unmarked pairs carrying cuts on both rows. Away from these pairs, the marked sites determine which parity permits a boundary on each row. One ternary digit records whether an unmarked pair has a left cut, a right cut, or neither. Two compressed records give the actual marked sites and their adjacent boundary choices. A bounded number of bits handles the middle and the ends. [CorridorWord.lean](CorridorWord.lean) · [FringeCells.lean](FringeCells.lean) · [MarkerRecords.lean](MarkerRecords.lean).

`CyclicEndpoints.Fold.toDescription` proves injectivity by recovering every adjacent descent of the permutation. The polynomial factor counts the marked positions and the interval boundary. The insertion alphabet grows quickly enough to absorb the exterior factor $3^k$. Combining these estimates gives both requested conclusions. [GlobalEncoding.lean](GlobalEncoding.lean) · [EndpointGrowth.lean](EndpointGrowth.lean) · [Collection’s folded-path argument, §§1–4](https://github.com/hrishikeshio/math-proof-collection/blob/main/cyclic-composition-growth/balanced.md).

## Reproduce

From this directory with Elan installed, run `lake exe cache get` and then `lake --wfail build`. The toolchain pins Lean v4.33.1 and the manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The research workspace also uses its root `Limit-ResearchCpu.ps1` before building. The final declarations print only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.
