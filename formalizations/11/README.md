# Counting 312-avoiding permutations whose squares avoid 231

This file formalizes the unrestricted enumeration in collection manuscript 11. Archer and Geary’s Table 2 gives values through size 12 and their Theorem 4.5 gives a lower bound. Archer and Bourne list the unrestricted enumeration as an open direction in §5. Their Theorem 4.4 counts the class with the additional 4321 avoidance condition. [Archer and Geary, §4](https://arxiv.org/html/2312.14351v1#S4) · [Archer and Bourne, §§4–5](https://arxiv.org/html/2505.05218v3#S5) · [Public manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/af3cc586a35b40b81eae784be554934db08aaa43/archer-bourne-chains/square-avoids-231.md)

The Lean type is `Equiv.Perm (Fin n)`. The zero-based indices `i < j < k` are arbitrary. A 312 occurrence in the permutation has `p j < p k < p i`. A 231 occurrence in its square has `p (p k) < p (p i) < p (p j)`. The empty permutation contributes one. [Lean definitions and proofs](Enumeration.lean)

* `SquareAvoids231.component_count_correct` counts every nonempty component. Components split according to whether the first entry equals the position of the maximum. The unequal case contributes `n / 2` at size `n`. Removing an invariant three-cycle and recording its insertion cut gives the equal case.
* `SquareAvoids231.unrestricted_enumeration` identifies the cardinality of the permutation subtype with an explicit natural-number recurrence for every size.
* `SquareAvoids231.unrestricted_rational_generating_function` proves the manuscript’s rational generating function over the integer formal power series. Its denominator has constant coefficient one. The polynomial identity uniquely determines all coefficients.

## Reproduce the check

Use Lean 4.33.1 with [this mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From the pinned mathlib environment, run the command below with the path to your downloaded file. The output includes the axiom reports.

```sh
lake env lean -DwarningAsError=true /path/to/Enumeration.lean
```
