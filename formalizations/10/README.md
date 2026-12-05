# Item 10 — enumerating permutations whose square avoids 132

**Hrishikesh Huilgolkar**

The Lean development counts actual permutations of `Fin n`. In the initial permutation, any three indices in increasing order are forbidden to have values in order 312. In the square, any three such indices are forbidden to have values in order 132. Size zero contributes one. Archer and Geary gave the component decomposition and initial counts. Archer and Bourne distinguished the unrestricted enumeration from their results with an additional bound on decreasing subsequences. [Archer and Geary, §4](https://arxiv.org/html/2312.14351v1#S4) · [Archer and Bourne, §5](https://arxiv.org/html/2505.05218v3#S5)

## Formal results

`SquareAvoids132.ShortMiddleDP.count_correct` proves that the integer recurrence `ShortMiddleDP.count n` equals the number of qualifying permutations for every size, including zero. The recurrence splits an interval at its least card, multiplies the counts on the two shorter intervals and adds the possible splits. Three Boolean flags track which marked intervals must decrease. No step enumerates permutations. At sizes 10 through 14 the counts are 849, 1704, 3420, 6863 and 13742. [Lean source](Enumeration.lean)

`SquareAvoids132.unrestricted_finite_pair_sum` gives an exact finite count at every positive size. Its summands involve two strictly shorter permutations and tests on a word formed from them. For an indecomposable component of size N, the contribution from first cards a with 2(N−a) ≤ a is 2 raised to ⌊N/3⌋. For every remaining component, the first card is 2b. Its other parameters satisfy 3b < N, 0 ≤ r < b, and u = N−3b−r ≥ 0. The two shorter permutations have sizes u and b. `LongCode.realize_injective` and `LongCode.realize_range` prove that every valid pair produces one such component and every component has exactly one representation. [Lean source](Enumeration.lean)

Further verified statements in the namespace `SquareAvoids132` include the following.

- `Ending.reconstruct` and `Insert.extend_good` prove the two directions of the terminal deletion and insertion rule on permutations.
- `Middle.short_order_exactly_once` and `Middle.short_middle_count` identify the admissible short middles and establish the marked-core count s(b,u,r).
- `Middle.periodic_middle_test` characterizes the long middles with a minimum in the initial block by two layered permutations whose overlapping subwords have the same relative order.
- `strict_high_generating_function` proves the first rational summand of the released formula. `unrestricted_generating_function_from_heads` proves (1−2x)C = (1−x)D for the nonempty counting series of all admissible permutations and their indecomposable members, respectively.

`SquareAvoids132.AllFamilies.unrestricted_count` gives the refined count for every positive size. For each possible length of the first block, it counts the short, periodic and long middle cases separately. Only the short case still sums over smaller permutations. It tests the relative order of two subwords of one permutation. The other cases contribute powers of two and counts of divisors satisfying explicit inequalities. The theorem `AllFamilies.coefficient_correct` proves the counts exhaust all possibilities without overlap. [Lean source](Enumeration.lean)

`SquareAvoids132.PowerAssembly.unrestricted_generating_function` proves the generating function for the actual nonempty permutations. It combines the four classified families, the Lambert series that counts the equal-block choices, and a separate series whose coefficients count shorter permutations satisfying explicit order tests. The manuscript gives a further rational expression for that last series. Checking that final simplification is still in progress. [Released counting formula](../../archer-bourne-chains/unrestricted-square-enumeration.md)

## Reproduce

Use Lean 4.33.1 with the [pinned mathlib revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). In that mathlib environment run `lake env lean /path/to/Enumeration.lean`. The final axiom reports list `propext`, `Classical.choice` and `Quot.sound`.
