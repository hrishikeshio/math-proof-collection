# When does an extra toss stop helping the weaker coin?

**Hrishikesh Huilgolkar** · Lean formalization with AI assistance

Addona, Wagon and Wilf asked when an extra toss permanently reduces the chance that the weaker of two independent coins wins their contest. They proved that a cutoff exists for each index and asked for estimates and the value at index one. [Original question, p. 38](https://arxiv.org/pdf/1002.1763#page=38)

For every integer $j\ge12$, the exact cutoff is

$$
N(j)=2j^2+\left\lfloor\frac{5j}{2}\right\rfloor+5 .
$$

For indices 1 through 11, the cutoffs in order are **1, 16, 31, 48, 69, 93, 121, 153, 190, 230, 275**. For example, the cutoff at index two is 16, exceeding the authors’ suggested bound of 12. The cutoff is the first index from which the stated inequality continues to hold at every later comparison. [Full Lean proof](BinomialComparisonCutoffExact.lean) · [Written argument](../../binomial-comparison/eventual-cutoff.md)

The theorem `BinomialComparisonCutoff.all_cutoffs` quantifies over every positive index and uses the independently defined binomial win probabilities. The theorem `exact_from_twelve` gives the displayed formula. The proof uses rational enclosures and verifies the finite polynomial sign certificates with the Lean kernel. The [earlier first-cutoff proof](BinomialComparisonCutoff.lean) remains available at its original path.

Use Lean 4.33.1 with the [pinned mathlib revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). Run `lake env lean /path/to/BinomialComparisonCutoffExact.lean`. The final reports list only `propext`, `Classical.choice` and `Quot.sound`.
