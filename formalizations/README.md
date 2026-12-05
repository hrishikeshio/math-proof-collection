# Lean formalizations

Hrishikesh Huilgolkar prepared these formalizations with AI assistance. The original questions and the earlier mathematics they use are credited below. An individual file can verify one theorem from a manuscript while other claims in the same manuscript remain open for review.

| Manuscript | Theorem checked | Scope |
|---|---|---|
| [13 · Admissible tableaux](13/AdmissibleTableaux.lean) | A recurrence counts all admissible tableaux of every shape by deleting an available cell. | This formalizes the subset recurrence. The manuscript's sum of skew-tableau determinants still needs a Lean proof. The cell deletion method is a standard finite-poset construction. [Original problem 6.8](https://arxiv.org/html/2412.18058v1#S6) |
| [20 · Dyadic sums](20/PoweredCatalanDyadic.lean) | For every nonnegative index, the sum of the specified binary sequence equals the row sum of Callan's independently defined array. | The binary and array recurrences and their equality are proved. The further corollary counting pattern-avoiding permutations takes Callan's published enumeration as an explicit hypothesis. [Original question](https://mathoverflow.net/q/445425) · [Callan](https://arxiv.org/abs/1008.2375) |

The checks used Lean 4.33.1 and [mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From a mathlib environment at that revision, run `lake env lean PATH_TO_FILE` for either file. The axiom reports list the Lean kernel's dependencies. Left to Solve decides catalogue eligibility, official statement matching and proof credit separately.
