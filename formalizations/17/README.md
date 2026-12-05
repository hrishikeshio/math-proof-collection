# The full range and unique minimizer of the triangle probability

**Hrishikesh Huilgolkar** · December 5, 2026 · Prepared with AI assistance

For a triangle with positive side lengths, the limiting containment probability takes exactly the values in **[13/48, 25/72)**. The equilateral triangle is the only shape attaining the minimum. The upper endpoint can be approached arbitrarily closely. [Jandhyala's Conjecture 4](https://doi.org/10.5281/zenodo.24406642) · [Written argument](../../enclosing-polygons/triangle-range.md)

The [final Lean theorems](ContainmentResult.lean) use Vamshi Jandhyala's own integral definition `Enclosing.ptri` and the actual positive side lengths in increasing order. Jandhyala proved the formula for the sampling limit in his paper. The [adapter](SortedTriangleAdapter.lean) derives two rational expressions from his formal integral evaluation. The [range proof](TriangleRange.lean) bounds both expressions and proves every intermediate value is realized by an isosceles triangle. The unique-minimum proof shows equality forces all three side lengths to coincide.

Both final theorems pass the Lean 4.33.1 kernel with axioms `propext`, `Classical.choice` and `Quot.sound`. This check starts from Jandhyala's formula. The underlying probabilistic convergence argument is cited from his paper. Independent project review is pending.

## Reproduce

The [single-file proof](TriangleContainment.lean) includes the necessary MIT-licensed definitions and integral lemmas from Jandhyala, with his copyright notice. In the pinned mathlib environment it can be checked directly with `lake env lean /path/to/TriangleContainment.lean`.

Use a mathlib checkout at [commit 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its cache installed and Python 3. Supply Jandhyala's [original Triangle.lean at the pinned revision](https://github.com/jvvk/mathematics/blob/f52fbecf065ff886db58cd2d6d1a3c9e25c2e336/smallest-enclosing-copy/lean/EnclosingCopy/Enclosing/Triangle.lean). Run the command from the mathlib checkout.

```text
lake env python /path/to/formalizations/17/check.py /path/to/upstream/Triangle.lean
```

The script verifies the source hash and compiles a temporary copy. A one-line compatibility change in an unrelated limit proof adapts its closing arithmetic tactic from Lean 4.34.0 to 4.33.1. The original definitions and the integral lemmas used for the range proof are unchanged.
