# How much area can a chain of straight edges enclose?

**Hrishikesh Huilgolkar**

Dan asked how much area a simple polygon can enclose when its free edges have the same endpoints and the same total length as a circular arc. Dan supplied the candidate constant, a family approaching it, and the two-edge case. [Original question](https://math.stackexchange.com/q/4453332) · [Dan's partial answer](https://math.stackexchange.com/a/4453937)

With $n$ straight edges, the supremum of polygon area divided by circular-segment area is $\sqrt{1-1/n^2}$. Every positive-angle polygon falls strictly below the supremum. For example, with two edges the best possible ratio approaches 86.60%. With three it approaches 94.28%. [Lean theorem and definitions](PolygonalArc.lean)

The Lean proof works with arbitrary ordered planar edge vectors. It proves the shoelace formula in vertices and bounds the absolute area. A two-edge trigonometric inequality combines adjacent displacements, and concavity bounds their total contribution in terms of the number of edges and the common chord. Cyclic polygons supply the matching lower bound. Lean checks their edge lengths, their area, and that their edges meet only at the appropriate vertices. Scaling both figures to make their free length one preserves the area ratio. [Written manuscript and its earlier geometric proof](../../polygonal-arc-area/proof.md)

The final theorem is `PolygonalArc.sharp_area_ratio`. It states a least upper bound for the set of actual attainable ratios. The separate theorem `ratio_strict` excludes equality for every admissible polygon. The source question concerns this supremum. The additional monotonicity comparisons in the manuscript are outside these statements.

Use Lean 4.33.1 with the [pinned mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and run `lake env lean -DwarningAsError=true /path/to/PolygonalArc.lean`.
