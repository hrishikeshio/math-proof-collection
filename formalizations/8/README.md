# A bounded area ratio for Ismailescu’s crossing curves

**Hrishikesh Huilgolkar.** AI assistance was used to develop and check this formal proof.

Dan Ismailescu’s Conjecture 3 predicts that the largest-to-smallest cell area ratio must tend to infinity for a particular arrangement of curves in a rectangle. For every even number of curves from four onward, this Lean development constructs an arrangement in the specified rectangle for which the ratio is at most **2048**. [*Slicing the Pie*, Conjecture 3, pp. 271–272](https://link.springer.com/content/pdf/10.1007/s00454-003-0008-5.pdf#page=9)

## What is proved

The functions have domain $[0,\pi]$ and values in $(-1,1)$. Each extends to a differentiable function on the real line and has at most one interior local extremum. Every pair meets exactly once. Their strict orders are opposite on the two sides of the meeting, and no three graphs meet.

For some $A>0$ depending on the arrangement, the Lebesgue area of every connected component of the rectangle’s open interior after removing the graphs is between $A$ and $2048A$. For $m=2N$ graphs there are exactly $1+m(m+1)/2$ components, matching the source’s notation $n=m+1$. Thus the bound applies to every cell, including the two outer cells and the cells clipped by the vertical sides. Lean also checks that closing any cell preserves its area. The theorem `Slicing.bounded_closed_piece_ratios` bounds the ordinary real-valued area ratio for every pair of closed pieces of the same arrangement. [Main Lean declarations](SlicingTheRectangle.lean) · [Closed-piece area ratio](BoundaryArea.lean)

## The construction

For $m=2N$ curves, start with time $1/2\le t\le m+1/2$. At centers $2,4,\ldots,m$ take the functions $|t-2i|$ and $m-|t-2i|$. Their graphs inside the central strip are exactly the diagonals $t+y\in2\mathbb Z$ or $t-y\in2\mathbb Z$. A pair has opposite orders at the vertical sides and a unique intersection between them. At a given point at most one increasing branch and one decreasing branch can occur. [Grid identity](BounceGrid.lean) · [Crossings and differentiability](BouncingCurves.lean)

Use an increasing height coordinate whose derivative vanishes at the two turning levels, compresses each strip adjoining a horizontal wall, and stays bounded below on the central part of every diamond. This makes the folds differentiable. An affine rescaling then places the functions in the source rectangle. [Height coordinate](FlattenHeight.lean) · [Normalized graphs](Coordinates.lean)

Successive parallel diagonals cut out diamonds. Every interior cell is one such diamond clipped to the time interval. Each contains a rectangle of horizontal width $1/8$ and transformed vertical width at least $1/64$. Its transformed area before affine rescaling is at most four. The wall cells each have area between $1/4$ and two. Thus one common comparison covers all cells. [Connected components](CellTopology.lean) · [Exact cell count](ComponentCount.lean) · [Area of the closed cells](BoundaryArea.lean) · [Rectangular inclusions](DiamondBounds.lean) · [Lebesgue area estimates](CellAreas.lean)

The equal-area manuscript obtains polynomials for every curve count by allowing further changes to the functions. This Lean package proves the bounded-ratio counterexample. Conjectures 1 and 2 in the source concern other arrangements. [Equal-area construction](https://github.com/hrishikeshio/math-proof-collection/blob/main/ismailescu-rectangle/equal-areas.md)

## Reproduction

The package pins Lean v4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the package directory run

```powershell
lake exe cache get
lake --wfail build
```

In the shared research workspace, apply the repository CPU-affinity script before launching Lake. The final module prints axiom reports for `Slicing.even_counterexamples` and `Slicing.arbitrarily_many_counterexamples`.


The [standalone Lean proof](RectangleAreaProof.lean) combines all modules for a one-file checker.
