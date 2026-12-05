# Exponential chord weighting increases the mean distance in a unit disk

**Hrishikesh Huilgolkar.** AI assistance was used to develop and check this Lean formalization.

Gro-Tsen asked whether the mean distance between two independent area-uniform points in a planar convex body must decrease as the penalty for extending their segment to a whole chord increases. In the unit disk, the mean at penalty zero is at most one and the mean at penalty sixteen is strictly greater than one. This finite comparison answers the monotonicity question in the negative. [Gro-Tsen’s question](https://mathoverflow.net/posts/comments/1328260)

## Statement

Let $P_0$ be the product of normalized planar area on the closed unit disk with itself. For endpoints $x,y$, write $R=\lVert y-x\rVert$ and let $L$ be the length of the intersection of their line with the disk. The coincident-pair event has probability zero. Give a pair density proportional to $e^{-c(L-R)}$ relative to $P_0$, and denote its expected distance by $\Delta(c)$. Lean proves

$$
\Delta(0)\leq 1 < \Delta(16).
$$

The proof identifies the endpoints of the chord on the line through the two drawn points. It also verifies that the tilted measure is a probability measure for every $c\geq0$. The final statement uses the ordinary real-valued expectation under that measure.

## Why sixteen suffices

At signed offset $h$, where $|h|\leq1$, the disk chord has length $L(h)=2\sqrt{1-h^2}$. If the separation is $r$, the polar area element for the displacement contributes $r$, and the possible longitudinal positions of the first point form an interval of length $L-r$. With $s=L-r$, the ratio for the mean therefore uses the two kernels

$$
K_j(c,L)=\int_0^L e^{-cs}s(L-s)^j\,ds,\qquad j=1,2.
$$

At zero penalty $K_2(0,L)=(L/2)K_1(0,L)$. Every chord has $L\leq2$. At penalty sixteen, direct integration gives $256K_1(16,L)\leq L$ and $256K_2(16,L)\geq L^2-L/4$. Over offsets $[-1,1]$, the integral of $L^2$ is $16/3$ and the integral of $L$ is at most $4$. Thus the integrated numerator exceeds the integrated denominator by at least $1/768$.

## Formal sources

- [PointPairs.lean](PointPairs.lean) derives the disk disintegration from translations, polar coordinates, isometric rotations and integration along horizontal slices. It applies to every nonnegative measurable function of signed offset and separation.
- [WeightedChords.lean](WeightedChords.lean) proves the exact finite-penalty kernel identities and estimates.
- [WeightedDisk.lean](WeightedDisk.lean) defines the normalized area product and its tilted law, and proves `WeightedDisk.not_antitone_expected_distance`. The finite witness appears as `WeightedDisk.meanDistance_zero_lt_sixteen`, with its interpretation as an expectation in `WeightedDisk.expectation_eq_meanDistance`.

The earlier manuscript gives the chord formula and a rectangle for which the mean changes direction. The disk comparison here answers the same monotonicity question with explicit finite penalties. Iosif Pinelis had questioned the proposed boundary distribution and suggested thin bodies. The original post and Kukushkin’s paper address the separate unweighted comparison of interior and boundary distances. [Public manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/af3cc586a35b40b81eae784be554934db08aaa43/weighted-chords/rectangle.md) · [Pinelis’s comment](https://mathoverflow.net/posts/comments/1328274) · [Original post](https://mathoverflow.net/questions/509554/) · [Kukushkin’s paper](https://arxiv.org/abs/2608.14833)

## Reproduction

The project pins Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Run these from the package directory with the Lean toolchain manager installed.

```sh
lake exe cache get
lake --wfail build
```

On 5 December 2026 this build passed locally with the workspace processor limit and the nine pinned dependency checkouts. The five printed axiom reports contained only `propext`, `Classical.choice` and `Quot.sound`. The package also proves that the distance is integrable under each nonnegative penalty and that the boundary of the disk has area zero.

A [single-file version](DiskMonotonicity.lean) is also available for the project proof checker. Run `lake env lean -DwarningAsError=true /path/to/DiskMonotonicity.lean` in the pinned mathlib environment.
