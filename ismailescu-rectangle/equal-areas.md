# Crossing curves can cut a rectangle into exactly equal pieces

**Hrishikesh Huilgolkar** · Local research manuscript · 4 December 2026

**Theorem.** For every \(m\ge2\) there are \(m\) polynomials on \([0,\pi]\), taking values strictly between \(-1\) and \(1\), with these properties. Each has exactly one interior local extremum. Each pair of graphs crosses once, transversely, and no three graphs meet. All \(N=1+m(m+1)/2\) pieces of the rectangle have exactly the same area, \(2\pi/N\).

Dan Ismailescu's Conjecture 3 predicts that the ratio between the largest and smallest areas must tend to infinity under these conditions for differentiable functions. These examples have ratio **one** at every curve count. The original paper uses \(n=m+1\). [Ismailescu, *Slicing the Pie*, §5, Conjecture 3, pp. 271–272](https://link.springer.com/content/pdf/10.1007/s00454-003-0008-5.pdf#page=9)

The starting picture is a row of bouncing balls. Follow the height of each ball from left to right. Its path turns once and crosses every other path once. We choose where to stretch the drawing horizontally, getting all the areas close to equal. Moving a short stretch of one curve then gives area to one neighbor and takes precisely that much from the other. These transfers finish the construction. [Animation of the starting pattern](bouncing-curves.gif)

For a concrete example, four curves form eleven equal regions. The accompanying drawing uses piecewise continuously differentiable curves. All eleven areas were integrated using exact fractions. [Four-curve drawing](four-equal.png) · [Construction and exact area calculation](draw-four-equal.py)

## The bouncing paths

On \(I=[1/2,m+1/2]\) take \(h_j(t)=\operatorname{dist}(t+2j,2m\mathbb Z)\) for \(0\le j<m\). These paths range from zero to \(m\). A path turns at \(t=-2j\pmod m\), exactly once in the interior. Two different phases have the same height only when they are opposite modulo \(2m\), so paths \(i,j\) meet at \(t=-i-j\pmod m\), exactly once in the interior. Their slopes there are opposite. At a given height there are at most two phases, which excludes triple crossings.

Let \(d=\operatorname{dist}(t,2\mathbb Z)\). Folding the equally spaced phases shows that the height of rank \(2k\) is \(2k-d\), and that of rank \(2k+1\) is \(2k+d\), with ranks starting at one. For \(1\le b<m\) the gap between ranks \(b,b+1\) closes precisely at the integers congruent to \(b\) modulo two. Each interval of that gap between closures, clipped at the ends of \(I\), is a distinct cell. The number of curves below a point fixes its rank, and at that rank the open gap is connected up to its next closure. There are also the cells above and below all the paths after the following change of height.

Use the slices \(s_k=k+1/2\), \(0\le k\le m\). On every slice the ranked heights are \(1/2,3/2,\ldots,m-1/2\). Choose positive numbers \(D_b\) as specified below for the new gap heights at these slices. The two outer gaps will each have height one. The new rectangle has height \(H=2+\sum_{b=1}^{m-1}D_b\). To obtain smooth paths, write
\[
 z_j(t)=G\big(-\cos(\pi(t+2j)/m)\big).
\]
The cosine argument here is strictly increasing as a function of folded height \(h_j\): its value is \(-\cos(\pi h_j/m)\). Prescribe the first slice height to be one and the successive differences to be the \(D_b\). At arguments \(-1,1\) prescribe heights \(1/2,H-1/2\). There is a smooth increasing \(G\) meeting these data with \(G'>0\) everywhere on \([-1,1]\). Start its derivative at a positive constant smaller than all secant slopes between consecutive prescribed points. In each intervening open interval add a nonnegative smooth bump with the integral needed to reach the next value. The resulting graphs lie strictly inside the walls and keep every original crossing and turn. Each turn has nonzero second derivative, since \(G'>0\).

## Equal areas on finitely many slices

First put horizontal mass \(w_k\) at slice \(s_k\), with total mass one, and use ordinary length vertically. Use the inward value at either endpoint slice.

* For \(m=2h\), put \(w_k=1/(h+1)\) at the even-indexed slices and zero at the others. Set \(D_b=h+1\) for every gap. Each interval at each rank contains exactly one even-indexed slice, including the first and last partial intervals. Thus the measure of every internal cell is one.
* For \(m=2h+1\), put \(J=(h+1)(h+2)\) and choose
  \[
    w_{2j}=(h+1-j)/J,\qquad w_{2j+1}=(j+1)/J,\qquad 0\le j\le h.
  \]
  Set \(D_b=h+2\) for odd \(b\) and \(D_b=h+1\) for even \(b\). In an even rank gap the slices are paired \((2j,2j+1)\), with combined mass \(1/(h+1)\). In an odd rank gap the two end intervals have a single slice, of mass \(w_0=w_m=1/(h+2)\). The other intervals pair \((2j-1,2j)\), also of mass \(1/(h+2)\). The gap height times its horizontal mass is again one in every cell.

In both cases the two outer cells have measure one, since their heights on every chosen slice equal one. Each pair crosses just once, in the interior, without triple intersections. The usual subdivision count gives \(N=1+m(m+1)/2\) cells: the \(j\)-th graph adds \(j\) cells as its \(j-1\) crossings cut it into \(j\) arcs. Equivalently, one may count the gap intervals above. In particular \(H=N\).

## Converting the slice measures to exact Euclidean areas

Approximate the positive slice masses by smooth strictly positive horizontal densities \(\rho_\epsilon\) on \(I\), of integral one. Normalized bumps concentrating at the slices plus a vanishing proportion of uniform density suffice. The weighted areas of all cells tend to one: their vertical widths are bounded and continuous at the slices. For an endpoint slice take the one-sided width.

Choose fixed disjoint small neighborhoods of the positive-mass slices containing no crossing or turn. The absolute derivatives of all curves, all gaps and all wall clearances have positive minima on these neighborhoods. Choose a smooth bump \(B_k\) in each, equal to one at its slice. Bumps at endpoints are restricted from a neighborhood in the real line. Moving curve \(j\) vertically by \(p B_k\) changes the two neighboring weighted areas by opposite amounts, of magnitude \(|p|\int B_k\rho_\epsilon\). The integral tends to \(w_k>0\). Small moves leave all curve orders and derivative signs intact, and their area changes add exactly because widths are differences of consecutive graph heights.

Join two cells by an edge when they are neighbors on a positive-mass slice. This graph is connected: each slice gives a path from the bottom cell to the top cell, and every cell occurs on at least one such path. Take a spanning tree. The deficits between the present areas and one sum to zero. On the tree edge above each subtree transfer the sum of its deficits into that subtree, with the sign giving the direction. The net transfer into each vertex equals its own deficit. There are finitely many edges and every deficit tends to zero, so every required bump coefficient tends to zero. For sufficiently small \(\epsilon\) the moves therefore preserve all crossings, unique turns and clearances. They give each cell weighted area exactly one.

Use the increasing horizontal coordinate \(X(t)=\int_{1/2}^t\rho_\epsilon(u)\,du\). Ordinary area in \((X,z)\) equals the weighted area just constructed. An affine rescaling of \([0,1]\times[0,H]\) to \([0,\pi]\times[-1,1]\) gives area \(2\pi/N\) to every cell. This completes the proof for smooth functions. [Detailed transfer argument](exactly-equal.md#correcting-a-smooth-approximation-exactly)

## Polynomial graphs with the same exact areas

Work in the final rectangle. Let \(T\) be the finite set of all crossing abscissae. Approximate each smooth graph and each of the \(N-1\) spanning-tree bump directions by polynomials in the \(C^2\) norm. This is elementary: approximate its second derivative uniformly by a polynomial and integrate twice with matching initial data. Correct each approximating polynomial by the Lagrange interpolant of its value errors on \(T\). This correction tends to zero in \(C^2\), because \(T\) is fixed and finite. Thus each base graph matches its original value at every crossing abscissa, and each approximating direction vanishes on \(T\). A direction changes the same single graph as its original bump.

In a fixed sufficiently small \(C^2\) neighborhood, any such interpolating graphs retain the crossing pattern and one turn each. Indeed each pair's unique crossing is transverse, so its difference is strictly monotone in a neighborhood of that crossing and stays away from zero off that neighborhood. Each graph has nonzero second derivative near its unique turn and derivative bounded away from zero off that neighborhood. The endpoint derivative signs and all wall clearances persist. Consequently for all sufficiently good polynomial approximations and all sufficiently small coefficients on their directions, all crossings occur at exactly the original times, and all graph orders between successive crossing times are fixed.

Every cell area now depends **affinely** on the coefficients: on each of these fixed time intervals its width is a difference of two fixed graph labels or a graph and a wall. Omit one cell, whose area is determined by the others. The matrix of the remaining \(N-1\) area changes for the smooth directions is the reduced incidence matrix of the tree with nonzero column factors, hence invertible by leaf elimination. The polynomial matrices converge to this matrix by uniform convergence of the directions. They are eventually invertible with bounded inverse. The base polynomial areas converge to the equal target areas as well. Solving the finite linear system for their deficits gives coefficients tending to zero. These stay in the neighborhood just described and give **exact equality** for the polynomial graphs.

This manuscript is local and awaits external review. A search of the original wording and of the paper's public citation record found no earlier resolution of the rectangle conjecture. The straight-line and great-circle questions in the same paper remain separate. [OpenAlex citation record](https://api.openalex.org/works?filter=cites%3AW2130566588) · [2022 packing survey, p. 21](https://arxiv.org/pdf/2202.11366#page=21) · [2026 paper on great circles](https://arxiv.org/abs/2611.15244)
