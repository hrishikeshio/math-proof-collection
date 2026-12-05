# Smooth crossing graphs can divide a rectangle into exactly equal areas

**Hrishikesh Huilgolkar** · Research draft · 4 December 2026

For every even integer \(m\ge2\), there are \(m\) smooth functions on \([0,\pi]\), with values strictly between \(-1\) and \(1\), whose graphs cut the rectangle into
\[
                    F=1+\frac{m(m+1)}2
\]
cells of area exactly \(2\pi/F\) each. Every graph has exactly one local extremum in the open interval. Each pair crosses once, with distinct derivatives, and no three graphs meet. This disproves Conjecture 3 of Ismailescu with the smallest possible largest-to-smallest area ratio, namely one. His parameter is \(n=m+1\). [Ismailescu, *Slicing the Pie*, pp. 271–272](https://link.springer.com/content/pdf/10.1007/s00454-003-0008-5.pdf#page=9)

## A family with a distinguished slice in every cell

Put \(h=2\pi/m\), and index the curves by \(j\in\mathbb Z/m\mathbb Z\). Start with
\[
              f_j(x)=G(-\cos(x+(j+1/4)h)),
\]
where \(G\) is smooth with positive derivative on \([-1,1]\) and has image inside \((-1,1)\). Its values will be chosen below. Each graph has exactly one interior extremum, since the ends of the interval of length \(\pi\) avoid the zeros of the sine. Distinct curves \(i,j\) agree precisely when
\[
                 2x+(i+j+1/2)h\in2\pi\mathbb Z.
\]
The roots are \(\pi\) apart, and neither endpoint is a root. At a crossing the phase angles are opposite modulo \(2\pi\) and their sines are nonzero, so the slopes are nonzero and opposite. A cosine value has at most two preimages on the phase circle, which rules out triple intersections.

Use the \(L=m/2+1\) vertical slices at \(x=sh\) for \(s=0,1,\ldots,m/2\). At each slice the phases form the same shifted regular \(m\)-gon. Their angular distances from zero, in increasing order, are
\[
                  t_r=(2r+1)h/4,\qquad r=0,\ldots,m-1.
\]
These slices contain no graph crossings or extrema, including at the endpoints of the rectangle.

For each \(1\le r<m\), the labels of the \(r\) lowest graphs on a slice form a cyclic interval of \(r\) consecutive labels. They are the phases inside an open arc about angle zero separating the \(r\)-th and \((r+1)\)-st distances. From slice zero to slice \(s\), the set of labels shifts by \(-s\) modulo \(m\). A nonempty proper cyclic interval has a unique member whose predecessor is outside it, so it has \(m\) distinct translates. Consequently the \(L(m-1)\) interior gaps on the slices all have different sets of graphs below them. Different such sets belong to different cells by continuity. At an endpoint slice, take the face on the inside of the rectangle, whose signs coincide with those on the gap.

There is one cell below all graphs and one above all graphs. These cells are connected, since the minimum and maximum of the graph ordinates are continuous and strictly inside the horizontal walls. Successively adding the graphs gives \(F\) cells in total. Indeed, the \(j\)-th graph is divided by its \(j-1\) crossings into \(j\) arcs, each of which splits a face. This follows also by Euler's formula for the embedded graph formed together with the rectangle boundary. As \(L(m-1)+2=F\), the slice gaps account for every cell. The two outer cells appear at every slice and each remaining cell appears once.

## Equal areas for a discrete measure on the horizontal axis

Choose positive numbers \(d,e\) by
\[
                    e=d/L,\qquad (m-1)d+2e=2.
\]
Prescribe \(G(-\cos t_r)=-1+e+rd\) for \(0\le r<m\). Set \(G(-1)=-1+e/2\) and \(G(1)=1-e/2\). These values increase strictly with their arguments. One smooth interpolation with positive derivative is obtained by starting the derivative at a positive constant below all the consecutive knot slopes. On the interior of each knot interval, add a nonnegative smooth bump whose integral supplies the remaining increase for that interval, then integrate starting at \(G(-1)\).

Give each of the \(L\) slices horizontal mass \(\pi/L\). Use ordinary length in the vertical direction, with the inward trace of the face on an endpoint slice. Each interior cell has measure \(d\pi/L\), and each outer cell has measure \(e\pi\). All measures thus equal \(2\pi/F\). The passage from these weighted slices to ordinary Euclidean area is given next.

## Correcting a smooth approximation exactly

The following argument works for any finite family of vertical slices free of crossings and extrema and on which the graph derivatives are nonzero. Suppose positive horizontal masses at the slices give all cells the same measure, and the graph described below connecting the cells is connected. A cell can have positive length on several slices.

Choose smooth positive horizontal densities \(\rho_\epsilon\) on \([0,\pi]\), of integral \(\pi\), converging weakly as measures to those slice masses. For example, approximate each mass by a normalized smooth bump in a shrinking neighborhood inside the interval and mix the result with a vanishing proportion of the uniform density. For every cell, its slice length varies continuously in a neighborhood of every chosen slice, with one-sided continuity at an endpoint. It is bounded by two. Its area under \(\rho_\epsilon(x)\,dx\,dy\) therefore tends to the common target.

Choose fixed, disjoint closed neighborhoods of the slices, one-sided at the endpoints, that contain no crossings or extrema. Shrink them so that every absolute graph derivative, every separation of consecutive graphs, and both wall margins have positive lower bounds on them. For each slice \(s\) choose a smooth nonnegative bump \(b_s\), supported in its neighborhood, with value one on that slice. At the horizontal endpoints use restrictions of smooth functions defined across the endpoints. Write
\[
                      c_{s,\epsilon}=\int_0^\pi b_s(x)\rho_\epsilon(x)\,dx .
\]
This coefficient tends to the positive mass of slice \(s\). Adding \(\theta_{j,s}b_s\) to curve \(j\) transfers exactly \(c_{s,\epsilon}\theta_{j,s}\) units of weighted area from the face immediately above it on that slice to the face immediately below. Several such changes add linearly because the face areas in each fixed-order neighborhood are integrals of consecutive ordinate differences. When all coefficients are sufficiently small in absolute value, every modified graph retains its derivative sign in these neighborhoods, every separation and wall margin remains positive, and all original crossings and extrema outside them persist.

Make a graph with one vertex for each arrangement cell and an edge for each such transfer between neighbors. Here each vertical slice supplies a path from the bottom cell to the top cell, through all its interior gaps. As the paths have these endpoints in common and visit every cell, this graph is connected.

For the unperturbed curves, let each vertex's deficit be target area minus current weighted area. Deficits sum to zero and all tend to zero. On a spanning tree, repeatedly send each leaf its deficit along the unique incident edge, update the neighboring deficit, and remove the leaf. This gives signed transfers that meet every deficit and tend to zero with \(\epsilon\), since each is a sum of deficits over a fixed subset of vertices. Divide each signed transfer by its edge coefficient \(c_{s,\epsilon}\), with the sign corresponding to upward displacement of that edge's curve. Set all other displacements to zero. For sufficiently small fixed \(\epsilon>0\), these perturbations satisfy the required smallness conditions and make all the weighted areas exactly equal.

Finally make the horizontal change of coordinate
\[
                  X=\int_0^x\rho_\epsilon(u)\,du.
\]
It is a smooth increasing diffeomorphism of \([0,\pi]\) and has Jacobian \(\rho_\epsilon(x)\). The perturbed graphs expressed as functions of \(X\) thus have exactly the claimed equal Euclidean areas. The change preserves each crossing and extremum and the strict bounds on the graph values.
