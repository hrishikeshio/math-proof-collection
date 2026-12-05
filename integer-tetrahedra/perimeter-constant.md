# The leading constant for integer tetrahedra of fixed perimeter

Hrishikesh Huilgolkar · Local research draft

Let \(t_n\) count Euclidean congruence classes of nondegenerate tetrahedra with six positive integer edge lengths summing to \(n\). Then \(t_n=n^5/C+O(n^4)\), where **\(229025.9466171<C<229025.9466185\)**. In particular the power of five in East, Hendriksen and Park's Conjecture 4.1 is correct. The denominator \(229024\) in their precise statement is too small, as is the corresponding denominator after the change of normalization in their equivalent Conjecture 4.2. The authors explicitly described their numerical choice as tentative. [Original conjectures, §§4.1–4.2](https://arxiv.org/pdf/2112.00899#page=12) · [Published paper](https://doi.org/10.1016/j.comgeo.2022.101915)

The connection uses the probability \(p\) that six random pieces of a unit stick form a tetrahedron when assigned to *specified* edges. Vamshi Jandhyala gave an exact integral for \(p\) and used two numerical methods to estimate it as \(0.0125749944167\ldots\). Here the tetrahedron count follows from a lattice limit, and two quadrature inequalities turn that integral into a rigorous enclosure. [Jandhyala's paper, programs and numerical result](https://vamshij.com/research/broken-stick-feynman/)

## From a random stick to integer edge lengths

Assign six edge lengths to a labeled complete graph on four vertices. A strictly positive length assignment is a nondegenerate tetrahedron precisely when the \(3\times3\) matrix with entries \((\ell_{0i}^2+\ell_{0j}^2-\ell_{ij}^2)/2\) is positive definite. This is the Gram matrix of the three edge vectors from vertex 0. In the simplex of six lengths summing to one, the valid assignments form a region with boundary of measure zero. The boundary is contained in the coordinate faces and the zero set of the Gram determinant, a polynomial nonzero at the regular tetrahedron.

Positive integer compositions of \(n\) into six parts, divided by \(n\), are uniform lattice samples of this simplex. Riemann sums give a limiting valid fraction equal to its relative volume, precisely \(p\), since five independent uniform cuts give uniform simplex spacings. There are \(\binom{n-1}{5}\sim n^5/120\) compositions. Every assignment with all lengths distinct has 24 distinct labelings in its congruence class. Assignments with any two equal lengths number \(O(n^4)\), and a labeled edge matrix determines its tetrahedron up to isometry. Therefore
\[
                    t_n\sim\frac{p}{2880}n^5,\qquad C=2880/p.
\]

The error in the count is \(O(n^4)\) by a direct grid bound. Write the sixth normalized length as one minus the sum of the first five, and extend the indicator of the valid region by zero to the whole unit five-cube. On every line parallel to a coordinate axis, the indicator is one on a bounded number of intervals, uniformly over that line. The six positivity tests are linear, and the three leading principal minors of the Gram matrix have degrees at most 2, 4 and 6. Restricting to a line gives only boundedly many roots; an identically zero strict test makes the slice empty. The one-dimensional average over the grid \(1/n,2/n,\dots,1\) differs from the integral on such a slice by \(O(1/n)\). Replace the five grid averages by integrals one at a time. Every remaining averaging operator has mass one, so the errors add to \(O(1/n)\). Multiplication by \(n^5\) and the preceding bound on repeated lengths give the stated error.

## A rational integrand on a cube of five ratios

In Jandhyala's tetrahedron formula let \(U(\beta)\) be the sum of the 16 monomials \(\prod_{e\notin T}\beta_e\), one per spanning tree of the four-vertex graph. Then
\[
 p=\frac4\pi\int_{(0,\infty)^6}e^{-\sum\beta_e}
              \frac{\prod_e\beta_e^{1/2}}{U(\beta)^2}\,d\beta.
\]
Order the six edges by decreasing \(\beta\), writing \(\beta_i=s c_i\) where \(c_0=1\) and \(c_i=t_1\cdots t_i\) for \(1\le i\le5\); \(0<t_j<1\). Write \(E=\sum_{i=0}^5 c_i\). Integrating \(s^2e^{-sE}\) gives \(2/E^3\). For each variable \(t_j\) take \(m_j\) to be its minimum exponent in any monomial of \(U(c)\). Set \(D(t)=U(c)/\prod_jt_j^{m_j}\). Its constant term is positive: choosing a maximum-weight basis by taking the earliest available edge in this order maximizes the size of the basis in every prefix at once. In this four-vertex case one can equivalently check the assertion directly on the 16 monomials for each ordering, as the certificate does.

Each ordered sector contributes to \(p\) its integral
\[
 \frac8\pi\int_{[0,1]^5}\frac{\prod_{j=1}^5t_j^{a_j}}{D(t)^2E(t)^3}\,dt,
 \qquad a_j=5-j+\frac{6-j}{2}-2m_j.
\]
The five exponents in order are \(5/2,3,3/2\text{ or }7/2,2,1/2\). Permuting the four graph vertices and collecting identical integrands leaves 30 distinct sectors, with their respective multiplicities accounting for all 720 orders. Jandhyala already used sector decompositions in his numerical work. [Original integration and checks](https://github.com/jvvk/mathematics/tree/main/broken-stick-feynman)

## Why the two quadrature rules give bounds

Fix the other four ratios in the interior and vary \(x=t_j\). In the planar dual of the tetrahedral graph, take the oriented edge incidence matrix \(B\) with one vertex row removed. By Cauchy–Binet and spanning-tree duality, \(U(c)=\det(B\operatorname{diag}(c)B^{\mathsf T})\). Reducing to three rows gives determinant zero on non-trees and squared determinant one on trees. Each \(c_i\) is either fixed or a fixed positive weight times \(x\), so the determinant is \(\det(H+xK)\) with \(H,K\) positive semidefinite and \(H+K\) positive definite. Congruence by \((H+K)^{-1/2}\) factors it, up to a positive scalar, as \(\prod_i(1-\lambda_i+\lambda_i x)\) with \(0\le\lambda_i\le1\). The factors \(x\) at \(\lambda_i=1\) account exactly for the monomial removed in \(D\). All remaining factors are positive affine functions of nonnegative slope. Also \(E\) is positive affine in \(x\).

Thus \(f=1/(D^2E^3)\) is completely monotone in each individual ratio: its successive derivatives alternate sign by the product rule. The inequalities extend to the closed cube by continuity, since \(D,E\ge1\). For the measure \(x^{a_j}dx\) on \([0,1]\), Gaussian quadrature gives a lower bound for such functions. The left Gauss–Radau rule, which includes 0, gives an upper bound. Indeed Hermite interpolation at the Gaussian nodes has remainder with sign of \(f^{(2q)}\) times a product of squares. Interpolating at 0 and doubly at the other Radau nodes instead gives the sign of \(x f^{(2q-1)}\) times a product of squares. The rules integrate their interpolants exactly. Their weights are positive, so the five one-dimensional comparisons can be made successively. No hypothesis on mixed derivatives is needed.

## Reproducing the enclosure

The certificate needs standard Python and Node.js and runs as one calculation. From the research workspace:

~~~powershell
. .\Limit-ResearchCpu.ps1
python integer-tetrahedra/certify_perimeter.py 12
~~~

The driver constructs the orthogonal polynomials for weight \(x^a\) by Rodrigues' formula. With the normalization \(P_k(1)=1\), the coefficient of \(x^i\) is \((-1)^{k-i}\binom{k}{i}\binom{a+i+k}{k}\) and the squared norm is \(1/(2k+a+1)\). For the left Radau rule use 0 together with the roots of \(P_{q-1}\) for weight \(x^{a+1}\). Exact rational polynomial signs isolate each root. For either rule the reciprocal node weight is \(\sum_{k=0}^{q-1}(2k+a+1)P_k(x)^2\). This follows from exact integration of products of degree less than \(q\), which makes the square matrix of weighted normalized evaluations orthogonal.

The Python program encloses these weights by rational interval arithmetic. It rounds the nodes and weights to dyadics of denominator \(2^{48}\). Since \(f\) decreases in each variable, moving a node left and increasing its weight is safe for the upper rule. Reversing both directions is safe for the lower rule. The companion program sums with arbitrary-size integers and directed rounding on an 80-bit fixed-point grid. Every monomial has nonnegative coefficients. Finally two rational bounds for \(\pi\) are checked via Machin's identity and the alternating arctangent series. At order 12 the certificate in particular gives
\[
        0.01257499440785<p<0.01257499445157 .
\]
Already these limits exclude every integer value of \(C\). Running the same certificate with argument 16 tightens the bounds to
\[
  0.012574994416672942\ \le p\le\ 0.012574994416740678.
\]
Exact division of 2880 by these rational endpoints yields the interval for \(C\) in the opening paragraph. [Root and weight certificate](certify_perimeter.py) · [Directed integer summation](sum_sectors.js)

The computed bounds certify the leading constant. They give no elementary closed form for the marked probability. The version where the six pieces can be assigned to edges in any order is a different probability in the original broken-stick question. [Original probability discussion](https://mathoverflow.net/questions/142983/probability-that-a-stick-randomly-broken-in-five-places-can-form-a-tetrahedron)
