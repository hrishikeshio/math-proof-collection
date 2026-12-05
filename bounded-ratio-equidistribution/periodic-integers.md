# Bounded successive ratios with uniformly distributed fractional parts

Hrishikesh Huilgolkar

There exists a deterministic increasing sequence of positive integers \(x_n\) with bounded ratios such that
\[
 \left(\left\{\frac{x_{n+1}}{x_n}\right\},
       \left\{\frac{x_{n+2}}{x_n}\right\}\right)
\]
is uniformly distributed on the unit square, while \(x_n\bmod k\) is periodic **from the first term** for every positive integer \(k\). One possible period is \(2^k\). This answers the existence question and disproves the modular nonperiodicity conjecture posed by John C. The source discussion also observes, by Cauchy–Schwarz, that ratios entirely in \((0,1)\) could not even meet the two marginal uniformity conditions. [Original question and comments, March 2026](https://mathoverflow.net/q/509100)

## One step that gives both uniform fractional parts

For a current ratio \(2\le r\le4\), take independent uniform random variables \(U,V\) on \([0,1]\) and put
\[
 S=2+U+\frac{V}{r}.
\]
Then \(2\le S\le 7/2\). Given \(V\), the fractional part of \(S\) is uniform because adding a constant to \(U\) preserves uniformity modulo one. Given \(U\), the same argument with \(V\) shows that the fractional part of \(rS=2r+rU+V\) is uniform. Thus each fractional part is uniform for every fixed \(r\).

## A deterministic recurrence using rational quadratics

Let \(P(t)=2-6\{t\}(1-\{t\})\). This continuous periodic function has the absolutely convergent Fourier series \(P(t)=\sum_{h\in\mathbb Z}w_h e(ht)\), where \(e(t)=\exp(2\pi it)\), \(w_0=1\), and \(w_h=3/(\pi^2h^2)\) for \(h\ne0\). Two integrations by parts give the coefficients directly. In particular \(1/2\le P\le2\).

Start with \(R_1=2\). Having written \(R_1,\ldots,R_n\), set \(r=R_n\), and take \(R_{n+1}\) to be the **leftmost minimizer on \([2,4]\)** of the finite function
\[
 Q_n(s)=\sum_{j<n}\left[
 P(r-R_j)\big(P(rs-R_jR_{j+1})-1\big)+P(s-R_{j+1})-1
 \right].
\]
For \(n=1\) the function is zero. At every later step this is a continuous piecewise quadratic with rational coefficients and rational breakpoints, inductively since \(r,R_j\) are rational. Each \(P(rs-R_jR_{j+1})\) or \(P(s-R_{j+1})\) has boundedly many breakpoints on \([2,4]\). There are only \(O(n)\) intervals to check. On each, a minimum occurs at an endpoint or a quadratic vertex. Thus the recurrence specifies a rational sequence using exact rational arithmetic.

To prove equidistribution, consider for integers \((h,k)\ne(0,0)\) the complex numbers
\[
 \phi_{h,k}(r,s)=
 \begin{cases}
 e(hr+krs),& k\ne0,\\
 e(hs),& k=0.
 \end{cases}
\]
For the one-step law above at fixed \(r\), each of these has expectation zero. For \(k\ne0\) this uses uniformity of \(\{rS\}\), and for \(k=0\) it uses uniformity of \(\{S\}\). Write \(Z_{h,k}(n)=\sum_{j=1}^n\phi_{h,k}(R_j,R_{j+1})\), and define the nonnegative quantity
\[
 E_n=\sum_{(h,k)\ne(0,0)}w_hw_k |Z_{h,k}(n)|^2 .
\]
Expansion of the squared modulus gives
\[
 E_n-E_{n-1}=3+2Q_n(R_{n+1}).
\]
Indeed the diagonal contribution is \(P(0)^2-1=3\). In each cross term the sum over \(k\ne0\) factors into \(P(r-R_j)(P(rs-R_jR_{j+1})-1)\), and the sum over \(k=0,\ h\ne0\) gives \(P(s-R_{j+1})-1\). Absolute convergence permits all sums and conditional expectations. The one-step law has \(\mathbb E Q_n(S)=0\), so the prescribed minimum is at most zero. Therefore \(E_n\le3n\).

Every fixed nontrivial Fourier sum divided by \(n\) tends to zero. For \(k=0\) replacing \(R_{j+1}\) by \(R_j\) changes the sum by at most two, by telescoping. The Weyl criterion proves uniform distribution of \((\{R_j\},\{R_jR_{j+1}\})\).

There is also a quantitative bound. Star discrepancy is the largest absolute error in the fraction of points in an origin-anchored rectangle in the unit square. In the two-dimensional Erdős–Turán–Koksma inequality with frequency cutoff \(H\), the error is bounded by a constant times \(1/H\) plus the weighted sum of the normalized Fourier magnitudes over \(0<\max(|h|,|k|)\le H\), with coefficients \(1/(\bar h\bar k)\), \(\bar h=\max(1,|h|)\). Cauchy–Schwarz and \(E_n\le3n\) bound this latter sum by \(O(H/\sqrt n)\), since \(1/(\bar h^2\bar k^2w_hw_k)\) is bounded uniformly. The \(k=0\) index correction adds \(O(\log(2H)/n)\). Taking \(H=\lfloor n^{1/4}\rfloor\) gives discrepancy \(O(n^{-1/4})\).

Selecting points by minimizing accumulated kernel discrepancy has an established literature. Here the admissible pair has the additional constraint that its first coordinate is the preceding ratio. The conditional uniformity construction supplies the zero expectation needed at each constrained step. [Chen, Welling and Smola on kernel herding](https://proceedings.mlr.press/r8/chen10a.html) · [Kuipers and Niederreiter on the discrepancy inequality](https://web.maths.unsw.edu.au/~josefdick/preprints/KuipersNied_book.pdf#page=132)

## Integer values periodic in every modulus

Set \(x_1=1\). To construct \(x_{n+1}\), put \(j=\lfloor\log_2 n\rfloor\), \(P=2^j\), and let \(a=1+(n\bmod P)\), so \(a\le n\). Take the smallest integer at least \(R_n x_n\) that is congruent to \(x_a\) modulo \(j!\), using \(0!=1\).

For each fixed \(k\ge1\), we claim \(x_m\equiv x_{1+((m-1)\bmod 2^k)}\pmod{k}\) for all \(m\). This is immediate for \(m\le2^k\). Otherwise \(j=\lfloor\log_2(m-1)\rfloor\ge k\) and \(k\mid j!\). The construction gives \(x_m\equiv x_a\pmod k\) at a strictly earlier index \(a\equiv m\pmod{2^j}\). Since \(2^k\mid2^j\), induction proves the claim.

Finally \(x_n\ge2^{n-1}\) and
\[
 0\le x_{n+1}/x_n-R_n<j!/x_n\longrightarrow0.
\]
Indeed \(\log_2(j!)\le j^2=O((\log n)^2)=o(n)\). The resulting ratios are bounded and their two-factor products differ from \(R_nR_{n+1}\) by an exponentially decreasing error. Their images on the unit torus share the joint uniform limit and the discrepancy bound above. To see the latter, discard the first \(O(\log n)\) indices so every remaining perturbation is smaller than \(1/n\). Changing membership of a rectangle then requires a point within \(1/n\) of one of its four sides. These strips have total area \(O(1/n)\), and their empirical frequencies differ from their areas by \(O(n^{-1/4})\) by the preceding box bound and inclusion-exclusion.

The original MathOverflow thread contains comments by Wojowu, John C and Carl Schildkraut about the restricted interval \((0,1)\). I found no posted solution to either of the stated bounded-ratio questions in the thread or the indexed searches checked. [Original discussion](https://mathoverflow.net/q/509100)

## What happens in the proposed random example

The question describes simulations in which \(x_{n+1}=2x_n+J_n\), with \(J_n\) chosen uniformly from \(0,\ldots,x_n-1\) at each step. In this model the one-step fractional parts are uniform in the limit, but the two-step fractional parts have a different limiting density. If \(U_n\) are independent uniforms on \([0,1]\), set \(J_n=\lfloor x_n U_n\rfloor\). Since \(x_n\ge2^{n-1}\), the one-step ratios differ from \(2+U_n\) by quantities tending to zero. The empirical law of consecutive independent uniforms is almost surely product Lebesgue measure, by applying the strong law separately to the disjoint even-indexed and odd-indexed pairs.

For independent \(A,B\) uniform on \([2,3]\), changing variables \(z=AB\) gives density \(\log(z/4)\) on \([4,6]\) and \(\log(9/z)\) on \([6,9]\). Summing the five integer translates shows that the limiting density of the two-step fractional parts, for \(0<t<1\), is
\[
  \log\!\frac{729(4+t)(5+t)}{16(6+t)(7+t)(8+t)}.
\]
This is nonconstant, since its argument is a quotient of a quadratic and a cubic. The dependence between consecutive ratios in the construction above supplies exact uniformity.
