# Exactly three exceptions to the proposed two-coin cutoff

Hrishikesh Huilgolkar · Local research draft

Addona, Wagon and Wilf suggest that the last-intersection cutoff in their two-coin game satisfies \(n_0(j)<3j^2\). The exceptions are exactly \(j=2,3,4\). The first five cutoffs are \(1,16,31,48,69\). For all \(j\ge1\), the bounds \(n_0(j)\le3j^2+4\) and \(n_0(j)\le4j^2\) follow, and both constants are attained. [Authors' definition and proposed estimate, p. 38 of the preprint](https://arxiv.org/pdf/1002.1763#page=38) · [Journal article, pp. 58–60](https://dlib.si/stream/URN%3ANBN%3ASI%3ADOC-G7RWY3S3/98df0f83-ba44-4636-b73e-6612007e707b/PDF#page=30)

## A direct counterexample

Use the line evaluated in the proof of Theorem 9.13 in the journal article. At \(q=(1-\sqrt{j/(j+1)})/2\), this sets \(p=q+1/(2n+2j-1)\) and compares the weak player's strict win probabilities \(f(m+1)\) and \(f(m)\) at \(m=n+2j-1\). For every \(n\ge n_0(j)\) one must have \(f(m+1)<f(m)\). Put \(j=2,n=12\), giving \(q=(3-\sqrt6)/6\), \(p=q+1/27\), and \(m=15\).

Let \(U,D,H\) denote the probabilities that a round increases, decreases or leaves unchanged the weak player's lead. Direct multiplication gives
\[
 324U=21+2\sqrt6,\qquad 324D=33+2\sqrt6,\qquad 324H=270-4\sqrt6.
\]
The weak player gains a win only by breaking a tie, and loses a win only by losing a lead of one. Thus, with \(G(x)=(D+Hx+Ux^2)^{15}\),
\[
 f(16)-f(15)=U[x^{15}]G-D[x^{16}]G
 =\frac{71142091773718424703817820609141
       -28824715606176401295564388861984\sqrt6}
       {249751218699058108948113661334913024}.
\]
To check the two coefficients directly, they are
\[
 [x^{15}]G=\sum_{i=0}^7\frac{15!(DU)^i H^{15-2i}}{i!^2(15-2i)!},
 \qquad
 [x^{16}]G=\sum_{i=0}^7\frac{15!D^i U^{i+1}H^{14-2i}}{i!(i+1)!(14-2i)!}.
\]
Write the numerator as \(A-B\sqrt6\). Since \(20A-49B=10430770771724830593701357945604>0\) and \(\sqrt6<49/20\), the increase is strictly positive. It is approximately \(0.00000214712\). In particular \(n_0(2)>12=3\cdot 2^2\).

## The positive sign criterion

Set \(y=q/(1-q)\), \(\rho=\sqrt{q(1-p)/(p(1-q))}\), \(t=(1-\rho)/y\), and \(K=2y\rho/(\rho+y)^2\). The parameter identities are
\[
 j=\frac{(1-y)^2}{4y},\qquad
 \delta=p-q=\frac{y(1-\rho^2)}{(1+y)(\rho^2+y)},\qquad
 m=\frac1{2\delta}+j-\frac12.
\]
For fixed \(y\), \(t\) increases with \(\delta\) as long as \(0<\rho<1\). The formulas below compare a continuum of coin biases at once.

From the [integration-by-parts proof for the first intersection](first-intersection.md), the win probability strictly decreases if \(D_0<1-\rho=yt\), where the positive moment ratios satisfy
\[
 D_i=\frac{2i+1}{(i+1)+(2m+2i+3)K-(m+i+2)K D_{i+1}},\qquad 0<D_i<2.
\]
For \(0<K<1/2\) the right side maps \([0,2]\) increasingly into \((0,2)\). Introduce
\[
 V=2(\rho+y)^2(1-\rho^2),\quad B=4y\rho(1-\rho^2),\quad
 C=\rho\big[(1+6y-y^2)\rho^2+1-2y+3y^2\big].
\]
Then \(B=KV\) and \(C=mKV\). Substitute \(\rho=1-yt\). For depth \(d\), start with \(P_d=2,Q_d=1\) and work backwards from \(i=d-1\) to zero by
\[
 P_i=(2i+1)V Q_{i+1},\qquad
 Q_i=\big[(i+1)V+2C+(2i+3)B\big]Q_{i+1}
       -\big[C+(i+2)B\big]P_{i+1}.
\]
Now \(Q_i>0\) and \(P_0/Q_0>D_0\) on the tested domains, since \(V>0\) and all the original denominators are positive there. Let \(S_d\) be \(ytQ_0-P_0\) with its maximal common monomial in \(y,t\) removed. Showing \(S_d>0\) suffices.

## All indices from six onwards

For \(j\ge6\), \(0<y<1/25\), since \((1-y)^2/(4y)\) decreases on \((0,1)\) and takes the value \(144/25<6\) at \(1/25\). We claim that \(n\ge3j^2-1\) implies \(0<t<3/2\). To check the upper endpoint, set \(r=2-3y\), \(a=(1-y)^2\). Evaluating the formula for \(\delta\) at \(\rho=r/2\) and comparing with \(1/(6j^2+2j-3)\) reduces the claim to positivity of
\[
 E=(6a^2+8ya-48y^2)y(4-r^2)-16y^2(1+y)(r^2+4y).
\]
After removing its common power of \(y\), put \(y=z/[25(1+z)]\) and clear \(25^5(1+z)^5\). The coefficients, in increasing order, are
\[
 78125000,\quad319531250,\quad493625000,\quad344885000,\quad96400400,\quad3734096.
\]
On this rectangle \(\rho>1-(1/25)(3/2)>y\), so \(0<K<1/2\). To certify the moment bound everywhere inside, apply the substitutions
\[
 y=\frac{z}{25(1+z)},\qquad t=\frac{3w}{2(1+w)}
\]
to \(S_{16}\), clearing the positive denominators in its two variables at their respective degrees. The resulting polynomial has degree 75 in \(z\), degree 61 in \(w\), and positive integer coefficients at all \(76\cdot62=4712\) monomials. Thus the proposed inequality holds for every \(j\ge6\). The [exact standard-library verifier](check_quadratic_cutoff.py) gives the recurrence and the complete coefficient test in integer arithmetic.

## The four remaining finite checks

The [first intersection](first-intersection.md) gives \(n_0(1)=1\). The same polynomial recurrence gives the other small cutoffs. The following rational bounds cover the continuous range \(n\ge n_*\) at each indicated index.

| \(j\) | \(n_*\) | Upper bound \(t_*\) for \(t\) |
|---:|---:|---:|
| 2 | 16 | 1392/1000 |
| 3 | 31 | 1434/1000 |
| 4 | 48 | 1538/1000 |
| 5 | 69 | 1610/1000 |

In each row \(y=2j+1-2\sqrt{j(j+1)}\). At \(t=t_*\), direct substitution gives \(\delta>1/(2n_*+2j-1)\), proving the covering property by monotonicity. All these intervals satisfy \(\rho>y\). Substitute \(t=t_*w/(1+w)\) in \(S_{24}\) at this fixed \(y\); the 94 coefficients of the cleared polynomial are all strictly positive. Their signs are checked exactly in the quadratic field by a single integer squaring comparison per coefficient of mixed sign. This proves \(n_0(j)\le n_*\).

For the reverse inequality evaluate the one-step probability change at \(n=n_*-1\). Write \(b=2n+2j-1\), \(s=\sqrt{j(j+1)}\). On multiplying the three step probabilities by \(4(j+1)b\), their numerators are
\[
 u=b-2(j+1)+2s,\qquad d=u+4(j+1),\qquad h=4(j+1)b-u-d.
\]
The same two-coefficient test as in the counterexample gives a positive sign in each of the four rows. These four direct evaluations and all coefficient signs above are checked by the same verifier. This proves \(n_0(j)=n_*\) for every row. The independent [large-index estimate](last-exception.md) identifies the sharp asymptotic constant in \(n_0(j)\sim2j^2\).
