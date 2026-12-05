# The exact last-intersection cutoff at every index

Hrishikesh Huilgolkar · Local research draft

For the cutoff \(n_0(j)\) of Addona, Wagon and Wilf, every integer \(j\ge12\) satisfies
\[
 \boxed{\displaystyle n_0(j)=2j^2+\left\lfloor\frac{5j}{2}\right\rfloor+5.}
\]
For \(j=1,\ldots,11\), the cutoffs in order are
\[
             1,\ 16,\ 31,\ 48,\ 69,\ 93,\ 121,\ 153,\ 190,\ 230,\ 275.
\]
The proof uses two fixed rational inequalities to locate the last failure within a single integer step. Its series expansion explains the coefficients in the formula. Exact polynomial signs then establish the starting index. For large indices the [first and last failures bound one consecutive interval](first-failure.md). [Authors' question, p. 38](https://arxiv.org/pdf/1002.1763#page=38) · [Original uniform estimate and its three exceptions](quadratic-cutoff.md)

## Deriving the formula

Use \(y=q/(1-q)\), \(\rho=\sqrt{q(1-p)/(p(1-q))}\), and \(t=(1-\rho)/y\) from the companion proof. Recall the relations
\[
 j=\frac{(1-y)^2}{4y}, \quad
 n=\mathcal N(y,t):=\frac{(1+y)((1-yt)^2+y)}
                    {2y^2t(2-yt)}-j+\frac12 .
\]
At fixed \(y\), \(\mathcal N\) decreases strictly with \(t\) in the domain \(0<yt<1\). The exact sign test is \(D_0<yt\) for a decreasing win probability and \(D_0>yt\) for an increasing win probability. Here \(D_0\) is the moment ratio in the [continued-fraction proof](first-intersection.md).

Use the polynomials \(P_i,Q_i\) and the monomial removal in the [quadratic-cutoff proof](quadratic-cutoff.md#the-positive-sign-criterion). Take depth 12 and let the terminal ratio \(P_{12}/Q_{12}\) equal \(e=0\) or \(e=2\). Denote the respective resulting sign polynomials by \(S_e(y,t)\). The strict monotonicity at each of the 12 steps shows
\[
 (P_0/Q_0)_{e=0}<D_0<(P_0/Q_0)_{e=2}.
\]
Consequently \(S_2>0\) suffices for a decreasing win probability, and \(S_0<0\) suffices for an increasing win probability.

For each \(e\), divide \(S_e\) by its positive constant \(-[y^0t^1]S_e\) and write the result as \(2-t+yA_e(t)+y^2B_e(t)+O(y^3)\). The coefficient data needed below follow by polynomial multiplication in the recurrence.

| \(e\) | \(A_e(t)\) | \(2B_e(t)\) |
|---:|---|---|
| 0 | \(42-48t+23t^2/2\) | \(836-428t+430t^2-215t^3\) |
| 2 | \(34-23t+t^2\) | \(532+462t-121t^2-158t^3\) |

For reproduction, the two calls are `fraction_test(12,0)` and `fraction_test(12,2)` in the [integer polynomial verifier](check_quadratic_cutoff.py). These coefficients can equivalently be computed throughout modulo \(y^k\), keeping enough initial orders for the final monomial removal.

For all sufficiently small \(y>0\), each sign polynomial decreases strictly as a function of \(t\in[0,5/2]\), since its normalized derivative there is uniformly \(-1+O(y)\). The implicit function theorem gives a unique root \(T_e(y)\) near two. Writing this root as \(2+ay+by^2+O(y^3)\) yields \(a=A_e(2)=-8\) and \(b=A'_e(2)a+B_e(2)=6\) for both rows. Hence
\[
                   T_e(y)=2-8y+6y^2+O(y^3).
\]
Substitution into the exact formula for \(n\) gives
\[
 \mathcal N(y,T_e(y))=\frac1{8y^2}+\frac1{8y}+\frac{29}8+O(y)
                     =2j^2+\frac52j+\frac{33}8+O(1/j).
\]
In the first fraction defining \(\mathcal N\), the numerator expands to \(1-2y+17y^2+O(y^3)\), and the denominator divided by \(y^2\) expands to \(8-40y+88y^2+O(y^3)\).

Let \(M=2j^2+\lfloor5j/2\rfloor+5\). The real number \(2j^2+5j/2+33/8\) lies strictly between \(M-1\) and \(M\), at distance at least \(1/8\) from both. Thus for large \(j\) each of the two thresholds \(\mathcal N(y,T_e(y))\) lies strictly between these same integers. The physical parameters at \(n=M-1\) and \(n=M\) both have \(t\to2\). Indeed, at any constant \(t_0>0\) the leading term of \(\mathcal N(y,t_0)\) is \(1/(4t_0 y^2)\), whereas the two integers are asymptotic to \(1/(8y^2)\). Monotonicity sandwiches their \(t\)'s between any two constants bracketing two.

At \(n=M-1\), \(t>T_0\) gives \(S_0<0\), hence the intersection inequality fails. For every \(n\ge M\), \(0<t<T_2\) gives \(S_2>0\), hence the inequality holds. These two statements identify \(M\) as the exact cutoff.

## A uniform sign certificate from index 31

For \(j\ge31\), the odds satisfy \(0<y<1/125\). Put
\[
 L=2-8y+3y^2,\qquad U=2-8y+7y^2,\qquad H=2j^2+5j/2 .
\]
We check the following inequalities, valid throughout this open interval:
\[
 \begin{aligned}
 &\mathcal N(y,L)< H+9/2,\qquad
   \mathcal N(y,U)> H+4,\qquad
   \mathcal N(y,2)< H+7/2,\\
 &S_2(y,t)>0\quad(0<t<L),\qquad
   S_0(y,t)<0\quad(U<t<2).       
 \end{aligned}
\]
These inequalities suffice. Since \(M-H\in\{9/2,5\}\), the first places \(t(n)\) in \((0,L)\) whenever \(n\ge M\). The other two place \(t(M-1)\) in \((U,2)\). We have \(\rho>1-2/125>y\) throughout the relevant ranges.

Here are the exact polynomial signs. Set \(a=(1-y)^2\), \(r=1-yt\). The sign of \(\mathcal N(y,t)-H-b\) is the sign of
\[
 8(1+y)(r^2+y)-2t(1+r)\big[a^2+7ay+(8b-4)y^2\big].
\]
Evaluate at \((t,b)=(L,9/2),(U,4),(2,7/2)\) respectively, remove any common power of \(y\), substitute \(y=z/[125(1+z)]\) and clear denominators. Every nonzero coefficient has the indicated strict sign. For the two bivariate sign tests, substitute \(t=Lw/(1+w)\) in \(S_2\) and \(t=(U+2w)/(1+w)\) in \(S_0\). Clear the powers of \(1+w\), remove common monomials, then make the same \(y\) substitution. The first polynomial has 6,208 nonzero coefficients, all positive; the second has 6,438, all negative. These substitutions cover both required regions with \(z,w>0\). The [standard-library certificate](check_full_cutoff.py) performs these operations over the integers.

## The remaining indices

The [small-index proof](quadratic-cutoff.md) gives the exact cutoffs for \(1\le j\le5\). For each \(j=6,\ldots,30\), use depth 24 for sufficiently strong bounds. Take \(n_*=M+1\) for \(j\in\{6,7,9,11\}\) and \(n_*=M\) otherwise. The following steps certify those values without needing to scan game lengths.

1. Specialize each sign polynomial at \(y=2j+1-2\sqrt{j(j+1)}\). At each of the two values \(n=n_*\) and \(n=n_*-1\), enclose \(t(n)\) between consecutive multiples of \(10^{-6}\). The comparisons use the exact rational formula for \(\delta\) in the quadratic field. The enclosing interval lies inside \([0,3]\), where \(1-yt>y\).
2. Let \(h\) be the upper endpoint for \(t(n_*)\). Transform the terminal-two polynomial using \(t=hw/(1+w)\). Every coefficient of the cleared polynomial is strictly positive, proving success for all \(n\ge n_*\). At a possible endpoint, the leading coefficient supplies the same strict sign.
3. For the lower and upper endpoints \(l,h\) for \(t(n_*-1)\), transform the terminal-zero polynomial using \(t=(l+hw)/(1+w)\). Every coefficient of the cleared polynomial is strictly negative, proving failure at \(n_*-1\), including either endpoint.

The tests use integer arithmetic for each coefficient \(A+B\sqrt{j(j+1)}\). When its two terms have opposite signs, compare \(A^2\) and \(j(j+1)B^2\). The [same verifier](check_full_cutoff.py) checks both interval endpoints and all the signs for each of the 25 indices. Taken together the proofs determine \(n_0(j)\) for every positive integer.
