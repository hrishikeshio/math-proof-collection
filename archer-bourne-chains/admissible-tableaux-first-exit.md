# A single determinant for admissible tableaux of any shape

**Hrishikesh Huilgolkar** · Local mathematical manuscript · 5 December 2026

Let \(\lambda=(\lambda_1,\ldots,\lambda_R)\) be a partition of \(n>0\), with positive parts. Put \(\ell_i=\lambda_{R+1-i}\). The number of admissible standard tableaux of shape \(\lambda\) is the determinant in (2). Its entries are nonnegative integers given by multinomial coefficients. Its order is polynomial in \(n\) for fixed \(R\), and at most \(1+R(R-1)4^{\sqrt n}\) for every shape. The enumeration uses the first step of a lattice path that would violate a column inequality. [Du Preez et al., Definition 3.1 and Problem 6.8](https://arxiv.org/html/2412.18058v1#S6)

## Which diagram to count

Slide each column down to the baseline at row \(R\), preserving the order of its entries. The resulting diagram has \(\ell_1\le\cdots\le\ell_R\) cells in its rows, read from the top, and every row starts at the left edge. Indeed the length of row \(i\) is the number of original columns of height at least \(R+1-i\). The authors' gravity formulation says that admissibility requires rows to increase left to right in this picture. Columns still increase downwards.

Conversely, start with any bijective filling of this diagram increasing rightwards and downwards. Lifting the columns back gives a standard tableau. To compare two adjacent entries of an original row, let their column heights be \(h\ge h'\). After gravity the right entry lies \(h-h'\) rows below the left entry. Moving down the left column to that level and then one step right proves the required comparison. Thus every such filling is counted exactly once. Reflecting the diagram in a horizontal line gives the standard extended tableaux \(\operatorname{SET}(\ell_1,\ldots,\ell_R)\) in Searles's French convention. Daugherty's English convention gives precisely the same filling before reflection. The number is also the coefficient of \(x_1\cdots x_n\) in the extended Schur function of that composition, by its definition using shin-tableaux. [Du Preez et al., Definition 3.1](https://arxiv.org/html/2412.18058v1#S3) · [Searles, §2.2](https://www.mat.univie.ac.at/~slc/wpapers/FPSAC2020/50-Searles.pdf#page=3) · [Daugherty, §1](https://fpsac2024.rub.de/public/extended_abstracts/daugherty.pdf#page=2)

## The determinant

Read the labels \(1,\ldots,n\) in order, recording one positive unit step in coordinate \(i\) for a label in row \(i\). The row requirements give a bijection between row-increasing fillings and paths from \(0\) to \(\ell=(\ell_1,\ldots,\ell_R)\). At a vertex \(v\), the set of occupied sites contains the site directly above each of its members whenever that site exists precisely when
\[
          v_i\ge\min(v_{i+1},\ell_i)\qquad(1\le i<R).
          \tag{1}
\]
Call such a vertex legal. Each of the first \(\min(v_{i+1},\ell_i)\) occupied sites of row \(i+1\) needs an occupied site immediately above. A full filling increases in its columns exactly when every path vertex is legal.

Let \(B\) be the set of vertices in the box \(0\le v\le\ell\) that fail (1) but are reached by one positive unit step from a legal vertex in the box. Explicitly, for some \(i<R\) they satisfy \(v_{i+1}=v_i+1\), \(v_i<\ell_i\), and \(v-e_{i+1}\) is legal. This description depends only on the parts of \(\lambda\). Any path that ever fails (1) has a first visit to \(B\). List its distinct vertices \(b_1,\ldots,b_M\) by nondecreasing coordinate sum, breaking ties arbitrarily.

For two vertices let \(K(u,v)=0\) unless \(u\le v\) coordinatewise. Otherwise set
\[
        K(u,v)=\frac{(\sum_i(v_i-u_i))!}{\prod_i(v_i-u_i)!}.
\]
Thus \(K\) counts unrestricted positive unit-step paths and \(K(u,u)=1\). Define \(U_{ij}=K(b_i,b_j)\), the column \(c_i=K(b_i,\ell)\), and the row \(d_j=K(0,b_j)\). Then
\[
      \boxed{\displaystyle
       A(\lambda)=\det\begin{pmatrix}
                            U&c\\ d&K(0,\ell)
                         \end{pmatrix}.}
      \tag{2}
\]
For \(M=0\) the determinant has the single entry \(K(0,\ell)\). The empty shape has one filling.

To prove (2), let \(h_i\) count paths whose first visit to \(B\) occurs at \(b_i\) and which end there. Decompose every path to \(b_j\) at that first visit. This gives \(d=hU\). The chosen order makes \(U\) upper triangular with diagonal entries one. Similarly the unrestricted count to \(\ell\) is \(A(\lambda)+hc\). Subtracting \(h\) times the top block of rows from the last row gives (2) with positive sign. Evaluation takes \(O(M^2)\) arithmetic operations after constructing the entries, by forward substitution for \(h\).

For example, if \(\lambda=(3,2)\), then \(\ell=(2,3)\) and the first-exit vertices are \((0,1),(1,2)\). Formula (2) gives
\[
    \det\begin{pmatrix}1&2&6\\0&1&2\\1&3&10\end{pmatrix}=2 .
\]
More generally for \(\ell=(a,b)\), \(a\le b\), the last \(b-a\) row steps are forced. Up to \((a,a)\) the count is the usual Catalan number \(\binom{2a}{a}/(a+1)\).

## How large is the determinant?

The relation \(v_{i+1}=v_i+1\) fixes one coordinate of a first-exit vertex from another. In particular
\[
       M\le \sum_{i=1}^{R-1}\ell_i
               \prod_{j\notin\{i,i+1\}}(\ell_j+1)
       =O_R(n^{R-1}).
\]
A second bound holds as the number of rows varies. A legal vertex has a prefix of \(t\) full rows. If \(t<R\), the counts in all remaining rows weakly decrease, since an unsaturated row bounds the count in the next row by (1), and the row capacities weakly increase. Let \(a=\ell_{t+1}\), \(r=R-t\). These remaining counts form a partition in an \(r\)-by-\(a\) rectangle, giving at most \(\binom{r+a}{r}\) possibilities for this \(t\). All \(r\) physical rows have length at least \(a\), so \(ra\le n\).

For positive \(r,a\), the binomial theorem gives
\[
 \binom{r+a}{r}\le (1+a/r)^r(1+r/a)^a\le 4^{\sqrt{ra}}.
\]
For the second inequality, by symmetry take \(z=a/r\ge1\). The logarithm of the middle expression divided by \(\sqrt{ra}\) is
\(H(s)=s\log(1+s^{-2})+s^{-1}\log(1+s^2)\), where \(s=\sqrt z\). Its derivative is nonpositive because
\((z-1)\log(1+1/z)\le(z-1)/z\le\log z\); equivalently \(z\log(1+1/z)\le\log(1+z)\). Hence \(H(s)\le H(1)=\log4\). There are \(R\) possible values of \(t<R\), and each legal vertex has at most \(R-1\) outward steps since a step in row 1 cannot create a violation. The full vertex has none. This proves \(M\le R(R-1)4^{\sqrt n}\).
