# An integer change of basis for taobaozhe’s matrix

Hrishikesh Huilgolkar

Taobaozhe asked whether a certain integer matrix of order \(n(n+1)/2\) has characteristic polynomial \((t^n-1)^{(n+1)/2}\) for odd \(n\), and whether its \(n\)th power is the identity. Both assertions hold. The change of basis below turns the matrix into a rotation of unordered pairs of positions on a circle. An unordered pair may contain the same position twice. [Original description of the matrix and both questions](https://mathoverflow.net/q/511647)

## Recovering the matrix from a substitution

Let \(n\ge 2\). In the polynomial ring \(\mathbb Z[x_1,\ldots,x_n]\), make the substitution

\[
T(x_1)=x_1,\qquad T(x_i)=x_{i-1}-x_n\quad(2\le i\le n).
\]

In degree two order the monomials by increasing larger index, then by increasing smaller index. The first three monomials are \(x_1^2,x_1x_2,x_2^2\). Their images are \(x_1^2,x_1^2-x_1x_n,x_1^2-2x_1x_n+x_n^2\). This gives the first column block of the displayed matrix in the question.

Every remaining block \(j\), for \(2\le j\le n-1\), consists of the monomials \(x_i x_{j+1}\) with \(1\le i\le j+1\). Their images are

\[
\begin{aligned}
T(x_1x_{j+1})&=x_1x_j-x_1x_n,\\
T(x_ix_{j+1})&=x_{i-1}x_j-x_{i-1}x_n-x_jx_n+x_n^2
                 &&(2\le i\le j+1).
\end{aligned}
\]

The terms without \(x_n\) give the upper block \(C_j\). In the bottom rows the first two columns have coefficient \(-1\) on \(x_1x_n\), each later column has coefficient \(-1\) on \(x_{i-1}x_n\), and every column after the first supplies another \(-1\) on \(x_jx_n\). In particular the last column has coefficient \(-2\) there. The \(x_n^2\) row is \((0,1,\ldots,1)\). These are all the entries of \(A_n\), so \(A_n\) represents the substitution in degree two.

## Rotating a circle of variables

Put \(y_i=x_i-x_{i+1}\) for \(1\le i<n\), and \(y_n=x_n\). This change of variables has an integer inverse \(x_i=\sum_{h=i}^n y_h\). Direct substitution yields

\[
T(y_1)=y_n,\qquad T(y_i)=y_{i-1}\quad(2\le i\le n).
\]

Consequently the products \(y_i y_j\), \(i\le j\), form an integer basis in which \(A_n\) permutes unordered pairs by rotating both indices one step. Thus \(A_n^n=I\). In fact its order is exactly \(n\), since the squares \(y_i^2\) form a cycle of length \(n\).

Partition the pairs by the shorter circular distance between their indices. For odd \(n\), each distance \(0,1,\ldots,(n-1)/2\) gives one orbit of length \(n\). A permutation cycle of length \(n\) has characteristic polynomial \(t^n-1\). Hence

\[
\chi_{A_n}(t)=(t^n-1)^{(n+1)/2}.
\]

For even \(n\), pairs at distance \(n/2\) have an orbit of size \(n/2\). Every other distance has an orbit of size \(n\). The same block definition therefore gives

\[
\chi_{A_n}(t)=(t^n-1)^{n/2}(t^{n/2}-1).
\]

The original block definition starts at \(n=2\). The substitution extends it to the one-dimensional identity for \(n=1\), which also satisfies the odd formula.

## Prior work

The degree-one substitution matrix is exactly the matrix in Proposition 4.3 of Ada Stelzer and Alexander Yong’s paper. Their Lemma 5.2 proves its characteristic polynomial is \(t^n-1\). Taking its degree-two action and identifying every column gives the connection to taobaozhe’s larger matrix. The original MathOverflow page displayed no posted answer at the time of this check. Exact-identifier searches of the public GitHub pull requests and indexed sources found no earlier solution of this particular block-matrix question. This search does not establish priority. [Stelzer and Yong, *RSK as a linear operator*](https://doi.org/10.1007/s00029-026-01191-5) · [MathOverflow question](https://mathoverflow.net/q/511647)
