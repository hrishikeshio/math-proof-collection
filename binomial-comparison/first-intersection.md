# The first intersection has no exceptional game lengths

Hrishikesh Huilgolkar · Local research draft

Addona, Wagon and Wilf asked whether \(n_0(1)=1\) in their Theorem 9.13. It does. For every integer \(n\ge1\), at \(q=(1-1/\sqrt2)/2\), \(p=q+1/(2n+1)\), taking \(n+2\) tosses gives the weaker coin a strictly smaller win probability than taking \(n+1\). The proof covers the full real parameter interval by one polynomial with positive coefficients. [Original statement following Corollary 9.15](https://dlib.si/stream/URN%3ANBN%3ASI%3ADOC-G7RWY3S3/98df0f83-ba44-4636-b73e-6612007e707b/PDF#page=31) · [Asymptotic cutoff for general \(j\)](last-exception.md)

Set \(m=n+1,\ \delta=p-q,\ y=q/(1-q)=3-2\sqrt2\), and
\[
 \rho=\sqrt{\frac{q(1-p)}{p(1-q)}},\qquad
 K=\frac{2y\rho}{(\rho+y)^2}.
\]
Since \(1/7<q<1/6\) and \(p\le q+1/3<1/2\), \(\rho^2>1/6>(2/5)^2\). Also \(\rho<1\) and \(0<K<1/2\), since \(\rho>2/5>y\).

As shown by the [one-step Fourier identity](rare-coins.md#exact-crossing-and-its-analytic-expansion), the desired strict inequality holds if
\[
       \frac{I_1}{I_0}<1-\rho,\qquad
 I_j=\int_0^2 x^{j-1/2}(2-x)^{-1/2}(1-Kx)^m\,dx .
\]
Define \(D_j=I_{j+1}/I_j\). All \(D_j\) are between zero and two. Integrating the derivative of \(x^{j+1/2}(2-x)^{1/2}(1-Kx)^{m+1}\) from zero to two gives
\[
 D_j=\frac{2j+1}{(j+1)+(2m+2j+3)K-(m+j+2)K D_{j+1}} .
\]
The right side increases with \(D_{j+1}\) and maps \([0,2]\) into \((0,2)\): its denominator at input two is \(j+1-K>j+1/2\). Starting at \(U_{24}=2\), use the same recurrence backwards down to \(U_0\). Then \(D_0<U_0\). It suffices to verify \(U_0<1-\rho\).

### One polynomial sign

Solving for \(\delta\) in terms of \(\rho\) gives
\[
 \delta=\frac{y(1-\rho^2)}{(1+y)(\rho^2+y)},\qquad
 2m=1+1/\delta=\frac{\rho^2+2y+y^2}{y(1-\rho^2)} .
\]
Substitute \(\rho=N/H,\ N=2+z,\ H=5+z\). As \(z>0\) varies, this covers all \(2/5<\rho<1\). The following three polynomials give a common positive denominator \(V\) and numerators \(B=KV,\ C=mKV\):
\[
   V=(N+yH)^2(H^2-N^2),\qquad B=2yNH(H^2-N^2),\qquad
   C=NH\{N^2+(2y+y^2)H^2\}.
\]
Starting with \(P_{24}=2,\ Q_{24}=1\), form polynomials over \(\mathbb Z[\sqrt2]\) by
\[
 \begin{aligned}
 P_j&=(2j+1)VQ_{j+1},\\
 Q_j&=\{(j+1)V+2C+(2j+3)B\}Q_{j+1}
                       -\{C+(j+2)B\}P_{j+1}\qquad (j=23,\dots,0).
 \end{aligned}
\]
Their ratios are the upper bounds \(U_j\), and every \(Q_j\) is positive on \(z>0\) because all denominators of the original recurrence were positive. The exact coefficient check gives
\[
   S(z)=(H-N)Q_0-H P_0,\qquad [z^k]S>0\ (0\le k\le93),\qquad
                         [z^k]S=0\ (k>93).
\]
The accompanying verifier implements only coefficient addition, multiplication and order in \(\mathbb Z[\sqrt2]\). For coefficients \(a+b\sqrt2\) of opposite signs in their two terms, it compares \(a^2\) with \(2b^2\) as integers. The 24 iterations and 94 signs are independent of \(n\). This proves \(S(z)>0\), hence \(I_1/I_0<U_0<1-\rho\) for every required \(n\). [Exact Python coefficient verification](check_first_intersection.py)
