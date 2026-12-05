# Strong independent sets in a uniform linear hypercomb are log-concave

Hrishikesh Huilgolkar

Let \(C_{n,\ell}\) be the uniform linear hypercomb of Galvin and Sharpe. Its spine has \(n\ge1\) hyperedges of size \(\ell\). A tooth of size \(\ell\) attaches at each of the \(n-1\) joints between successive spine edges and at one additional vertex at each end. A strong independent set contains at most one vertex per hyperedge. Write \(c_k\) for the number of such sets with \(k\) vertices.

**Theorem.** For every \(\ell\ge3\) and every \(n\ge1\), the polynomial \(C(x)=\sum_k c_kx^k\) has all its zeros in the open sector of angle \(120^\circ\) centered on the negative real axis. In particular \(c_k^2>c_{k-1}c_{k+1}\) for every interior index \(k\). This eliminates the entire possible gap in Galvin and Sharpe's Question 1.10(4), for every spine length. The graph case \(\ell=2\) was already known to have only real zeros. [Galvin and Sharpe, Theorem 1.7, Corollary 1.8, Note 1.9 and Question 1.10](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p093.pdf#page=7)

## A weighted matching polynomial

Set \(s=\ell-1\), \(A=1+sx\), and \(B=1+(s-1)x\). Make a path \(T\) on \(n+2\) vertices. The \(n\) interior path vertices represent the spine hyperedges, and its \(n+1\) edges represent the joints, including the two end joints. The joints of a strong independent set form a matching \(M\) in \(T\). Once these joints have been selected, each unselected joint allows either one of \(s\) private tooth vertices or none. Each interior path vertex missed by \(M\) allows either one of \(s-1\) private spine vertices or none. These choices are independent. Thus
\[
 C(x)= A^{n+1}\sum_{M\text{ matching of }T}
              (x/A)^{|M|}\prod_{v\notin V(M)}d_v,
 \qquad d_v=\begin{cases}B& v\text{ interior},\\1&v\text{ an endpoint}.\end{cases}
\]
Let \(J\) be the adjacency matrix of \(T\). For \(A\ne0\) choose either square root \(w\) of \(x/A\). The matching sum equals
\[
 \det\bigl(\operatorname{diag}(d_v)+i wJ\bigr).
\]
Indeed each nonzero permutation term in the determinant consists of disjoint edge transpositions and fixed points, since the path has no cycles. The sign of a transposition cancels the minus sign in \((iw)^2\).

If \(x\) is a zero and \(A\ne0\), take a unit vector \(v\) in the kernel of this matrix. Multiplication by its conjugate transpose gives
\[
 1+q x+iw r=0,\qquad q=(s-1)\sum_{j\ \mathrm{interior}}|v_j|^2,\qquad r=v^*Jv\in\mathbb R .
\]
Here \(|r|\le2\) by summing \(2|v_jv_{j+1}|\le |v_j|^2+|v_{j+1}|^2\). Consequently, for some real \(q\ge0\) and \(0\le t=r^2\le4\),
\[
 (1+sx)(1+qx)^2+t x=0. \tag{1}
\]
The excluded point \(-1/s\) already lies on the negative real axis.

## A sector bound for the cubic

For all \(s>0,\ q\ge0,\ 0\le t\le3s\), every root of (1) lies strictly inside the stated sector. If \(q=0\), (1) is linear with root \(-1/(s+t)\). Otherwise put
\[
 K=s+2q+t,\quad D=q(2s+q),\quad E=sq^2 .
\]
The cubic is \(1+Kx+Dx^2+Ex^3\). On the upper sector boundary write \(x=R\exp(2\pi i/3)\), \(R>0\). The imaginary part can vanish only at \(R=K/D\). The real part there vanishes only if
\[
 \frac{D}{K^2}+\frac{EK}{D^2}=1. \tag{2}
\]
The left side is convex as a function of \(K>0\). At \(t=0\), both summands are at most \(1/3\), by \((s-q)^2\ge0\). At \(t=3s\), \(K=2(2s+q)\), and their sum is
\[
 \frac{q+8s}{4(2s+q)}<1 .
\]
Convexity excludes (2) throughout the interval. Complex conjugation excludes the lower boundary as well. At \(t=0\) all three roots are negative real. Their continuous motion as \(t\) increases cannot leave the sector, since the degree is fixed, the leading coefficient is constant, and zero is never a root. For the original hypercomb, \(s\ge2\) gives \(4\le3s\).

Every real root produces a linear factor with positive coefficients. Every conjugate pair of roots \(-R e^{\pm i\phi}\), \(|\phi|<\pi/3\), produces a quadratic proportional to \(x^2+2R\cos(\phi)x+R^2\), with strictly log-concave coefficients. Products of positive, strictly log-concave coefficient sequences are again strictly log-concave on the interior of their support. For completeness, extend each such sequence \(u\) by zero outside its interval. Every order-two minor of its Toeplitz matrix \((u_{j-i})\) is nonnegative by the monotonicity of the successive ratios. Its adjacent minors \(u_j^2-u_{j-1}u_{j+1}\) are strictly positive throughout the support, including its ends. Toeplitz matrix multiplication represents convolution. For an adjacent minor at index \(k\) of a convolution \(u*v\), the Cauchy–Binet sum contains a positive product of the two adjacent minors at \(j,k-j\), for any \(j\) with \(u_jv_{k-j}>0\). All other terms are nonnegative. This proves the strict inequalities and hence unimodality.

## Nonuniform spine edges and branching

The same proof works for arbitrary nonnegative private spine weights \(q_v\), replacing \(d_v\) by \(1+q_v x\), and for any positive common tooth weight \(s\ge4/3\). The scalar \(q\) is then \(\sum_v q_v|v_v|^2\), and the cubic bound is uniform in \(q\). In particular, the spine hyperedges may have different sizes.

More generally, take any finite tree \(T\), put one joint on each edge, and at each tree vertex form a hyperedge consisting of its incident joints and its private vertices. Attach a tooth with \(s\) private vertices at every joint. The strong independence polynomial still has the displayed matching sum with prefactor \(A^{|E(T)|}\). The determinant has the same expansion because \(T\) is a tree. The Rayleigh quotient now satisfies \(|r|\le\rho(T)\), the adjacency spectral radius. Thus \(\rho(T)^2\le3s\) suffices for the same sector and log-concavity conclusions, independently of the numbers of private vertices at the tree vertices.

For arbitrary positive real private weights, this condition is sharp for the zero sector. Give every tree vertex the same weight \(q>0\). The diagonal matrix is then \((1+qx)I\). Since a tree is bipartite, its adjacency eigenvalues include both \(r=\rho(T)\) and \(-r\) whenever \(T\) has an edge. Their two determinant factors give \((1+qx)^2+r^2x/A\). Put \(y=qx\) in its numerator and multiply by \(q\) to get \((q+sy)(1+y)^2+r^2y\). As \(q\) decreases to zero its two nonreal roots converge to \(-1\pm ir/\sqrt{s}\). If \(r^2>3s\), both are strictly outside the sector, and so are the corresponding zeros of the weighted matching polynomial for small positive \(q\). This sharpness assertion concerns the locations of the zeros. Log-concavity can hold on a wider range.

### Varying the tooth sizes as well

Give the tooth at each edge \(e\) its own real private weight \(s_e>0\), and let \(W\) be the symmetric adjacency matrix of \(T\) with edge entries \(1/\sqrt{s_e}\). The polynomial has all zeros in the same open sector for **every** choice of nonnegative private vertex weights \(q_v\) if and only if \(\rho(W)\le\sqrt3\). In particular this covers arbitrary nonuniform linear hypercombs with at least two private vertices per tooth. For a path with \(s_e\ge2\), one has \(\rho(W)\le 2/\sqrt2<\sqrt3\).

To prove sufficiency, give each occupied joint activity \(\tau x\) with \(0\le\tau\le1\). In the matching determinant the prefactor becomes \(\prod_e(1+s_e x)\), the diagonal entries are \(1+q_v x\), and the off-diagonal entries on \(e\) are \(i\sqrt{\tau}\sqrt{x/(1+s_e x)}\). Fix \(x=R\exp(2\pi i/3)\), \(R>0\), and set \(L(z)=\operatorname{Re}z+\operatorname{Im}z/\sqrt3\). Then \(L(1)=1\), \(L(x)=0\), and
\[
 \left|L\left(i\sqrt{x/(1+sx)}\right)\right|<\frac{1}{\sqrt{3s}}
 \qquad(s>0). \tag{3}
\]
Indeed, set \(z=sx\) and \(w=\sqrt{z/(1+z)}=P e^{i\phi}\), choosing \(0<\phi<\pi/3\). Since \(z=w^2/(1-w^2)\) and \(L(z)=0\), we have \(P^2=\cos(2\phi)+\sin(2\phi)/\sqrt3\). With \(h=\sqrt3\tan\phi\in(0,3)\),
\[
 3L(iw)^2=P^2(\cos\phi-\sqrt3\sin\phi)^2
          =\frac{3(3-h)(1+h)(1-h)^2}{(3+h^2)^2}<1.
\]
The denominator minus the numerator is \(4h((h-1)^3+4)>0\), proving (3).

If the matrix had a unit kernel vector \(v\), apply \(L\) to the scalar obtained by multiplying on the left by \(v^*\) and on the right by \(v\). The diagonal contributes \(1\), while the absolute value of the edge contribution is strictly less than \(|v|^{\mathsf T}W|v|/\sqrt3\le1\), where \(|v|\) denotes entrywise modulus. If every neighboring coordinate product vanishes, the edge contribution is zero directly. Neither case permits singularity. Complex conjugation treats the other boundary ray. At \(\tau=0\) the polynomial is a product of positive linear factors. For \(0\le\tau\le1\) its degree stays \(|E(T)|+\#\{v:q_v>0\}\). The empty matching already attains this degree, and each occupied joint trades one tooth factor for one power of \(x\), possibly losing additional vertex factors. Positivity prevents leading-term cancellation. Root continuity gives the sector assertion at \(\tau=1\).

For necessity take \(q_v=q>0\) for every tree vertex and put \(x=y/q\). On small disks around \(y=-1\pm i\rho(W)\), the matching determinant converges locally uniformly as \(q\downarrow0\) to \(\det((1+y)I+iW)\), since the edge square roots there can be chosen to tend to \(1/\sqrt{s_e}\). Bipartiteness gives the opposite eigenvalues \(\pm\rho(W)\). If \(\rho(W)>\sqrt3\), both disks can be taken completely outside the sector and away from zero. Continuity of zeros, or Rouché's theorem on their bounding circles, gives zeros there for all sufficiently small positive \(q\). The prefactor is nonzero on these disks.

## Earlier results

The published paper records that the authors withdrew an earlier proof of full log-concavity during refereeing. Its final result gives unimodality outside an interval of order \(\sqrt n\). A September 2026 preprint subsequently reported strict log-concavity for all sufficiently large lengths for each fixed pair of positive weights. The argument here establishes every length for the uniform hypercombs, along with a sector bound and a sufficient condition on branching trees. I found no earlier proof of the all-length hypercomb theorem in the sources checked. [Galvin and Sharpe, Note 1.9](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p093.pdf#page=8) · [Earlier eventual log-concavity theorem](https://aixiv.science/abs/aixiv.260910.000002)

## The divisibility question for the plain hyperpath

Galvin and Sharpe also ask for a direct explanation of the factor \((\ell-1)^2\) in the number of size-\(k\) strong independent sets of a uniform hyperpath, for \(n,k\ge2\). The following argument keeps their spine-edge order and marks the two extremal vertices in opposite directions. [Question immediately following Question 1.10 and their marking construction in Section 2.3](https://academicweb.nd.edu/~dgalvin1/pdf/journal/linear-hyperpaths_J.pdf#page=9)

For each selected vertex, record the interval of spine edges that contain it. These intervals are pairwise disjoint and thus have a unique left-to-right order. Let \(i\) be the **last** edge containing the first selected vertex, and \(j\) the **first** edge containing the last selected vertex. Then \(i<j\). Retain \(i,j\) and all \(k-2\) intermediate selected vertices. The first vertex can be recovered in exactly \(\ell-1\) ways, as any vertex of edge \(i\) except its joint with edge \(i+1\). Its incidence interval ends at \(i\). Independently, the last can be any vertex of edge \(j\) except its joint with edge \(j-1\), again \(\ell-1\) choices. Their incidence intervals stay disjoint from the intervening ones even if \(j=i+1\). Every nonempty fiber therefore has exactly \((\ell-1)^2\) elements.
