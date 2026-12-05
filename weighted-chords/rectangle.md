# A rectangle for which exponentially weighted chord distances are nonmonotone

Hrishikesh Huilgolkar · 3 December 2026 · Local research draft

Pick two points independently and uniformly inside a planar convex body. Extend the segment through them in both directions to the boundary. Give the pair weight \(e^{-cs}\), where \(s\) is the total length added by the two extensions. Let \(\Delta_c\) be the resulting mean distance between the two points. Gro-Tsen asked whether this mean is nonincreasing in \(c\), and proposed that at infinite penalty it becomes the mean distance of two independent uniform boundary points. Iosif Pinelis questioned the proposed boundary distribution and suggested considering thin bodies. [Gro-Tsen's question](https://mathoverflow.net/posts/comments/1328260) · [Pinelis's observation](https://mathoverflow.net/posts/comments/1328274)

**Theorem.** For the rectangle with sides \(1\) and \(1/8\), the function \(c\mapsto\Delta_c\) is neither nonincreasing nor nondecreasing. It starts above \(1/3\), has limit less than \(1/\pi\), and takes values strictly below that limit for all sufficiently large finite \(c\).

Even for a disk of radius \(R\), the proposed boundary mean and the actual limiting mean differ. They are \(4R/\pi\) and \(16R/(3\pi)\), respectively.

## The chord formula

Take any planar convex body \(K\). Write a line as its direction \(\phi\in[0,\pi)\) and its signed perpendicular offset \(h\). Integrate over the lines with positive chord length using \(d\nu=d\phi\,dh\). Write \(L\) for the length of the chord cut out by the line, and define \(M_j=\int L^j\,d\nu\) for \(j=0,1,2\).

For a pair of points with difference of length \(r\), polar coordinates for that difference contribute the factor \(r\,dr\,d\phi\). On a fixed line the first of the two points can vary over a segment of length \(L-r\). Accounting for both orientations gives the same factor of two in numerator and denominator. With \(s=L-r\), it follows that

\[
 \Delta_c=\frac{A_2(c)}{A_1(c)},\qquad
 A_j(c)=\int\int_0^L e^{-cs}s(L-s)^j\,ds\,d\nu.
\]

Let \(W\) have probability density \(w e^{-w}\) on \(w>0\), with mean \(2\). Substitution of \(w=cs\) gives

\[
 c^2 A_j(c)=\int \mathbb E (L-W/c)_+^j\,d\nu
           = M_j-\frac{2j M_{j-1}}{c}+o(c^{-1}),\qquad j=1,2.
\]

For the last equality, fix \(L>0\). The difference quotient \(c[(L-W/c)_+^j-L^j]\) converges to \(-jL^{j-1}W\). Its absolute value is at most \(j\,\operatorname{diam}(K)^{j-1}W\), which is integrable since the set of lines meeting \(K\) has finite \(\nu\)-measure. Taking the quotient of the expansions yields

\[
 \Delta_c=D+\frac{2}{c}\left(\frac{M_0D}{M_1}-2\right)+o(c^{-1}),
 \qquad D=\frac{M_2}{M_1}.
 \tag{1}
\]

For each fixed direction, \(\int L\,dh=\operatorname{area}(K)\) by slicing. Therefore \(M_1=\pi\operatorname{area}(K)\). To obtain a random chord with probability measure \(L\,d\nu/M_1\), pick an interior point uniformly and draw a line through it in an independent uniform direction. Its mean whole chord length is \(D\). In the limit, pairs near the ends of such chords supply the weighted mean.

## The rectangle

Set \(K=[0,1]\times[0,b]\) with \(b=1/8\). At zero penalty the distance is strictly greater almost surely than the horizontal separation. The latter has expectation \(1/3\). Thus \(\Delta_0>1/3\).

In a first-quadrant direction \(\phi\), every chord has length at most \(\min(\sec\phi,b\csc\phi)\). Reflection symmetry gives

\[
 D\le \frac{2}{\pi}\int_0^{\pi/2}\min(\sec\phi,b\csc\phi)\,d\phi
  =\frac{2}{\pi}\{\operatorname{arsinh}(b)+b\,\operatorname{arsinh}(1/b)\}.
\]

The two terms inside the minimum are equal at \(\arctan b\), which gives the displayed integral. Here \(\operatorname{arsinh}(1/8)<1/8\) and \(\operatorname{arsinh}(8)=\log(8+\sqrt{65})<\log 17<3\). Hence \(D<1/\pi<1/3\).

It remains to see which side of \(D\) is approached at large \(c\). The offset range for direction \(\phi\) has length \(|\sin\phi|+b|\cos\phi|\). Integration gives \(M_0=2(1+b)=9/4\), and slicing gives \(M_1=\pi/8\). Consequently

\[
 \frac{M_0D}{M_1}<\frac{18}{\pi^2}<2.
\]

By (1), \(\Delta_c<D\) for all sufficiently large \(c\). A nondecreasing function starting above \(D\) cannot tend to \(D\), and a nonincreasing function that takes a value below \(D\) cannot tend to \(D\). This proves the theorem.

The exact limiting value can also be evaluated. In direction \(\phi\in(0,\pi/2)\), a uniform point can move forward a distance \(t\) without leaving the rectangle with probability \((1-t\cos\phi)_+(1-t\sin\phi/b)_+\). The backward distance has the same law. Integrating twice this survival function from \(0\) to \(d=\min(\sec\phi,b\csc\phi)\) gives the mean chord length \(d-\tfrac13 d^2\min(\cos\phi,\sin\phi/b)\). Splitting the direction integral at \(\arctan b\) and putting \(H=\sqrt{1+b^2}\) gives

\[
 D=\frac{2}{\pi}\left\{\operatorname{arsinh}b+
 b\,\operatorname{arsinh}(1/b)-\frac{H-1}{3b}-\frac{b(H-b)}{3}\right\}.
\]

For \(b=1/8\), this is \(0.2636882960\ldots\), and the coefficient of \(1/c\) in (1) is \(-0.9783547062\ldots\).

## The disk

Rotation invariance permits any fixed direction. At offset \(h\) the chord length is \(2\sqrt{R^2-h^2}\). Its length-weighted mean is

\[
 D=\frac{\int_{-R}^{R}4(R^2-h^2)\,dh}{\int_{-R}^{R}2\sqrt{R^2-h^2}\,dh}
  =\frac{16R}{3\pi}.
\]

Two independent uniform boundary points instead have uniform angular difference \(\alpha\) in \([0,2\pi]\), and their expected distance is the average of \(2R\sin(\alpha/2)\), which is \(4R/\pi\).

The original MathOverflow post asks a separate question about unweighted mean distances in the interior and on the boundary. Kukushkin gives a planar proof of that inequality. Classical connections between invariant chord-length distributions and distances of interior points also appear in the work of Delin Ren. The result here concerns Gro-Tsen's exponential weighting. [Original MathOverflow question](https://mathoverflow.net/questions/509554/) · [Kukushkin's planar theorem](https://arxiv.org/abs/2608.14833) · [Random chord distributions and containment functions](https://doi.org/10.1016/j.aam.2014.05.003)
