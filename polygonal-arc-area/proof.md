# The sharp area ratio between a polygonal arc and a circular segment

**Hrishikesh Huilgolkar**  
December 3, 2026

Take two points and join them by a circular arc and by a chain of $n\ge2$ straight segments of the same total length. Close each with the common chord. Call the resulting circular-segment area $A$ and the area of the simple polygon $P$. Dan conjectured the value of the largest possible ratio and supplied a limiting construction. For distinct endpoints and arc length greater than chord length,

$$\frac{P}{A}<\sqrt{1-\frac1{n^2}},\qquad \sup\frac{P}{A}=\sqrt{1-\frac1{n^2}}.$$

The supremum is approached when the chord becomes nearly as long as the arc. This includes minor and major circular segments. [Dan's question and partial answer](https://math.stackexchange.com/questions/4453332/conjecture-about-areas-of-circular-segment-and-polygon-with-equal-perimeter-shar)

## Reducing the polygon to equal chords

Scale the arc length to one, and denote the common chord length by $d\in(0,1)$. Among polygons with a fixed list of side lengths, the area is maximized by their convex cyclic realization. Apply this with the base as the distinguished side. A maximum over chains with at most $n$ edges exists: fix the base in the plane and take the closure of the set of convex vertex lists, allowing repeated vertices. It is bounded, the perimeter and shoelace area are continuous, and a positive-area admissible triangle exists. The limiting list still bounds a convex polygon of positive area. Delete zero-length edges, and, keeping its resulting side lengths, choose its strictly convex cyclic realization. [Kouřimská, Skuppin and Springborn, Theorem 1.5](https://link.springer.com/chapter/10.1007/978-3-662-50447-5_5)

Let $m\le n$ be the number of positive free edges in this maximizer, so $m\ge2$. At each free internal vertex, hold its two neighbors fixed and keep the sum of the two incident lengths constant. The vertex ranges over an ellipse, and the polygon's area changes by the change in the intervening triangle's area. Strict convexity permits small motions in both directions. Thus the altitude is at a local maximum on that side of the ellipse, at the perpendicular bisector of the two neighbors. The incident lengths are equal. Repeating for each pair shows that every free edge has length $1/m$.

Equal chords cut equal angular gaps in the convex cyclic list. No free gap can be a major arc since its size, plus any second free gap of the same chord length, would already be at least $2\pi$. Call the common gap $2t/m$; then $0<t<\pi$. Set $q=1/m$ and write $P_q(d)$ for the area of this equilateral cyclic chain closed by its base. The same formulas at $q=0$, interpreted as limits, describe the circular segment.

## Comparing the two area profiles

Write $2\theta$ for the circular arc's central angle. The chord formulas for the two equal-length arcs are

$$d=\frac{q\sin t}{\sin(qt)}=\frac{\sin\theta}{\theta},\qquad 0<\theta<t<\pi.\tag{1}$$

Each expression decreases from one to zero on its parameter interval. For the first expression this follows from strict decrease of $x\cot x$ on $(0,\pi)$; its derivative has the sign of $\sin x\cos x-x<0$. The strict ordering in (1) follows from $\sin(qt)<qt$ and strict decrease of $\sin\theta/\theta$.

Summing the signed triangle areas from the circumcenter gives

$$4P_q(d)=q\cot(qt)-d^2\cot t,\qquad 4A(d)=\frac1\theta-d^2\cot\theta.$$

Upon differentiation the terms involving $dt$ from the two cotangents cancel because $d^2\csc^2 t=q^2\csc^2(qt)$. The same cancellation holds for the circular segment. Thus

$$P_q'(d)=-\tfrac12 d\cot t,\qquad A'(d)=-\tfrac12 d\cot\theta.\tag{2}$$

Keep $d$ fixed and allow the parameter $q$ to vary continuously in $(0,1/2]$. Equation (1) uniquely defines $t=t(q)$, with $t(0)=\theta$ by continuity. We show that

$$\frac{\cot t(q)}{\sqrt{1-q^2}}\quad\text{is strictly decreasing in }q.\tag{3}$$

Logarithmic differentiation of (1) gives

$$t'(q)=\frac{1/q-t\cot(qt)}{q\cot(qt)-\cot t},$$

whose denominator is positive by the decrease of $x\cot x$. Differentiating the expression in (3), its derivative is negative if and only if $(1-q^2)t'(q)>q\sin t\cos t$. Substitute the formula for $t'(q)$ and multiply by the positive factors $q$ and $\tan(qt)/q$ (here $0<qt<\pi/2$). The resulting inequality is

$$K(t):=(1-q^2\sin^2t)\frac{\tan(qt)}{q}-(1-q^2)t-q^2\sin t\cos t>0.$$

Holding $q$ fixed, $K(0)=0$ and

$$K'(t)=(\cos t\tan(qt)-q\sin t)^2+(1-q^2)\sin^2t\tan^2(qt)>0.$$

This proves (3). In particular $\cot t<\sqrt{1-q^2}\cot\theta$. By (2), $P_q'(d)>\sqrt{1-q^2}\,A'(d)$. Both areas tend to zero as $d\uparrow1$, so integration gives $P_q(d)<\sqrt{1-q^2}\,A(d)$ for every $0<d<1$. The maximizing chain had $m\le n$ positive free edges; consequently $\sqrt{1-m^{-2}}\le\sqrt{1-n^{-2}}$. This proves the upper bound for every admissible polygon.

## Sharpness

Use the cyclic chain with $m=n$ and let $t\downarrow0$. Equation (1) gives $d=1-(1-q^2)t^2/6+O(t^4)$ and $\theta/t\to\sqrt{1-q^2}$. The two areas both vanish. Their derivative ratio from (2) is $\cot t/\cot\theta\to\sqrt{1-q^2}$. L'Hôpital's rule gives the same limit for the area ratio, as conjectured. The classical cyclic-polygon theorem supplies the fixed-side extremizer. The missing upper bound in the original discussion follows from (3).

## Comparing two polygonal arcs

The same calculation shows how much area can be gained by allowing more edges. Let $A_j(d)$ be the largest enclosed area with unit free length, chord $d$, and at most $j$ free edges. For $2\le n<m$,

$$\frac{A_n(d)}{A_m(d)}<\sqrt{\frac{1-n^{-2}}{1-m^{-2}}},\qquad \sup_{0<d<1}\frac{A_n(d)}{A_m(d)}=\sqrt{\frac{1-n^{-2}}{1-m^{-2}}}.$$

Indeed (3) compares the normalized derivatives $P_q'(d)/\sqrt{1-q^2}$ at $q=1/n$ and $q=1/m$. The former is greater by (2); integrating back from the shared zero at $d=1$ reverses the inequality for the normalized areas. In particular the equilateral cyclic profiles increase strictly with the allowed edge count, so the maximizing chain in the compactness argument uses all the available edges and $A_j=P_{1/j}$. The slender-limit calculation above gives the displayed sharp constant.

## The ratio increases throughout the interval

In fact $A_n(d)/A_m(d)$ is strictly increasing in $d$, including $m=\infty$ with $A_\infty=A$. To see this, compare two parameters $0\le b<q\le1/2$ at the same $d$, writing $t_b=t(b)$, $t_q=t(q)$. Formula (2) gives the sign of $(P_q/P_b)'$ as the sign of $P_q\cot t_b-P_b\cot t_q$. Inserting the area formulas cancels the $d^2$ terms. Using $q\cot(qt_q)=d\cos(qt_q)/\sin t_q$, the sign becomes the sign of

$$\frac{\cos t_b}{\cos(bt_b)}-\frac{\cos t_q}{\cos(qt_q)}.$$

For fixed $d$, both $t(q)$ and $qt(q)$ strictly increase with $q$, by the formula for $t'(q)$ and $u\cot u<1$ for $0<u<\pi/2$. Once $t(q)\ge\pi/2$ the ratio $\cos t(q)/\cos(qt(q))$ strictly decreases, because the numerator is nonpositive and decreases while the positive denominator decreases. Below $\pi/2$, put $g(x)=-\log(\sin x/x)$ and $h(x)=-\log\cos x$, with $g(0)=h(0)=0$. Then $g(t_q)-g(qt_q)=-\log d$ is a positive constant. The function $h\circ g^{-1}$ is strictly convex: the sine product yields $g(x)=\sum_{k\ge1}c_kx^{2k}$ with $c_k=\zeta(2k)/(k\pi^{2k})>0$, and $h(x)=g(2x)-g(x)$. Thus $h'(x)/g'(x)$ is a weighted average of the strictly increasing numbers $4^k-1$ with weights $2k c_k x^{2k-1}$. This average strictly increases with $x$; cross-multiplying two such averages and pairing the terms with indices $j<k$ gives a sum of positive differences. [Euler's product for sine](https://dlmf.nist.gov/4.22.E1)

As $g(qt_q)$ increases, strict convexity now shows that $h(t_q)-h(qt_q)$ strictly increases, so $\cos t_q/\cos(qt_q)$ strictly decreases here too. The sign above is positive, proving monotonicity across the full range of chords. In particular this proves the endpoint-maximization assertion that Dan identified as the missing step in his partial answer.
