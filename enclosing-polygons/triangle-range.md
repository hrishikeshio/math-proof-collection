# Which triangle is least likely to contain its smallest enclosing copy?

**Hrishikesh Huilgolkar** · Local research note, 3 December 2026

Choose many independent uniform points in a triangle. Enclose them in the smallest similar copy of that triangle, allowing translations and rotations. Vamshi Jandhyala proved a formula for the limiting probability $p$ that a minimizing copy fits inside the original triangle. His Conjecture 4 asks for the range of $p$ as the triangle varies. [Jandhyala, *Does the smallest enclosing copy fit?*, version 4, Corollary 2 and Conjecture 4](https://doi.org/10.5281/zenodo.24406642)

**Theorem.** The equilateral triangle is the unique minimizer up to similarity. Its probability is $13/48$. The range over nondegenerate triangles is exactly

$$
 \boxed{[13/48,\;25/72).}
$$

Flat isosceles triangles approach the upper endpoint as their largest angle approaches $\pi$. These bounds are about $27.08\%$ and $34.72\%$.

## Simplifying the probability

Let $a,b,c$ be the **squares** of the three side lengths, with $c$ the largest, and put $S=a+b+c$. Define

$$
 H=2(ab+bc+ca)-a^2-b^2-c^2.
$$

Our two expressions for the limiting probability are

$$
 p=
 \begin{cases}
 \displaystyle\frac13-\frac{H^2}{48abcS}, & c\le a+b,\\[7pt]
 \displaystyle\frac{3c^2+a^2+b^2}{6cS}, & c\ge a+b.
 \end{cases}
$$

The first applies to acute and right triangles, the second to obtuse and right triangles. To verify them, Jandhyala's Corollary 2 and its explicit integral evaluation give

$$
 4abcS\,p=\sum_{\rm cyc}\big[F_c(a+b)-F_c(a-b)\big],\qquad
 F_c(t)=
 \begin{cases}
 c^2t^2/2-t^4/12, & |t|\le c,\\
 2c^3|t|/3-c^4/4, & |t|\ge c.
 \end{cases}
$$

Here the cyclic sum changes the subscript along with the variables. For completeness, the underlying integral is $g(\alpha,\beta)=\mathbb E[(1-(\alpha U+\beta V)^2)_+]$ with $U,V$ independent uniform on $[-1,1]$. The even function $F_1$ has second derivative $(1-t^2)_+$. Twice integrating over the rectangle thus gives $g(\alpha,\beta)=[F_1(\alpha+\beta)-F_1(\alpha-\beta)]/(2\alpha\beta)$. Substitution in $2Sp=\sum_{\rm cyc}c\,g(a/c,b/c)$ gives the displayed formula.

When $c\le a+b$, all three pairs obey $|a-b|\le c\le a+b$ cyclically. The cyclic numerator becomes

$$
 \sum_{\rm cyc}\left[\frac23 c^3(a+b)-\frac14c^4
             -\frac12 c^2(a-b)^2+\frac1{12}(a-b)^4\right]
 =\frac43 abcS-\frac1{12}H^2.
$$

The equality follows by expanding the square. When $c\ge a+b$, both arguments for $F_c$ use the quartic branch. Their difference is $2abc^2-2ab(a^2+b^2)/3$. For $F_a$ and $F_b$, both arguments use the absolute-value branch, contributing $4ba^3/3$ and $4ab^3/3$, respectively. Adding proves the second expression. Both expressions agree for a right triangle.

## Acute triangles and the minimum

Write $\Delta$ for area and $R$ for circumradius. Heron's formula and the circumradius formula give

$$
 H=16\Delta^2=\frac{abc}{R^2}.
$$

If $A,B,C$ are the three angles, the sine law gives $(abc)^{1/3}=4R^2(\sin A\sin B\sin C)^{2/3}$. Concavity of $\log\sin$ on $(0,\pi)$ implies $\sin A\sin B\sin C\le(\sqrt3/2)^3$. Consequently

$$
 H\le3(abc)^{2/3},\qquad H^2\le9(abc)^{4/3}\le3abcS,
$$

where the last inequality is arithmetic–geometric mean. Thus $13/48\le p<1/3$ in the first case. Equality at the lower endpoint holds precisely when the angles are equal. Since $H>0$ for a genuine triangle, its upper bound here is strict.

## Obtuse triangles and the upper endpoint

Let $x=(a+b)/c$ and $t=ab/c^2$. Here $x\le1$. The triangle inequality on the actual lengths is $\sqrt c<\sqrt a+\sqrt b$. Together with arithmetic–geometric mean it gives

$$
 \frac{(1-x)^2}{4}<t\le\frac{x^2}{4},\qquad \frac12<x\le1.
$$

The second expression for $p$ becomes $(3+x^2-2t)/(6(1+x))$, so

$$
 \frac{3+x^2/2}{6(1+x)}
 \le p<
 \frac{5+2x+x^2}{12(1+x)}
 =\frac{1+x}{12}+\frac{1}{3(1+x)}.
$$

The function on the left decreases up to $x=1$ on this interval, giving $p\ge7/24>13/48$. Its derivative has the sign of $x+x^2/2-3$. The function on the right also decreases, since its derivative is $1/12-1/(3(1+x)^2)\le0$. Its value at $x=1/2$ is $25/72$. Thus every nondegenerate triangle in this case has $p<25/72$.

Finally take two sides of length one and vary the third from $1$ up to $2$, excluding $2$. The initial triangle is equilateral. As the third side tends to $2$, $x\to1/2$ and $t\to1/16$, giving $p\to25/72$. The two formulas for $p$ agree at their join and are continuous on this family. The intermediate value theorem supplies every value between the two endpoints. This proves the stated range and the unique minimum.
