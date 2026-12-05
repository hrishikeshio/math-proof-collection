# The exact limiting distribution of a Pólya urn with a two-step delay

Hrishikesh Huilgolkar · Local research draft

An elementary second proof gives the joint density with any number of colors and permits arbitrary positive initial masses. [Multicolor proof](multicolor-density.md)

An urn starts with \(a\) red balls and \(g\) green balls, both positive integers. After each draw, return the ball and schedule an additional ball of its color. The new ball from draw \(i\) enters before draw \(i+2\). Thus the first two draws use the original urn. Matjaž Krnc asked about the effect of delayed reinforcement. The answer posted to the original question reported simulations for this example, including a variance near \(0.06606\) when \(a=g=1\). [Original question and numerical results](https://mathoverflow.net/questions/347210/)

Write \(b=a+g\) and \(p=a/b\). The limiting red fraction \(Z\) has density
\[
 f_{a,g}(x)=\frac{ag\,\Gamma(b)}{b}\,
 \frac{x^{a-1-x}(1-x)^{g-2+x}}{\Gamma(a+1-x)\Gamma(g+x)},
 \qquad 0<x<1.
\]
The endpoints have zero probability. When the urn starts with one ball of each color, this becomes
\[
 f_{1,1}(x)=\frac{\sin(\pi x)}{2\pi x(1-x)^2}
              \left(\frac{1-x}{x}\right)^x .
\]
The density equals \(4/\pi\) at the midpoint and tends to \(1/2\) at each end. The exact variance is \(1/4-1/(2e)\).

## From the finite urn to a transform

Let \(X_n\) indicate a red draw, and let \(S_n=X_1+\cdots+X_n\), with \(S_0=0\). The conditional red probability on draw \(i\) is \((a+S_{(i-2)_+})/(b+(i-2)_+)\). Almost surely \(S_n/n\to Z\), as proved for all constant delays in the [companion note](concentration.md). Define
\[
 A_n(u)=\mathbb E u^{S_n},\qquad B_n(u)=\mathbb E[X_n u^{S_n}]\quad(n\ge1),
 \qquad A_0=1 .
\]
Here \(A_1=1+p(u-1)\). For \(n\ge1\), conditioning and using \(S_{n-1}=S_n-X_n\) gives
\[
 (b+n-1)B_{n+1}=u(aA_n+u A_n'-B_n),
 \qquad A_n-A_{n-1}=(1-1/u)B_n.
\]
Consequently
\[
 (b+n-1)A_{n+1}
 =[b+n-1-u+a(u-1)]A_n+u(u-1)A_n'+u A_{n-1}.
\]
The series \(F(z,u)=\sum_{n\ge0}A_n(u)z^n\) is analytic on \(|z|\max(1,|u|)<1\), since \(0\le S_n\le n\). Summing the recurrence gives
\[
 z(1-z)F_z-zu(u-1)F_u+
 [b-2-z(b-1-u+a(u-1))-uz^2]F
 =(b-2)+z[u-p(u-1)].
\]

Fix \(h<0\), write \(A=1-h+hz\), and take \(u=1/A\) along \(0<z<1\). The characteristic equation is \(u'=-u(u-1)/(1-z)\). After division by \(z(1-z)\), the coefficient of \(F\) along this curve is
\[
 (b-2)/z-1/(1-z)+(1-ah)/A .
\]
Put \(\alpha=1/h-a\). Multiplying by \(z^{b-2}(1-z)A^\alpha\) and subtracting the derivative of \(z^{b-2}A^\alpha\) gives
\[
 \frac{d}{dz}\{z^{b-2}A^\alpha[(1-z)F(z,1/A)-1]\}
 =h(a-p+pz)z^{b-2}A^{\alpha-1}.
\]
The expression in braces vanishes at \(z=0\), including when \(b=2\). Integration gives
\[
 (1-z)F(z,1/A)=1+h z^{2-b}A^{-\alpha}
 \int_0^z (a-p+pt)t^{b-2}(1-h+ht)^{\alpha-1}\,dt .
\]

Let \(E\) be an independent exponential random variable of mean one. The integer \(N_z=\lfloor E/(-\log z)\rfloor\) has probabilities \((1-z)z^n\), and \((1-z)N_z\to E\) almost surely as \(z\uparrow1\). Since \(S_n/n\to Z\) and \(\log(1/A)/(1-z)\to h\), the bounded variable \(A^{-S_{N_z}}\) converges to \(e^{hEZ}\). Taking expectations on the left and limits on the right yields
\[
 G(h):=\mathbb E\frac{1}{1-hZ}
 =1+h\int_0^1 (a-p+pt)t^{b-2}(1-h+ht)^{1/h-a-1}\,dt .
 \tag{1}
\]
In particular, when \(a=g=1\) elementary integration gives
\[
 G(h)=\frac{2-h}{2(1-h)}-\frac{h^2}{2}(1-h)^{1/h-2}.
\]
The first two moment coefficients at zero are \(1/2\) and \(1/2-1/(2e)\), which give the variance quoted above.

## Recovering the density

Set \(\zeta=1/h\), \(q=1-h\), and \(H(\zeta)=\mathbb E[(\zeta-Z)^{-1}]=G(h)/\zeta\). For negative real \(\zeta\), substitution \(y=q+ht\) in (1) gives
\[
 G(h)=1+(a-p)h^{2-b}J_{b-2}+p h^{1-b}J_{b-1},
 \qquad J_m=\int_q^1 (y-q)^m y^{\alpha-1}\,dy ,
 \quad\alpha=\zeta-a .
\]
Expanding the integer power gives
\[
 J_m=\sum_{j=0}^m {m\choose j}(-q)^{m-j}
                      \frac{1-q^{\alpha+j}}{\alpha+j}.
\]
Use continuity at vanishing denominators. The upper endpoint contributes a rational function of \(\zeta\) with real coefficients. The lower endpoint contributes
\[
 -(-1)^m q^{\alpha+m}B(\alpha,m+1),\qquad
 B(\alpha,m+1)=\frac{m!}{\alpha(\alpha+1)\cdots(\alpha+m)} .
\]
The latter identity follows by partial fractions. Combining the lower endpoint terms uses \(a-p=p(b-1)\), \((\alpha+b-1)B(\alpha,b)=(b-1)B(\alpha,b-1)\), and \(\alpha+b-1-q/h=g\). It yields
\[
 H(\zeta)=R(\zeta)+(-1)^{b-1}pg\,\zeta^{b-3}
     (1-1/\zeta)^{\zeta+g-2}B(\zeta-a,b),
 \tag{2}
\]
where \(R\) is a real rational function with possible poles only at integers. For the power take the principal logarithm. The formula extends from negative reals to the upper half-plane by analytic continuation. Indeed, \(1-1/\zeta\) has positive imaginary part whenever \(\zeta\) does, and both sides are analytic through negative nonintegral points.

For \(0<x<1\), the upper boundary value of the logarithm in (2) is \(\log((1-x)/x)+i\pi\). The rational part is real on this interval. Since \(B(x-a,b)\) has sign \((-1)^a\) and \(\sin(\pi(x+g-2))=(-1)^g\sin(\pi x)\), the negative imaginary part divided by \(\pi\) is
\[
 \frac{pg}{\pi}\, x^{b-3}\left(\frac{1-x}{x}\right)^{x+g-2}
               |B(x-a,b)|\sin(\pi x).
\]
Equation (2) has continuous upper boundary values locally uniformly on the interval. Stieltjes inversion therefore identifies the entire measure on the open interval with this density. Substitution of the product formula for \(B\) and Euler's identity \(\Gamma(x)\Gamma(1-x)=\pi/\sin(\pi x)\) gives the asserted gamma formula.

For the endpoint at zero, let \(h=-L\), \(L>0\). Substitution \(y=L(1-t)\) in (1) gives
\[
 G(-L)=1-\int_0^L(a-py/L)(1-y/L)^{b-2}(1+y)^{-a-1-1/L}\,dy .
\]
The integrand, extended by zero, is bounded by \(a(1+y)^{-a-1}\) and converges to this function, whose integral is one. Thus \(G(-L)\to0\). From the definition, the same limit equals \(\Pr(Z=0)\). Interchanging the two colors gives \(\Pr(Z=1)=0\).
