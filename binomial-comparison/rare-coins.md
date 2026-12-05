# Computing the best game length for two rare coins

Hrishikesh Huilgolkar · Local research draft

Suppose a coin of heads probability \(q\) competes against a stronger coin of probability \(p\), with a tie counted as a loss for the weaker player. Let \(N(q,p)\) be the smaller number of rounds maximizing the weaker player's win probability. Addona, Wagon and Wilf asked for a faster computation near the origin. They tabulated the case \(p=2q\) up to \(q=10^{-100}\) using numerical integration. The following construction gives a convergent expansion on every fixed ray through the origin and a certified finite-sum computation on the tabulated ray. [Original paper, Sections 10–11](https://dlib.si/stream/URN%3ANBN%3ASI%3ADOC-G7RWY3S3/98df0f83-ba44-4636-b73e-6612007e707b/PDF)

Let \(0<a<b\) be fixed, \(q=a\varepsilon,\ p=b\varepsilon\). Write \(k=2\sqrt{ab}\), \(r=\sqrt{a/b}\). There is a real-analytic function \(T\) near zero such that for all sufficiently small positive \(\varepsilon\)
\[
 N(a\varepsilon,b\varepsilon)=\left\lceil \frac{T(\varepsilon)}{\varepsilon}\right\rceil .
\]
Its leading coefficient \(T_0=T(0)>0\) is the unique root
\[
                    \frac{I_1(kT_0)}{I_0(kT_0)}=r ,
\]
where \(I_j(s)=\pi^{-1}\int_0^\pi e^{s\cos v}\cos(jv)\,dv\). Thus one constant determines all the leading digits that stabilize down a ray. For \(a=1,b=2\) it begins \(0.72768903179467598852\), giving the digits in the authors' table.

### Exact crossing and its analytic expansion

Let \(S_m\) be weak heads minus strong heads after \(m\) tosses each, and put \(u=q(1-p)\), \(d=p(1-q)\), \(h=1-u-d\). One more pair changes the strict win probability by \(u\Pr(S_m=0)-d\Pr(S_m=1)=u\{\Pr(S_m=0)-\Pr(S_m=-1)\}\). The second equality follows by swapping \(+1\) and \(-1\) steps. Fourier coefficient extraction from \((h+u z+d/z)^m\), after rescaling \(z\), gives
\[
       \frac{\Pr(S_m=-1)}{\Pr(S_m=0)}
         =\sqrt{\frac du}\ 
           \frac{\int_0^\pi \cos v\,(1+\lambda\cos v)^m\,dv}
                {\int_0^\pi (1+\lambda\cos v)^m\,dv},
       \qquad \lambda=\frac{2\sqrt{ud}}{h}.
\]
For small \(\varepsilon>0\), \(0<\lambda<1\). This ratio extends to all real \(m\ge0\). The weighted mean of \(C=\cos v\) increases strictly with \(m\) because its derivative is the covariance of \(C\) with the strictly increasing function \(\log(1+\lambda C)\). It rises from zero to one by concentration at \(v=0\). The strict win probability therefore increases up to the unique crossing and decreases thereafter. Equality of consecutive values at an integer crossing gives that integer as the smaller maximizing length.

Set \(s=m\varepsilon\). The density used for the weighted mean of \(C\) is proportional to
\[
  \exp\{s L_\varepsilon(C)\},\qquad
  L_\varepsilon(C)=\frac{\log(1+\lambda C)}{\varepsilon}.
\]
The apparent singularity is removable. For all \(C\in[-1,1]\) the power series converges uniformly for complex \(\varepsilon\) in a neighborhood of zero, with
\[
 L_\varepsilon(C)=kC+
     \varepsilon\{k(a+b)C/2-k^2 C^2/2\}+O(\varepsilon^2),\qquad
 \sqrt{u/d}=r(1+(a-b)\varepsilon/2)+O(\varepsilon^2).
\]
Consequently the crossing equation \(E[C]=\sqrt{u/d}\) is analytic in \((s,\varepsilon)\) near \((T_0,0)\). Its derivative in \(s\) there is \(k\operatorname{Var}(C)>0\), where the reference density is proportional to \(\exp(kT_0 C)\). This proves the claimed analyticity and identifies \(T_0\). In particular a single precomputed constant gives the optimal integer to within a bounded additive error on a ray. The first correction is
\[
   T'(0)=-\frac{a+b}{2}T_0
         +\frac{kT_0\,\operatorname{Cov}(C,C^2)}{2\operatorname{Var}(C)}
         +\frac{r(a-b)}{2k\operatorname{Var}(C)} .
\]
Every further coefficient follows by ordinary implicit differentiation.

### Certifying the integer without quadrature

Set \(x=p/(1-p),\,y=q/(1-q),\,z=xy\). The original paper's indicator of the sign of the change in win probability, divided by \(y\), has their exact finite-sum form
\[
      \sum_{j=0}^m A_j\left(1-x\frac{m-j}{j+1}\right),
 \qquad A_0=1,\quad
 \frac{A_{j+1}}{A_j}=z\frac{(m-j)^2}{(j+1)^2}.
\]
For a candidate \(m=T_0/\varepsilon+O(1)\), \(z m^2\) and \(xm\) stay bounded on each ray. Thus \(A_j\le K^j/(j!)^2\) for a fixed \(K\). The bracket increases to one. Once it is nonnegative and the displayed term ratio is at most \(1/2\), all omitted terms together lie between zero and \(2A_{j+1}\). Thus \(O(L/\log(L+2))\) terms suffice for \(L\) digits of absolute accuracy in the normalized indicator. A decision exceptionally close to a tie can require higher accuracy. The convergent crossing expansion provides higher-order candidate estimates if needed.

The accompanying Python program uses the Bessel series only to propose a candidate for \(q=10^{-d},p=2q\). It then uses integers to round every operation outwards in the finite series and verifies opposite strict signs at consecutive lengths. At \(d=5\) it recovers \(72768\). At \(d=100\) it reproduces all 100 digits of the original result with at most 42 terms per sign. At \(d=1000\) it certifies the 1000-digit answer using three sign evaluations with at most 255 terms each. The first 20 digits are \(72768903179467598852\) and the last 20 are \(10256797430100202133\). [Reproduce the full integer](rare_coins.py)
