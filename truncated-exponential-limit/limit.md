# A binomial limit with a truncated exponential

Hrishikesh Huilgolkar · Local research note, 3 December 2026

For $x\ge1$ consider the sum posed on MathOverflow by 12493U28 in March 2025,

$$S(n,x)=\sum_{i=1}^n(-1)^i\binom ni\frac1i
\left(\sum_{m=0}^i\frac{x^{m-i}}{m!}-1\right).$$

Write $\gamma$ for Euler's constant and $E_1(x)=\int_x^\infty e^{-s}\,ds/s$. Then

$$\boxed{\lim_{n\to\infty}S(n,x)=-\gamma-e^x E_1(x).}$$

The convergence is uniform for $x\ge1$. In particular both iterated limits and the unrestricted joint limit as $n,x\to\infty$ equal $-\gamma$. The question suggested zero for the iterated limit with $x$ taken to infinity first. Its comments identify the finite-$n$ replacement of the inner sum by $1/i!$ in that order. The question page displayed no posted answer when checked. [Original question and comments](https://mathoverflow.net/questions/490122/does-lim-limits-n-to-infty-sn-x-exist-for-x-geqslant-1-what-is-its-asy)

## An exponential random variable removes the truncation

Let $T$ have exponential density $e^{-t}$ for $t>0$ and put $X=1+T/x$. The moments $\mathbb E[T^k]=k!$ give

$$\frac{\mathbb E[X^i]}{i!}=\sum_{m=0}^i\frac{x^{m-i}}{m!},
\qquad \frac{\mathbb E[T^i]}{i!}=1.$$

The ordinary Laguerre polynomial is $L_n(t)=\sum_{i=0}^n\binom ni(-t)^i/i!$. Integrating this finite polynomial term by term gives the identity

$$S(n,x)=\mathbb E\int_T^X\frac{L_n(t)-1}{t}\,dt.$$

The integral of $-1/t$ contributes

$$\mathbb E\log T-\mathbb E\log X
=-\gamma-\int_0^\infty\frac{e^{-t}}{x+t}\,dt
=-\gamma-e^xE_1(x),$$

using $\Gamma'(1)=-\gamma$ and integration by parts in $\mathbb E\log(1+T/x)$. For the remaining term, integrate using the signed indicator of the interval from $T$ to $X$. Its expectation is the difference $F_T(t)-F_X(t)$ of the two distribution functions. The result is the Laguerre coefficient

$$S(n,x)+\gamma+e^x E_1(x)
=\int_0^\infty L_n(t)w_x(t)e^{-t}\,dt,\qquad
w_x(t)=\begin{cases}
 (e^t-1)/t,&0<t<1,\\
 (e^{x-(x-1)t}-1)/t,&t\ge1 .
\end{cases}\tag{1}$$

For fixed $n$ the exchange of expectation and integration is absolutely justified. Near zero the probability that the random interval meets $t<1$ is $1-e^{-t}=O(t)$. Above one it is at most $\Pr(T\ge t)+\Pr(X\ge t)$, which decays exponentially. The Laguerre polynomials form an orthonormal sequence for the measure $e^{-t}\,dt$. Since $w_x$ is bounded and belongs to this $L^2$ space, Bessel's inequality gives convergence of its coefficient to zero. [NIST DLMF, Table 18.3.1](https://dlmf.nist.gov/18.3#T1)

In fact the $w_x$ are uniformly bounded for $1\le x<\infty$, and converge pointwise away from $t=1$ as $x\to\infty$. Dominated convergence makes $x\mapsto w_x$ continuous in $L^2$ on the compactified interval $[1,\infty]$, including the limit with $X=1$. Its image is compact. Approximating that image by a finite $\epsilon$-net and using $\|L_n\|_2=1$ proves the asserted uniform convergence. In the other variable, expanding $(x+t)^{-1}$ with its geometric remainder under the exponential integral gives, for each fixed $k\ge1$,

$$\lim_{n\to\infty}S(n,x)
=-\gamma-\sum_{j=0}^{k-1}\frac{(-1)^j j!}{x^{j+1}}
+O_k(x^{-k-1})\qquad(x\to\infty).$$

## The leading finite-size correction

For each fixed finite $x\ge1$ the convergence in $n$ has an oscillatory leading term:

$$S(n,x)=-\gamma-e^xE_1(x)
+x\sqrt{\frac e\pi}\,n^{-5/4}\cos(2\sqrt n-\pi/4)
+O_x(n^{-3/2}). \tag{2}$$

For details let $\langle f,g\rangle=\int_0^\infty f g e^{-t}\,dt$, put $p(t)=te^{-t}$, and use $-(pL_n')'=ne^{-t}L_n$. The function $w=w_x$ is continuous at one and its derivatives satisfy $w'(1-)-w'(1+)=xe$. Integrating twice by parts on the two intervals separated by one gives

$$n\langle L_n,w\rangle=xL_n(1)+\langle L_n,g\rangle,\qquad
g(t)=-tw''(t)-(1-t)w'(t)\quad(t\ne1).$$

The one-sided smooth function $g$ has finite limits at one and $\int_0^\infty p|g'|^2<\infty$, by (1). Integrating the differential equation once against $g$ on both intervals and taking absolute values yields

$$n|\langle L_n,g\rangle|\le
p(1)|g(1+)-g(1-)|\,|L_n'(1)|
+\left(\int_0^\infty p|g'|^2\right)^{1/2}\sqrt n.$$

Here $\int p|L_n'|^2=n$ follows from the same differential equation and orthonormality. Boundary terms at zero and infinity vanish. The fixed-argument Laguerre expansion gives $L_n(1)=\sqrt{e/\pi}\,n^{-1/4}\cos(2\sqrt n-\pi/4)+O(n^{-3/4})$, and also $L_n'(1)=-L_{n-1}^{(1)}(1)=O(n^{1/4})$. Substituting these estimates proves (2). [NIST DLMF, differential equations](https://dlmf.nist.gov/18.8#T1) · [Derivative formula](https://dlmf.nist.gov/18.9#E23) · [Fixed-argument expansion](https://dlmf.nist.gov/18.15#iv)
