# Two separated rises in a random permutation

Hrishikesh Huilgolkar · Local research draft

David Bevan, Gi-Sang Cheon and Sergey Kitaev asked how many permutations avoid the pattern \(12\text{–}34\). A forbidden occurrence consists of one adjacent rising pair followed by a disjoint adjacent rising pair, with the four selected values increasing. Write \(p_n\) for the probability of avoidance in a uniformly random permutation of \(n\) distinct values. The count is \(n!p_n\). Their Conjectures 13 and 14 predict respectively the exponential rate and the full form of the asymptotic. [Published paper, §3.2](https://doi.org/10.1016/j.ejc.2024.104117) · [Authors' preprint](https://arxiv.org/abs/2311.08023)

Put \(R=\log 4\), \(a=\pi/\sqrt R\). Then

\[
 \boxed{\displaystyle
 p_n\sim
 \frac{2e^{-3}}{\sqrt{3\pi}}\left(\frac a2\right)^{1/3}
 n^{-5/6} R^{-n}
 \exp\!\left(3\left(\frac a2\right)^{2/3}n^{1/3}\right).}
\]

This proves both conjectures and determines the three constants in Conjecture 14. The proof gives the following exact exponential generating function for the number of avoiders:

\[
 G(z)=\sum_{n\ge0}p_n z^n
 =\exp\!\left(\frac z2+
        \frac z2\int_0^1\frac{dt}{e^{-zt}+e^{-z(1-t)}-1}\right),
 \qquad |z|<R .
\]

The authors' bijection in Proposition 10 gives the same enumeration for their naturally labelled partially ordered sets containing neither a three-element chain nor an induced pair of disjoint two-element chains. Their Proposition 12 gives the earlier lower bound for the exponential rate. A separate [shorter proof](exponential-growth.md) determines the exponential rate without extracting the full asymptotic.

## Keeping just two values from the past

Generate the permutation as the relative order of independent uniform points in \([0,1]\). After reading a valid prefix, let \(y\) be its last value and \(t\) the smallest upper endpoint of a rise seen so far. Use \(t=1\) before the first rise. A further rise is prohibited exactly when \(y>t\): in this case an earlier rise has already ended strictly below the start of the new rise. Such an earlier pair is automatically disjoint from the new one. When \(y=t\), a further rise is allowed. This equality occurs immediately after a new lowest rise top; the two rises then share an entry.

Let \(H(t,y)\) be the ordinary generating series in \(z\) of the probabilities of valid continuations of each length, including the empty one, and let \(h(t)=H(t,t)\). All series converge absolutely for \(|z|<1\) since the coefficients are at most one. The conditioning arguments can initially be read for real \(0<z<1\).

For \(y>t\) only a descent is legal. Conditioning on the next value gives \(H(t,y)=1+z\int_0^yH(t,v)\,dv\). Therefore, writing \(B(t)=1+z\int_0^tH(t,v)\,dv\), we have

\[
 H(t,y)=B(t)e^{z(y-t)}\quad(y>t),\qquad h(t)=B(t)e^{z(1-t)} .
\]

The second identity follows because at \(y=t\) every next value is permitted and keeps the same threshold. Below the threshold the three possibilities are a descent, a new lowest rise top, or a rise across the threshold:

\[
 H(t,y)=1+z\int_0^y H(t,v)\,dv
           +z\int_y^t h(v)\,dv
           +z\int_t^1 H(t,v)\,dv,\qquad y<t .
\]

The limit as \(y\uparrow t\) is \(h(t)\). Differentiating the integrals in \(y\) and solving the linear equation gives

\[
 H(t,y)=e^{z(y-t)}h(t)+z\int_y^t e^{z(y-v)}h(v)\,dv .
\]

All these steps hold equally by absolute continuity of the indefinite integrals. Substitute this expression into \(B(t)\), reversing two finite integrations. With \(d(t,z)=e^{-zt}+e^{-z(1-t)}-1\) this yields the scalar equation

\[
 d(t,z)h(t)=1+z\int_0^t(1-e^{-zv})h(v)\,dv .
\]

At \(t=0\) the left side equals one. The logarithmic derivative of \(d(t,z)h(t)\) in \(t\) is \(z(1-e^{-zt})/d(t,z)\). Initially \(G(z)=h(1)\): a fictitious preceding value \(1\) permits every first draw and creates no rise. Since \(d(1,z)=e^{-z}\), integration gives

\[
 \log G(z)=z+z\int_0^1\frac{1-e^{-zt}}{d(t,z)}\,dt .
\]

Averaging the integrand with its reflection \(t\mapsto1-t\) gives the claimed generating function.

## Its only dominant singularity

The identity

\[
 e^z d(t,z)=1-(e^{zt}-1)(e^{z(1-t)}-1)
\]

shows that the formula extends holomorphically throughout \(|z|<R\) and across every point of \(|z|=R\) except \(z=R\). For \(|z|\le R\), bound each exponential series by the corresponding series at \(|z|\). Their product is bounded by \((e^{|z|/2}-1)^2\le1\); the maximum over \(t\) occurs at \(t=1/2\) since \(e^{|z|t}+e^{|z|(1-t)}\ge2e^{|z|/2}\). Equality requires \(z=R\) by strictness of the triangle inequality for an exponential series off the positive real axis. Compactness gives the local extensions and uniform bounds away from this point.

For real \(z<R\) near \(R\), put \(\xi=R-z\) and \(b=2e^{-z/2}=e^{\xi/2}\). Changing variables first to \(s=z(t-1/2)\), then to \(\tanh(s/2)\), gives

\[
 \log G(z)=\frac z2+
 \frac{2}{\sqrt{b^2-1}}
 \arctan\!\left(\tanh(z/4)\sqrt{\frac{b+1}{b-1}}\right).
\]

To expand uniformly for complex \(z\) near \(R\) inside the disk, use the branch of \(\sqrt{\xi}\) positive on the positive real axis. Replace the arctangent by \(\pi/2\) minus the arctangent of its reciprocal. The latter argument is analytic in \(\sqrt{\xi}\) and small. These identities extend from the real interval by analytic continuation. As \(b^2-1=e^\xi-1\), the singular term is \(\pi/\sqrt{\xi}+O(\sqrt{|\xi|})\). The subtracted linear arctangent term is \(2/[(b+1)\tanh(z/4)]\to3\), and the terms beyond it are \(O(|\xi|)\). Consequently

\[
 \log G(Rw)=a(1-w)^{-1/2}+\log2-3+O(\sqrt{|1-w|}).
\]

## Extracting the coefficient

Take a coefficient circle in \(w=z/R\) of radius \(r=1-\delta\) with \(\delta=(a/(2n))^{2/3}\). In Cauchy's integral put \(w=r e^{i\theta}\). On a fixed small arc around zero,

\[
 |1-w|^2=\delta^2+2r(1-\cos\theta)\ge\delta^2+c\theta^2 .
\]

Thus the real part of \(a(1-w)^{-1/2}\) is at most \(a\delta^{-1/2}\) minus \(c'\delta^{-1/2}\min(\theta^2/\delta^2,1)\). Outside the small arc \(G(Rw)\) stays uniformly bounded by the preceding analyticity argument. These bounds discard \(|\theta|\ge\delta\) with an exponentially small error relative to the central integral. For \(|\theta|\le\delta\) they give an integrable Gaussian upper bound after rescaling \(\theta=\delta^{5/4}v\).

For fixed \(v\), Taylor expansion on that scale gives

\[
 a(1-w)^{-1/2}-in\theta
 =a\delta^{-1/2}
 +i\bigl(ar/(2\delta^{3/2})-n\bigr)\theta
 -3ar^2v^2/8+o(1).
\]

The imaginary linear term tends to zero since its coefficient is \(-n\delta\). Also \(r^{-n}=\exp(n\delta+o(1))\). Dominated convergence now evaluates the Cauchy integral for \(R^n p_n\) as asymptotic to

\[
 2e^{-3}\exp(n\delta+a\delta^{-1/2})
 \frac{\delta^{5/4}}{2\pi}\int_{\mathbb R}e^{-3av^2/8}\,dv .
\]

Substitution of \(\delta\) proves the displayed theorem. In the notation of the original paper the constants are \(A=2e^{-3}(a/2)^{1/3}/\sqrt{3\pi}\), \(\mu=\exp(3(a/2)^{2/3})\), and \(\beta=-5/6\).

## An elementary closed form and a short counting recurrence

There is a useful simplification. Set \(x=e^{z/2}/2\) and \(\theta=\arccos x\) for real \(0\le z<R\). The arctangent argument in the integral evaluation is

\[
 \frac{2\cos\theta-1}{2\cos\theta+1}\cot(\theta/2)=\cot(3\theta/2).
\]

The identity follows from \(\cos(3\theta/2)/\cos(\theta/2)=2\cos\theta-1\) and \(\sin(3\theta/2)/\sin(\theta/2)=2\cos\theta+1\). In this range \(0<\theta\le\pi/3\), fixing the arctangent branch, while \(1/\sqrt{b^2-1}=\cot\theta\). Thus

\[
 G(z)=\exp\!\left(\frac z2+(\pi-3\theta)\cot\theta\right).
\]

For \(L(z)=\log G(z)\), differentiating this formula gives

\[
 (4-e^z)L'(z)=2L(z)+2+e^z-z,\qquad L(0)=0.
\]

Indeed \(\theta'=-\cot\theta/2\) and \((\cot\theta)'=\frac12\cot\theta(1+\cot^2\theta)\). Put \(\ell_n=n![z^n]L(z)\) and \(P_n=n!p_n\). With \(\ell_0=0,\ P_0=1,\ q_0=3,\ q_1=0,\ q_n=1\) for \(n\ge2\), the differential equation and \(G'=L'G\) give

\[
 \begin{aligned}
 3\ell_{n+1}&=2\ell_n+\sum_{j=1}^n\binom nj\ell_{n+1-j}+q_n,\\
 P_{n+1}&=\sum_{j=0}^n\binom nj\ell_{j+1}P_{n-j}.
 \end{aligned}
\]

This takes \(O(n^2)\) arithmetic operations for all counts through size \(n\), generating successive binomial rows additively. Evaluating it with exact rational arithmetic reproduces all 21 values printed in the OEIS entry through \(P_{20}=191998054346198680\). The resulting asymptotic constants are \(1/R=0.7213475204\ldots\), \(A=0.0357060412\ldots\) and \(\mu=37.9266938502\ldots\). [OEIS A113226](https://oeis.org/A113226)

The closed form also rules out any linear differential equation for \(G\) with polynomial coefficients, apart from the zero equation. On the full half-plane \(\operatorname{Re}z<R\) it gives the single-valued holomorphic continuation

\[
 G(z)= e^{z/2}
 \exp\!\left(\frac{x}{\sqrt{1-x^2}}\bigl(3\arcsin x-\pi/2\bigr)\right),
 \qquad x=e^{z/2}/2,\quad |x|<1 ,
\]

using the branches given by the power series at zero in \(x\). This continuation has period \(4\pi i\). As \(G(z)\) diverges on approach to \(R\) from the left, every \(R+4\pi i k\), \(k\in\mathbb Z\), is singular for this same continuation. A solution of a nonzero linear differential equation with polynomial coefficients can have finite-plane singularities only among the finitely many zeros of its leading coefficient.

A prior-work search by paper title, both conjecture numbers, pattern names, and sequence number found the authors' functional equations and numerical predictions. Priority of the exact formula and proof has not been externally established.
