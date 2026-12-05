# The first failure and the interval of exceptional coin games

Hrishikesh Huilgolkar · Local research draft

Use the strict intersection test \(q_{n,j}<q_{\infty,j}\) from Addona, Wagon and Wilf. For every sufficiently large \(j\), its failures form **one interval of consecutive integers**. Its last integer is \(2j^2+\lfloor5j/2\rfloor+4\). Its first integer is \(\lceil n_c(j)\rceil\), where
\[
       n_c(j)=s_*(j+1)+2+O(1/j),\qquad s_*=1.77902155\ldots .
\]
Here \(n_c\) is a real-analytic function of \(1/j\) after its simple pole is removed. The ceiling applies to the exact real crossing. [Original intersection definition and Theorem 9.13](https://arxiv.org/pdf/1002.1763#page=37) · [Exact last cutoff for every index](eventual-cutoff.md)

Write \(y=q_{\infty,j}/(1-q_{\infty,j})\), \(p=q_{\infty,j}+1/(2n+2j-1)\), \(\rho=\sqrt{q_{\infty,j}(1-p)/(p(1-q_{\infty,j}))}\), and \(m=n+2j-1\). Let \(W=1-\cos v\) for uniform \(v\in[0,\pi]\). By the [moment-ratio test](first-intersection.md), the strict intersection inequality succeeds precisely when
\[
 G(y,\rho)=
 \frac{\mathbb E[(1-W)(1-KW)^m]}{\mathbb E[(1-KW)^m]}-\rho>0,
 \qquad K=\frac{2y\rho}{(\rho+y)^2}.
\]
The test and notation allow real \(n\). At fixed \(y\), increasing \(n\) increases \(\rho\). Its smallest value, attained at \(n=1\), tends to \(1/\sqrt3\) as \(j\to\infty\).

## A simple Bessel root

On compact subintervals of \(0<\rho<1\), \(G\) extends real analytically to \(y=0\). Indeed \(K\) vanishes linearly, while
\[
 x=mK=\frac{\rho[(1+6y-y^2)\rho^2+1-2y+3y^2]}
                   {2(\rho+y)^2(1-\rho^2)}
\]
has a finite analytic limit. The exponent \(m\log(1-KW)=x\log(1-KW)/K\) thus has a removable singularity, uniformly for \(W\in[0,2]\). With \(R=I_1/I_0\) the limiting sign function is
\[
 G(0,\rho)=R(X(\rho))-\rho,\qquad X(\rho)=\frac{1+\rho^2}{2\rho(1-\rho^2)}.
\]
It has exactly one zero \(r\in[1/\sqrt3,1)\). At a zero, the Riccati identity \(R'=1-R/x-R^2\) gives
\[
 \partial_\rho G(0,\rho)
     =-\frac{(1-\rho^2)^2}{2\rho^2(1+\rho^2)}<0.
\]
For the endpoint signs, \(R(\sqrt3)>1/\sqrt3\): in the series for \(\sqrt3 I_1(\sqrt3)-I_0(\sqrt3)\), the first two terms sum to \(5/16\), and the sum of the absolute values of the rest is bounded by \((9/64)/(1-1/12)<5/16\). For \(\rho=4/5\), \(X=205/72\). In the series
\[
 I_1(X)-\rho I_0(X)=\sum_{k\ge0}
   \frac{(X^2/4)^k}{k!^2}\left(\frac{X}{2(k+1)}-\rho\right)
\]
the terms from \(k=1\) onwards are negative and the partial sum through \(k=4\) lies strictly between \(-8/1000\) and \(-7/1000\). These give opposite signs. Since every zero has negative derivative, the first is the unique zero, with \(r=0.76256429\ldots\).

## The constant correction from the first crossing

The implicit function theorem gives an analytic root \(\rho=r(y)\) near \(r(0)=r\). In fact \(r'(0)=0\). To see this, fix \(\rho=r\), let \(V=R'(X)\) and use \(\operatorname{Cov}(W,W^2)=2(1-r)V-R''(X)\) under the tilted law proportional to \(e^{-XW}\). This identity follows by differentiating its variance \(V\) in \(X\). From the formulas for \(x,K\),
\[
 x_y(0,r)=X\left(\frac{6r^2-2}{1+r^2}-\frac2r\right),\qquad K_y(0,r)=2/r.
\]
Differentiate the expectation defining \(G\), using \(m\log(1-KW)=-xW-xKW^2/2+O(K^2)\), to obtain
\[
 G_y(0,r)=
 X\left[-\frac{4(1-r^2)}{1+r^2}V-\frac{R''(X)}r\right]=0 .
\]
The last equality follows by differentiating the Riccati equation at \(R(X)=r\), where \(V=(1-r^2)^2/(1+r^2)\). This gives \(r(y)=r+O(y^2)\).

Writing \(s_*=(3r^2-1)/(1-r^2)\), substitute \(\rho=r(y)\) in the exact expression
\[
 n_c(j)=\frac{(1+y)(\rho^2+y)}{2y(1-\rho^2)}-j+\frac12,
 \qquad j=\frac{(1-y)^2}{4y}.
\]
Expansion gives \(n_c(j)=s_*j+(1+r^2)/(1-r^2)+O(y)=s_*(j+1)+2+O(1/j)\). Locally \(G\) crosses strictly from positive to negative when \(n\) increases through \(n_c(j)\).

## Excluding further changes before the last failure

On any compact interval of \(\rho\)'s from just below \(1/\sqrt3\) to any fixed number less than one, analyticity, the limiting sign and the simple root imply that the first crossing is the only one for all sufficiently small \(y\). It remains to consider a potential sequence of successes with \(j\to\infty\), \(n_c(j)\le n\le n_0(j)-1\) and \(\rho\to1\).

Put \(t=(1-\rho)/y\). If \(t\) is bounded along a subsequence, use the terminal-zero lower moment bound in the [exact last-cutoff argument](eventual-cutoff.md#deriving-the-formula). Its normalized sign polynomial is \(2-t+O(y)\), with derivative \(-1+O(y)\) uniformly on every fixed bounded \(t\)-interval. At \(n=n_0(j)-1\) the sign is strictly negative for large \(j\), and decreasing \(n\) only increases \(t\). Hence every parameter in this bounded range is a failure.

On a subsequence with \(t\to\infty\), write \(q=q_{\infty,j}\) and \(\delta=p-q\). Since \(\rho\to1\),
\[
 \delta/q\to0,\qquad \delta/q^2\sim2t\to\infty.
\]
The [uniform expansion of the exact real win-probability crossing](last-exception.md#an-extra-term-of-the-crossing-expansion) gives, with \(m=n+2j-1\),
\[
 m_*-m=-\frac{1+O(q)}{4q}\delta
        +\left(\frac1{16}+O(q)\right)\frac{\delta^2}{q^3}
        + O\left(\frac{\delta^3}{q^4}\right).
\]
The positive quadratic term dominates both others by the two displayed limits. Thus \(m<m_*\) and the win probability increases, again a failure. These alternatives exclude every proposed intervening success. For smaller \(n\) than the first crossing the parameter stays in the initial compact range, and every \(n\ge n_0(j)\) succeeds by the definition of the exact last cutoff. This proves the interval assertion.
