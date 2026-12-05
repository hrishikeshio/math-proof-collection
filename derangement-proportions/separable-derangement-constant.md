# An asymptotic equivalent for separable derangements

Hrishikesh Huilgolkar · Local mathematical draft · 3 December 2026

Let \(q_{n,d}\) be the probability that a uniform size-\(n\) separable permutation has no card with displacement \(d\). There is a positive even function \(F\) on the integers, specified by a limiting linear equation below, for which
\[
 q_{n,d} \sim
       \frac{F(d)+(PF)(d)}{2(\log n)^2}
       \qquad (|d|=o(n)).
\tag{1}
\]
This means relative error tending to zero along every such deterministic integer sequence, including \(d=0\). In particular the proportion of derangements has a positive leading constant \(\frac12F(0)(1+1/a(0))\) at scale \(1/\log^2 n\). The constant here is given by an exit problem on the integers; no closed elementary expression is assumed. For \(|d|\to\infty,\ |d|=o(n)\) the right side simplifies to \((\log|d|/\log n)^2\).

Cowan conjectured a positive constant at scale \(1/\log n\). Davis established the critical tree and random walk representations and two-sided bounds with unspecified logarithmic exponents. We use the logarithmic barriers, the finite-size expected number of occupied diagonals, and the local probability bound for a pair of spine sums from the companion proofs. [Cowan, Conjectures 11–12](https://doi.org/10.5281/zenodo.22044502) · [Davis, quantitative bounds](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/) · [Two-sided bounds and barrier estimates](separable-derangement-exponent.md) · [Expected occupied range](separable-occupied-range.md) · [Finite-spine coupling and joint local bound](separable-moving-diagonals.md)

## The constant as a linear boundary problem

Use the exact symmetric random walk transition \(P f(x)=\sum_y\nu(y)f(x+y)\) of the skew spine steps, and \(a(x)\in(0,1)\) for the probability that every side child at a direct spine level misses \(x\). Explicitly,
\[
 \widehat\nu(t)=|1-Q(Re^{it})|^{-2}-1,\qquad
 a(x)=\sum_{k\ge2} k s^{k-1}(1-h_-(x))^{k-1},\quad s=Q(R).
\]
The negative-root critical occupation probability \(h_-\) and the unsigned tree series \(Q\) are as in the companion papers. Put \(T=aP,\ L(x)=\log(2+|x|)\). There is a unique solution
\[
                     F=TF,\qquad F(x)/L(x)^2\longrightarrow1.
\tag{2}
\]
It is strictly positive. To see this, use the barriers from the two-sided bound: \(\phi_\pm=L^2\pm K L\log L\pm C\), with common constants chosen so \(\phi_-\le L^2\le\phi_+\), \(\phi_-\le T\phi_-\), \(T\phi_+\le\phi_+\), and \(\phi_+>0\). Prescribe \(F_M=L^2\) outside \((-M,M)\) and \(F_M=T F_M\) inside. The finite interior matrix has maximum row sum below one, so a unique nonnegative solution is obtained by summing the nonnegative series over first exits. Finite comparison gives \(\phi_-\le F_M\le\phi_+\). Choose a subsequence converging at all integers and use dominated convergence in the transition, since \(\nu(k)=O((1+|k|)^{-3/2})\). This yields a nonnegative \(F\) solving (2) between the barriers; it is positive everywhere because the step distribution is positive at every nonzero integer and \(F\) is positive sufficiently far away. For uniqueness, two solutions differ at infinity by \(o(L^2)\). Given \(\epsilon>0\), their difference in absolute value is at most \(\epsilon\phi_+\) outside a sufficiently large interval, hence everywhere by the finite comparison principle. Let \(\epsilon\) decrease to zero. The full finite approximations converge, and uniqueness gives evenness by reflection. Also \(F\) is bounded below by a positive constant and \(F\asymp 1+L^2\) everywhere.

## Survival in the infinite spine

Fix \(0<\eta<1/4\) and \(H=\lfloor \sqrt n/\log^\eta n\rfloor\). Under the ordinary spine law put \(g_H=T^H{\bf1}\). For \(d=d_n,\ |d|\le n\),
\[
                 g_H(d)\sim\frac{F(d)}{\log^2 n},\qquad
             (P g_H)(d)\sim\frac{(PF)(d)}{\log^2 n}.
\tag{3}
\]
For the first equivalent, \(F(d)=\mathbb E_d[F(S_H)\prod_{j=0}^{H-1}a(S_j)]\), where here \(S_0=d\). Fix \(0<\zeta<1/2\). The event \(|S_H|<n^{1-\zeta}\) has probability \(O(n^{-\zeta}\log^{2\eta}n)\), by the walk's \(O(H^{-2})\) local bound uniformly in \(d\). Both its mass and its contribution weighted by \(F(S_H)=O(\log^2 n)\) are smaller than any fixed negative power of \(\log n\). The event \(|S_H|>n^{1+\zeta}\) has the same negligible property, also for its \(F\)-weighted probability: for \(v\ge n^{1+\zeta}\), \(\Pr_d(|S_H|>v)\le CH/\sqrt v\) by truncation of the absolute step sizes and \(|d|\le n\). Integrate that tail against \(O(\log v/v)\) to bound the truncated log-square moment. Between the two cutoffs \((1-\zeta-o(1))^2\le F(S_H)/\log^2 n\le(1+\zeta+o(1))^2\), by (2). Since the product of \(a\)'s lies in \([0,1]\) and \(F\) is bounded below away from zero, comparison in the identity and then \(\zeta\downarrow0\) give the first equivalent, with uniform relative error. The second follows by the identical argument with an initial free step, using the identity \(PF=PT^HF\), \(H+1\) total steps and the same tail and local bounds. These probabilities correspond respectively to starting with a direct or a skew level.

## Uniform finite-size comparison on the scale of survival

We transfer the two sides of (3) with relative precision. The early part comprises \(2H_0\) levels, \(H_0=\lfloor n^{1/4}\rfloor\), and its total side size is \(L_0\). Its probability of avoiding the direct-level hits is
\[
                  O\!\left(F(d)/\log^2 n\right)
\tag{4}
\]
uniformly in \(d\), for either root sign. Indeed the positive barrier gives \(T^{H_0}\phi_+\le\phi_+\). The end position outside \([-H_0,H_0]\) has \(\phi_+\gg\log^2 n\), and the complementary probability is \(O(1/H_0)\) by the local bound. The starting weight \(\phi_+(d)\) is \(O(F(d))\), also after one initial free step since \(P\phi_+=O(1+L^2)\) by the generator bound. As \(F\) is bounded below away from zero, the \(O(1/H_0)\) term is harmless.

The event \(L_0>n^{3/4}\) has ordinary-spine probability \(O(n^{-1/8})\). Each other early record of side size \(l\) has finite-to-infinite probability ratio
\[
                  \frac{b_{n-l}}{R^l b_n}
                  =1+O(n^{-1/4}),\qquad b_j=[z^j]Q .
\]
Consequently the finite mass outside these usable early records is \(O(n^{-1/8})\), and their probability weights under the two models differ in total variation by \(O(n^{-1/8})=o(F(d)/\log^2 n)\). Given such an early record, the remaining tree is uniform of its size \(m=n-l\). For the remaining \(2(H-H_0)\) levels, couple its finite and infinite records with total variation \(o(1)\) uniformly in \(l\) and the record: restrict their new side total \(\ell\) to \(\ell\le u=n/\log^\eta n\). The ordinary probability of violating this cutoff is \(O(H/\sqrt u)=o(1)\), and for each usable record the finite-to-infinite weight ratio \(b_{m-\ell}/(R^\ell b_m)\) is \(1+o(1)\) uniformly. There are two kinds of relevant errors here: late disagreement, and an excess late side total. Both have conditional probability \(o(1)\) uniformly. They can affect survival only on early histories avoiding the direct-side hits. By (4) their total contribution is \(o(F(d)/\log^2n)\). For every agreeing good history the sum of all side sizes is \(o(n)\). At all skew levels the side children consequently have absolute global displacement \(n-O(n^{3/4}+u)\) or larger, by the size of the continuing subtree. Since \(|d|=o(n)\), none of these side children hits \(d\).

It remains to check the uniformly random subtree below the last retained level. For either of its signs, write \(w_{j,y}\) for the probability of hitting \(y\) at size \(j\); then \(\sum_yw_{j,y}=O(j/\log j)\) by the finite range theorem. Conditional on any good early record of size \(l\) and displacement shift \(s_0\), the independent ordinary late records have joint atoms
\[
 \sup_{\ell,s}\Pr\{\text{late total size}=\ell,\ 
       \text{late shift}=s\}=O((H-H_0)^{-4}).
\]
This is the two-variable concentration bound proved using opposite binary skew steps in the moving-diagonal note. On good late records the finite weights are at most twice those ordinary weights. Thus the conditional residual hitting probability from good late records is at most
\[
  2\sum_{\ell\le u}\sum_s
       \Pr_{\rm spine}(\ell,s)\,w_{n-l-\ell,d-s_0-s}
       \ll H^{-4}\frac{n^2}{\log n}=o(1)
\]
uniformly over every eligible early history and every displacement. We have bounded the late records without requiring that they avoid any target, which is valid for this upper bound. Multiplying by the early safe mass (4) gives \(o(F(d)/\log^2n)\). Combining these comparisons, conditional finite-size avoidance for the two respective root signs equals \(g_H(d)\) and \((P g_H)(d)\) up to \(o(F(d)/\log^2 n)\). Both signs are equiprobable for \(n\ge2\), and \(PF(d)=F(d)/a(d)\). Now (3) proves (1). For diverging \(|d|\), (2) and \(a(d)\to1\) give the stated squared-log ratio.
