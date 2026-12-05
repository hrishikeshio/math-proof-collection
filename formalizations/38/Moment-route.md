# Distant diagonal occupation from four point moments

Hrishikesh Huilgolkar, with AI assistance.

The argument uses the normalized critical law on fitting trees. Write \(R=3-2\sqrt2\), \(s=1-1/\sqrt2\), \(p_0=R/s\), \(c=\sqrt{1-R^2}/4\), \(A=s/(1-s)^3\) and \(\gamma=(4c\sqrt{2\pi})^{-1}\). Let \(Y_\pm(x)\) count the points on displacement \(x\) in a tree of prescribed root sign. Let \(M_r^\pm(x)=\mathbb E[Y_\pm(x)^r]\), \(r\ge1\). These are raw moments at large displacement under a critical Boltzmann law. They differ from moments at a fixed displacement under a finite-size uniform law.

## Point counts and occupation

At a direct root, the point count is the sum of the children's counts at the same displacement. At a skew root, at most one child can meet a fixed global displacement. The two binary identities and the disjointness of the skew child counts are checked in [SchroederOccupationMoments.lean](SchroederOccupationMoments.lean). For a nonnegative integer random variable \(Y\) and a scale \(m>0\), put \(z=Y/m\). Pointwise,

\[
1_{\{Y>0\}}\ge 1-(1-z+z^2/6)^2
=2z-\tfrac43 z^2+\tfrac13 z^3-\tfrac1{36}z^4.
\]

If the four normalized moment constants are \(C,2C,6C,24C\), this combination has constant \(2C/3\). The checked theorem `boltzmannOccupation_eventually_ge_two_thirds` makes this implication for the actual tree probabilities. The exact direct-level kill is \(1-a(x)=2-(1-s+s h_-(x))^{-2}\), where \(h_-(x)=\Pr(Y_-(x)>0)\). Its derivative in \(h_-\) at zero is \(2A\). [SchroederKillingFromOccupation.lean](SchroederKillingFromOccupation.lean)

## Leading moments without an occupation estimate

Let \(P\) denote convolution by the skew-step law and \(G=\sum_{j\ge0}P^j\) its Green kernel. The first moment satisfies \(M_1^+=2p_0G\), \(M_1^-=2p_0G-p_0 1_{\{0\}}\). To obtain higher raw moments without a boundary condition, interpret the \(r\)-th power as ordered \(r\)-tuples of points, allowing repetitions. Tuples consisting of one point contribute the first moment. Every remaining tuple has a unique last common ancestor. Its chosen points occupy at least two children of that ancestor, so that ancestor is direct. The marked path to it has the ordinary size-biased root weights. Summing over its depth yields the exact expansion

\[
 M_r^+=M_1^+ +G*D_r,\qquad
 M_r^-=M_1^- +(G-1_{\{0\}})*D_r.
\]

Here \(D_r(x)\) counts the tuples split across different children at the marked direct ancestor. The exact expansion over the number of chosen children is

\[
 D_r(x)=r!\sum_{q=2}^r \frac{s^{q-1}}{(1-s)^{q+1}}
 \sum_{\substack{i_1+\cdots+i_q=r\\i_1,\dots,i_q\ge1}}
 \prod_{j=1}^q \frac{M_{i_j}^-(x)}{i_j!}.
\]

For arity \(k\), choose the \(q\) children in their original order and assign coordinate subsets of sizes \(i_j\) to them. This gives \(\binom{k}{q}r!/\prod_j i_j!\) choices. Conditional on the arity, children are independent fitting trees of the opposite sign. Summing over the arity uses \(\sum_{k\ge q}\binom{k}{q}s^{k-1}=s^{q-1}/(1-s)^{q+1}\), from the geometric series differentiated \(q\) times. The two-child coefficient is \(A\). The expansion follows by summing over finite marked trees and uses Tonelli's theorem.

Given the precise Green asymptotic \(G(x)\sim\gamma |x|^{-1/2}\), a nonnegative even function \(F(x)\sim a|x|^{-1}(\log|x|)^p\), \(p\ge0\), satisfies

\[
 (G*F)(x)\sim \frac{2\gamma a}{p+1}|x|^{-1/2}(\log|x|)^{p+1}.
\]

For \(|e|\le\epsilon |x|\), sandwich \(G(x-e)/(\gamma |x|^{-1/2})\) between \(1+O(\epsilon)+o(1)\) and \(1-O(\epsilon)-o(1)\). The partial sum of \(F\) over this region is asymptotic to \(2a(\log|x|)^{p+1}/(p+1)\). On \(\epsilon |x|<|e|\le2|x|\), use \(F(e)=O_\epsilon(|x|^{-1}(\log|x|)^p)\) and \(\sum_{|i|\le3|x|}G(i)=O(\sqrt{|x|})\). Outside \(2|x|\), use \(G(x-e)=O(|e|^{-1/2})\) and sum the resulting \(|e|^{-3/2}(\log|e|)^p\) tail. Both error regions are smaller by a factor of \(\log|x|\) for fixed \(\epsilon>0\). Finally take \(\epsilon\downarrow0\). The same split bounds \(G*F=O(|x|^{-1/2})\) if \(F=O((1+|x|)^{-3/2}(\log(2+|x|))^p)\).

Inducting on the positive moment order now gives \(M_r^\pm(x)\sim C_r|x|^{-1/2}(\log|x|)^{r-1}\), where

\[
C_1=2p_0\gamma,\qquad
C_r=\frac{2A\gamma}{r-1}\sum_{i=1}^{r-1}\binom ri C_iC_{r-i}
=r!C_1(2A\gamma C_1)^{r-1}.
\]

The products from at least three occupied children are integrable in the convolution variable and give only \(O(|x|^{-1/2})\). With \(z=Y_-(x)/[(2A\gamma C_1)\log|x|]\) the four normalized moment constants are \(r!/(2A\gamma)\), now at the common scale \((\sqrt{|x|}\log|x|)^{-1}\). The resulting occupation coefficient is at least \((2/3)/(2A\gamma)\), and the killing coefficient is at least \((2/3)\gamma^{-1}\). Cauchy–Schwarz alone gives only \((1/2)\gamma^{-1}\) for the killing coefficient, which equals the drift coefficient at logarithmic power one in the sharp drift computation. [Davis, displacement and first two moments](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/proof/)

Writing \(b=\sqrt{2/\pi}\,c\) for the one-sided skew-step coefficient, the four-moment lower bound for killing is \(8\pi b/3\). The upper drift estimate based on concavity of the radial log barrier has coefficient at most \(8\beta b\). Hence \(1<\beta<\pi/3\) leaves a strict margin, with \(\beta=1.01\) in the checked proof. This route only needs a leading Green constant and the first four leading moment constants.

## The Green constant

The exact reciprocal Fourier formula for the actual offset law is checked in [SchroederGreenFourier.lean](SchroederGreenFourier.lean). With positive \(t=u^2\), the characteristic denominator has a one-sided analytic continuation in \(u\). Its derivative at zero is \(4c\). There is therefore an analytic remainder in \(u\) after subtracting the damped singularity \((4c)^{-1}|t|^{-1/2}e^{-|t|}\) from the reciprocal. Evenness gives the corresponding remainder at negative angles. Its derivative in \(t\) is \(O(|t|^{-1/2})\) near zero, which is integrable. Integration by parts gives \(O(|x|^{-1})\) for the remainder coefficient and for the model's exterior tail beyond \(\pi\). The model transforms exactly by substituting \(t=v^2\) and using the complex Gaussian integral with parameter \(1+i x\). The theorem `actualSkewGreen_scale_tendsto` gives the leading coefficient \(\gamma\) for the actual walk. [Davis, Green multiplier asymptotic](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/proof/#2-displacement-and-the-spine-green-function) [SchroederGreenSharp.lean](SchroederGreenSharp.lean)

Lean verifies the four actual moment estimates and their normalization. Substituting them in the killing bound and the finite-permutation comparison proves that $q_n\log n$ tends to zero. This rules out both positive limits in Cowan's conjectures. The precise decay rate at the smaller square-log scale remains an additional claim in the manuscript. [Exact split formulas](SchroederSplitConstants.lean) · [Moment induction](SchroederFourMomentConvolution.lean) · [Final theorem](SchroederMomentConstants.lean) · [Verification](Verification-Cowan.txt)
