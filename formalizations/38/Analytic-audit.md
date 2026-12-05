# Item 38 analytic dependencies

The finite-size comparison requires a sharp critical occupation estimate, an \(O(n/\log n)\) range bound at every size and sign, and a uniform joint atom bound. The calculations below derive these estimates from the cited renewal and Green results. Their concrete application is still open in Lean.

## Critical occupation and the killing rate

Let \(G\) be the Green kernel for the probability law of skew-spine steps, \(h_+\) and \(h_-\) the critical Boltzmann occupation probabilities, and \(W\) their direct-node loss. Davis gives \(h_+=2p_0G-G*W\), \(\sum W=2p_0\), \(h_-=h_++W\) off zero, \(h_\pm(x)\asymp (|x|^{1/2}\log |x|)^{-1}\) and \(G(x)=\gamma |x|^{-1/2}+O(|x|^{-1})\), where \(\gamma=(4c\sqrt{2\pi})^{-1}\), \(c=\sqrt{1-R^2}/4\) and \(R=3-2\sqrt2\). [Occupation and conservation](https://itsdavis.com/solved-conjectures/results/separable-derangements-asymptotic/proof/) · [Matching occupation bounds](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/) · [Green asymptotic](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/proof/)

With \(s=1-1/\sqrt2\), the direct-node loss expands as \(W=A h_-^2+O(h_-^3)\), \(A=s/(1-s)^3\). Set \(B(x)=\sum_{|e|>x}W(e)\) for a positive integer \(x\). Then \(W(e)=O((|e|\log^2|e|)^{-1})\) for large \(|e|\), and \(B(x)\asymp1/\log x\). Cancellation rewrites \(h_+(x)\) as \(\sum_e W(e)(G(x)-G(x-e))\). The range \(|e|>2x\) gives \(G(x)B(2x)+O(x^{-1/2}\log^{-2}x)\). On \(x/2<|e|\le2x\), use \(W(e)=O(x^{-1}\log^{-2}x)\) and \(\sum_{|j|\le3x}G(j)=O(\sqrt x)\). On \(|e|\le x/2\), evenness pairs the two signs and the Green expansion gives an error \(O(e^2x^{-5/2}+x^{-1})\) per paired site. Here \(\sum_{|e|\le x/2}e^2W(e)=O(x^2/\log^2x)\). Since \(B(x)-B(2x)=O(\log^{-2}x)\), these estimates give \(h_+(x)=G(x)(B(x)+O(\log^{-2}x))\). The same holds for \(h_-\), since \(W(x)/G(x)=O(x^{-1/2}\log^{-2}x)\). [Manuscript calculation](../../derangement-proportions/separable-occupied-range.md#the-probability-that-a-critical-tree-hits-a-distant-diagonal)

Evenness gives \(B(x-1)-B(x)=2W(x)\), and \(B(x-1)/B(x)=1+O(1/(x\log x))\). Consequently

\[
 \frac1{B(x)}-\frac1{B(x-1)}
 =\frac{2W(x)}{B(x)B(x-1)}
 =\frac{2A\gamma^2}{x}\left(1+O(1/\log x)\right).
\]

Summation gives \(B(x)^{-1}=2A\gamma^2\log x+O(\log\log x)\). The leading coefficient of \(h_\pm(x)\) is \(1/(2A\gamma)=c\sqrt\pi/s\), with relative error \(O(\log\log x/\log x)\). Since \(1-a(x)=2A h_-(x)+O(h_-(x)^2)\), the killing coefficient is \(\gamma^{-1}\) with the same relative error. This error yields the opposite corrections \(K L\log L\) in the barriers for \(L^2\). Bounds on \(h_\pm\) up to unspecified multiplicative constants are insufficient for the cancellation in those barriers. [Barrier calculation](../../derangement-proportions/separable-derangement-exponent.md#bounds-of-the-same-order)

## Range bound at one size

In the notation of the range manuscript, \(U_d=E_dD_d\), \(U=\sum_d U_d\), and \(\mathcal V=\sum_dD_d=H(Lz-U)\) with \(H=L/(1-(L^2-1))\). The summed renewal equation gives \(U(R)=L(R)R\) by letting \(z\uparrow R\), using \(\sum_d(LE_d)(Re^{-1/n})=O(\sqrt n/\log n)\). For \(z=Re^{-1/n}\), split the charge difference \(U(R)-U(z)\) at \(|d|=\sqrt n\). Outside this interval use \(\sum_{|d|>\sqrt n}U_d(R)=O(1/\log n)\). Inside use \(r_d=(LE_d)\), \(0\le r_d(R)-r_d(z)\le (LQ)(R)-(LQ)(z)=O(n^{-1/2})\) and \((t^2/(1+t))'\le2t\). Summing \(r_d(R)=O((|d|^{1/2}\log |d|)^{-1})\) on this interval costs \(O(n^{1/4})\). Thus \(\mathcal V(Re^{-1/n})=O(\sqrt n/\log n)\). [Summed identities and radial estimates](../../derangement-proportions/separable-occupied-range.md#the-subcritical-summed-equation)

Write \(u_j=R^j[z^j]U\), \(p_j=R^j[z^j](Lz)\), \(v_j=u_j-p_j\), and \(h_j=R^j[z^j]H\). Nonnegativity and \(1-e^{-j/n}\ge1-e^{-1}\) for \(j>n\) give \(\sum_{j>n}u_j=O(1/\log n)\) directly from the radial charge difference. In the product \(E_dD_d\), at least one factor length in a contribution to size \(n\) is at least \(n/2\). Its scaled coefficient is uniformly \(O(n^{-3/2})\). Sum the smaller factor over all \(d\) and lengths at most \(n\), using \(E_d\le D_d\) coefficientwise and the radial bound for \(\mathcal V\). This gives \(u_n=O(1/(n\log n))\). The square-root expansions give \(h_n=O((n+1)^{-1/2})\), \(h_n-h_{n-1}=O(n^{-3/2})\), and \(p_n=O((n+1)^{-3/2})\). [Product and coefficient estimates](../../derangement-proportions/separable-occupied-range.md#recovering-each-individual-permutation-size)

Since \(\sum v_j=0\), the \(n\)-th scaled coefficient of \(\mathcal V\) equals \(h_n\sum_{j>n}v_j+\sum_{j\le n}(h_n-h_{n-j})v_j\). The first term has bound \(O(n^{-1/2}/\log n)\) by the tails of \(u_j,p_j\). For \(j\le n/2\), the absolute contribution to the second term is \(O(n^{-3/2}\sum_{j\le n/2} j|v_j|)=O(n^{-1/2}/\log n)\). For \(j>n/2\), use \(|v_j|=O(1/(n\log n))\) and sum \(O((n-j+1)^{-1/2})\). Dividing by the scaled class size \(\asymp n^{-3/2}\) proves the required mean range bound. Each sign has half the objects at every \(n\ge2\), so its conditional mean is at most twice the unconditional mean. This argument uses no Tauberian theorem.

## Joint atoms and remaining Lean work

The opposite binary skew levels in a late segment provide two independent sums of at least a fixed fraction of its skew steps, except on an exponentially small event. Recover both sums from their sum and difference. Each has maximum atom \(O(H^{-2})\), by Fourier inversion and the square-root loss in the modulus of the size characteristic function \(Q(Re^{it})/s\) at zero, with strict modulus loss away from zero. Together these give \(O(H^{-4})\) for the joint atom. The range bound supplies the conditional residual-hit estimate. [Joint atom proof](../../derangement-proportions/separable-moving-diagonals.md#a-common-initial-tree-at-all-nearby-sizes) · [Two-stage comparison](../../derangement-proportions/separable-derangement-constant.md#uniform-finite-size-comparison-on-the-scale-of-survival)

The concrete uniform occupation upper bound and Fourier estimates remain machine-checking dependencies. The former controls the charge convolution and gives the leading killing coefficient. The latter control both the survival endpoint and the uniform residual bound conditional on an early record. The exact finite tree counts alone do not establish either estimate. The transfer and survival Lean files take their relevant estimates as hypotheses.
