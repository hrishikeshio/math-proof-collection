# Fixed-card fluctuations at a growing offset

Hrishikesh Huilgolkar · Local mathematical proof · 3 December 2026

Fix \(0<a<b<\infty\). Choose an integer \(m\) uniformly from \([aN,bN]\), then choose a uniform separable permutation of that size. Let \(j_N\) be a deterministic nonzero displacement with \(\log |j_N|/\log N\to\delta\in[0,1]\). The number \(X_{m,j_N}\) of cards on that displacement satisfies
\[
                  \frac{X_{m,j_N}}{\log N}\ \Longrightarrow\ Y_1+Y_2 .
\]
The \(Y_i\) are independent; each equals zero with probability \(\delta\), and otherwise has the exponential distribution of rate \(\pi\). All moments converge. Thus for \(j_N=\lfloor N^{1/2}\rfloor\) the limiting *scaled* count has an atom of mass \(1/4\) at zero. An atom at zero in this limit includes counts that grow more slowly than \(\log N\); it need not be the limit of the probability of an empty diagonal.

**At each deterministic size \(N\)** the same convergence in distribution holds whenever \(j_N=o(N)\) with the stated logarithmic exponent. For example, the limiting mixture for offset \(\lfloor N^{1/2}\rfloor\) applies to a permutation of exactly \(N\) cards. We first establish all moments with a relative window using one common offset. We then remove that averaging for convergence in distribution by coupling the early decomposition trees. For a fixed displacement the companion proof gives convergence of every moment even at deterministic size. [Cowan, marked separable permutations](https://doi.org/10.5281/zenodo.22044188) · [All-order angular estimates and notation](separable-fixed-limit-law.md) · [Davis, critical spine construction, §1](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/proof/)

## A frequency cutoff

Let \(F_{k,j}(z)=\sum_m s_m \mathbb E[(X_{m,j})_k]z^m\) for \(k\ge1\), with \(s_m\) the number of separables. Write \(R=3-2\sqrt2\), \(c=\sqrt{1-R^2}/4\), \(A=R/(2c)\), \(a_k=k!A/\pi^{k-1}\), and \(d_k(v)=k-(k-1)v\). For every fixed \(t>0\),
\[
 \frac{\sqrt N}{(\log N)^k}
   \bigl(F_{k,j_N}(R)-F_{k,j_N}(Re^{-t/N})\bigr)
 \longrightarrow B_{k,\delta}\sqrt t,\qquad
 B_{k,\delta}=\frac{2\sqrt2\,a_k}{\pi}\int_\delta^1 d_k(v)\,dv .
 \tag{1}
\]
To prove this, repeat the angular integration in (7) of the companion note with \(\epsilon=t/N\), retaining the factor \(\cos(j_N\theta)\). It is bounded by one, so the parts below \(\epsilon\) and away from zero remain negligible uniformly in \(j_N\). After \(\theta=\epsilon^v\), the companion bound (5) gives convergence in \(L^1(0,1)\) of the normalized integrand before that factor to \(d_k(v)\), up to the fixed scalar in (1). Thus we can replace it by \(d_k\) even against the varying cosine. At \(v>\delta\) its argument tends to zero. For any \(u<\delta\), the integral of \(d_k(v)\cos(j_N\epsilon^v)\) over \([0,u]\) tends to zero: the phase has monotone derivative of magnitude at least \(|j_N|\epsilon^u\log(1/\epsilon)\to\infty\), and integration by parts applies to the linear \(d_k\). A small interval about \(\delta\) costs its length times a uniform bound. This proves (1), including its endpoint interpretations.

## Transfer to a window of sizes

Consider the positive measures on \((0,\infty)\)
\[
 \mu_N=\frac{\sqrt N}{(\log N)^k}
      \sum_{m\ge1}s_mR^m\mathbb E[(X_{m,j_N})_k]\,\delta_{m/N}.
\]
Equation (1) states that \(\int (1-e^{-ty})\,d\mu_N(y)\to B_{k,\delta}\sqrt t\). Therefore the finite measures \(\nu_N=(1-e^{-y})\mu_N\) have masses converging to \(B_{k,\delta}\) and Laplace transforms converging, for each \(t>0\), to \(B_{k,\delta}(\sqrt{t+1}-\sqrt t)\). These are the masses and transforms of
\[
          \frac{B_{k,\delta}}{2\sqrt\pi}(1-e^{-y})y^{-3/2}\,dy ,
\]
using \(\int_0^\infty (1-e^{-ty})y^{-3/2}\,dy=2\sqrt{\pi t}\). The continuity theorem for Laplace transforms gives weak convergence of the finite measures; if \(B_{k,\delta}=0\), convergence follows from their masses alone. On the compact interval \([a,b]\) one can thus undo the bounded damping factor. Since \(s_mR^m=(c/\sqrt\pi)m^{-3/2}(1+O(m^{-1}))\) uniformly there after rescaling \(m/N\), integration against \(y^{3/2}\) and division by the number of integers in the window yield
\[
 \frac{1}{\#([aN,bN]\cap\mathbb Z)}
 \sum_{m\in[aN,bN]\cap\mathbb Z}\frac{\mathbb E[(X_{m,j_N})_k]}{(\log N)^k}
 \longrightarrow \frac{B_{k,\delta}}{2c}
 =\frac{k!}{\pi^k}\bigl[(1-\delta)^2(k+1)+2\delta(1-\delta)\bigr].
\]
The interval endpoints have zero mass in the limiting measure. For \(k\ge1\) the last expression is the \(k\)-th moment of a mixture with mass \(\delta^2\) at zero, weight \(2\delta(1-\delta)\) on an exponential law of rate \(\pi\), and weight \((1-\delta)^2\) on a gamma law of shape two and rate \(\pi\). This is the law of \(Y_1+Y_2\) described above. The factorial-moment limits imply the same ordinary-moment limits after scaling. The mixture is moment determinate, proving convergence in distribution.

## A common initial tree at all nearby sizes

Use a uniformly chosen root sign and the critical spine law for the unsigned Schröder trees. We recall the finite comparison explicitly. Write \(b_m\) for the unsigned tree count and \(s=S(R)=1-1/\sqrt2\). A finite unmarked Boltzmann side tree \(\tau\) has probability \(R^{|\tau|}/s\). Independently at successive spine levels choose a number \(r\ge2\) and an index \(i\in\{1,\ldots,r\}\), with probability \(s^{r-1}\) for each pair. These probabilities sum to one since \(\sum_{r\ge2}rs^{r-1}=1\). All other children have independent Boltzmann side trees. Thus a specified list of level records, including all side trees, has probability \(R^L\), where \(L\) is the total side size. In a uniform finite tree, follow the largest child at each level, with a fixed tie rule. For the same list, whenever \(L<m/2\) its probability is exactly \(b_{m-L}/b_m\): the remaining tree can be arbitrary, and at every recorded level the chosen child is larger than every side tree. Conditional on this record the remaining unsigned tree is uniform of size \(m-L\). This is the spine comparison of Davis, with the record length now growing. [Davis, §1](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/proof/)

Fix \(0<\eta<1/4\). Use \(2H\) levels with \(H=\lfloor\sqrt N/(\log N)^\eta\rfloor\), so that there are exactly \(H\) levels of each sign. The total size of the side children at one level has tail \(O(u^{-1/2})\). Indeed one Boltzmann size has this tail by \(b_mR^m=O(m^{-3/2})\); conditional on \(r\) a union bound costs only \(O((r-1)^{3/2})\), integrable under the level distribution. Truncation at \(u\) then gives \(\Pr(L>u)\le C H/\sqrt u\), by excluding any side total larger than \(u\) and applying Markov's inequality to their truncated sum. Take \(u=N/(\log N)^\eta\). Under the infinite law \(\Pr(L>u)=o(1)\); uniformly in \(N\le m\le2N\) and \(L\le u\) the finite and infinite probabilities of each record are in ratio
\[
      \frac{b_{m-L}}{R^L b_m}
      =\left(\frac m{m-L}\right)^{3/2}(1+O(1/(m-u)))=1+o(1).
\]
Thus one can couple the finite and infinite lists with error \(o(1)\), uniformly in \(m\), taking \(L\le u\) when they agree. A finite tree too short to supply the list is included in that error. No simultaneous coupling of all integer sizes is needed.

Let \(S_H\) be the net shift of the distinguished subtree from the root after \(2H\) levels. It is the sum, over negative levels, of the total side size on the right minus that on the left. There is a local bound, under the infinite record law,
\[
                    \sup_{l,q}\Pr(L=l,\ S_H=q)\le C/H^4 .
 \tag{2}
\]
Among the \(H\) negative levels the binary levels with spine child on the left and those with spine child on the right each have a fixed positive probability \(s\). Except on an event of probability \(O(e^{-\gamma H})\), there are at least \(c_0H\) of each, by binomial concentration. Condition on all level arities and choices and on all side trees except at these two selected groups. The total sizes \(U,V\) of the two groups are independent sums of at least \(c_0H\) Boltzmann sizes. Each sum has maximal atom at most \(C H^{-2}\): the single-size characteristic function is \(S(Re^{it})/s\), whose modulus is \(1-c_1\sqrt{|t|}+O(|t|)\) at zero with \(c_1>0\), and is bounded strictly below one away from zero. Fourier inversion bounds the atoms by a constant times \(\int_0^\pi e^{-cH\sqrt t}\,dt=O(H^{-2})\). Prescribing \(L,S_H\) prescribes \(U+V\) and \(U-V\), hence both totals separately, proving (2).

When \(L\le u=o(N)\) all leaves in a side subtree at a negative level have absolute displacements at least \(m-O(u)\). At that level the opposite side of their skew shift contains the distinguished child of size at least \(m-L\); the other sibling sizes, previous shifts, and the internal displacement in their own subtree are all bounded by \(O(L)\). Such a leaf cannot lie on \(j_N=o(N)\). At positive levels the shift to every child is exactly the accumulated shift from earlier negative levels. Thus the number \(W_N\) of qualifying leaves in all positive-level side trees depends only on the infinite record, the root sign, and \(j_N\). The same statistic works at each of the sizes \(N\le m\le2N\).

It remains to bound the contribution of the one residual tree. Let \(g_{l,d}^{\pm}\) denote the expected number of cards on \(d\) in a uniform unsigned tree of size \(l\) with the specified root sign. It satisfies \(\sum_dg_{l,d}^{\pm}=l\). The sign at the bottom of the record is determined by the sign at the top. On the good records the expected residual contribution in the finite tree is at most
\[
   2\sum_{0\le l\le u}\sum_q
     \Pr_{\rm spine}(L=l,S_H=q)\,g_{m-l,j_N-q}^{\pm}
    \ \le\ \frac{C}{H^4}\sum_{0\le l\le u}(m-l)
    \ \le\ \frac{C N^2}{H^4}
    =O((\log N)^{4\eta})=o(\log N).
\]
The factor two bounds the finite-to-infinite ratio, and conditioning on either root sign causes no change in (2). Markov's inequality plus the \(o(1)\) discarded probability show, uniformly for \(N\le m\le2N\), that \(X_{m,j_N}/\log N\) and \(W_N/\log N\) can be coupled to differ by \(o_{\Pr}(1)\). Applying this first at uniform random \(m\) in that interval and then at \(m=N\) gives the deterministic-size distributional assertion. The argument bounds the probability of exceptional records and gives no all-order moment estimate for them when the offset grows.
