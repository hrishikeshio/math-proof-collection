# The sharp degree condition for Poisson overlap with a uniform labeled tree

Hrishikesh Huilgolkar · Local research draft

Let \(G_n\) be a fixed simple graph on \(n\) vertices, with \(s_n\) edges and maximum degree \(\Delta_n\). Choose a uniformly random labeled spanning tree \(T_n\) of the complete graph \(K_n\). Let \(X_n\) be the number of edges belonging to both graphs and put \(\mu_n=2s_n/n\).

**Answer to Bender and Canfield.** Their Theorem 2 assumes \(\Delta_n=O(n\log\log n/\log n)\). They ask immediately after the theorem whether their degree scale is best possible. Every sublinear maximum degree \(\Delta_n=o(n)\) suffices, even for total-variation convergence to \(\operatorname{Poisson}(\mu_n)\). For every positive linear allowance there are counterexamples. For their original requirement, the exact condition is

\[
   \Delta_n/n\longrightarrow0\quad\text{along every subsequence on which }\mu_n
            \text{ is bounded}. \tag{1}
\]

The original requirement means that for every fixed \(k\ge0\), the difference between \(\Pr(X_n=k)\) and \(e^{-\mu_n}\mu_n^k/k!\) tends to zero. The question is a refinement of Tomescu's bounded-degree theorem. [Bender and Canfield, *Intersections of Randomly Embedded Sparse Graphs are Poisson*, Theorem 2 and the question following it](https://mathweb.ucsd.edu/~ebender/reprints/104.pdf#page=2) · [Journal record](https://doi.org/10.37236/1468)

The Bernoulli decomposition used below was already proved for arbitrary hosts and marked edge sets by R. B. Bapat in 1992, before Bender and Canfield posed their question. Hough, Krishnapur, Peres and Virág explicitly credit Bapat for this spanning-tree result in their treatment of determinantal processes. The degree criterion follows by specializing the classical decomposition. The sources checked did not identify a previous answer stated in Bender and Canfield's degree language. [Bapat, *Mixed discriminants and spanning trees*](https://www.jstor.org/stable/44956214) · [Hough, Krishnapur, Peres and Virág, Theorem 7 and subsequent attribution](https://arxiv.org/pdf/math/0503110#page=5)

## Proof

Give edges of \(G_n\) weight \(z\) and other edges of \(K_n\) weight one. The weighted matrix-tree theorem evaluates the sum of \(z^{|T\cap G_n|}\) over all spanning trees. On the subspace perpendicular to the constant vector, the weighted Laplacian is \(nI+(z-1)L(G_n)\). Dividing its determinant by the value at \(z=1\) gives

\[
      \mathbb E[z^{X_n}]=\prod_{j=1}^{n-1}\left(1+p_j(z-1)\right),
      \qquad p_j=\lambda_j(L(G_n))/n,
\]

where the eigenvalues are taken on that subspace, including any zeros. They are in \([0,n]\) because \(0\preceq L(G_n)\preceq L(K_n)\). Thus \(X_n\) is distributed as a sum of independent Bernoulli variables with parameters \(p_j\). With vertex degrees \(d_v\),

\[
  \sum_j p_j=\mu_n,\qquad V_n:=\sum_j p_j^2
       =\frac{\operatorname{tr} L(G_n)^2}{n^2}
       =\frac{\sum_v d_v^2+2s_n}{n^2}. \tag{2}
\]

The last identity adds the squares of all diagonal and off-diagonal entries. In particular \((\Delta_n/n)^2\le V_n\le \mu_n(\Delta_n+1)/n\).

For any independent Bernoulli sum, the Barbour–Hall total-variation upper bound against its mean-matched Poisson law is at most \(\min(1,\mu_n^{-1})V_n\). Thus \(\Delta_n=o(n)\) gives convergence uniformly over the choice of edge count. On a bounded-mean subsequence it also proves sufficiency of the condition in (1). When \(\mu_n\to\infty\), the variance \(\mu_n-V_n\le\mu_n\) and Chebyshev's inequality give \(\Pr(X_n=k)\to0\) for every fixed \(k\). The Poisson mass at that \(k\) also tends to zero. Applying these two cases to subsequences proves sufficiency of (1) without a mean restriction. [Barbour and Hall, *On the rate of Poisson convergence*](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-the-rate-of-poisson-convergence/CE857B754E93AEEFA388082A313F340D)

Conversely, even the probability of zero detects a violation of (1). Since \(1-p\le e^{-p-p^2/2}\) on \([0,1]\),

\[
     e^{-\mu_n}-\Pr(X_n=0)\ge e^{-\mu_n}(1-e^{-V_n/2}).
\]

On a bounded-mean subsequence with \(\Delta_n/n\ge c>0\), the right-hand side is bounded away from zero. This proves necessity. In fact convergence at \(k=0\) alone is equivalent to the complete fixed-\(k\) assertion.

For an example at any linear maximum-degree scale, take a star with \(d_n\sim\alpha n\) leaves and isolated remaining vertices, for \(0<\alpha\le1\). Its nonzero Laplacian eigenvalues are \(d_n+1\) once and 1 with multiplicity \(d_n-1\). Hence its limiting overlap is the sum of independent \(\operatorname{Bernoulli}(\alpha)\) and \(\operatorname{Poisson}(\alpha)\) variables. Its limiting mean is \(2\alpha\), and the limit differs from \(\operatorname{Poisson}(2\alpha)\) for every positive \(\alpha\).

For completeness, at arbitrary means the matching lower bound of Barbour and Hall is \(\tfrac1{32}\min(1,\mu_n^{-1})V_n\). Thus total-variation convergence itself is equivalent to

\[
     \frac{\sum_v d_v^2+2s_n}{n(n+2s_n)}\longrightarrow0,
\]

using \(V_n/(1+\mu_n)\le\min(1,\mu_n^{-1})V_n\le2V_n/(1+\mu_n)\) and the trivial zero-edge convention. This stronger notion can distinguish dense examples whose pointwise probabilities both escape to infinity. [Barbour–Hall bounds](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-the-rate-of-poisson-convergence/CE857B754E93AEEFA388082A313F340D)
