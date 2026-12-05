# The degree threshold for overlap with a uniform labelled tree

**Hrishikesh Huilgolkar.** AI assistance was used to develop and check this Lean formalization.

Bender and Canfield count the labelled spanning trees that have exactly $k$ edges in common with a prescribed simple graph. Their Theorem 2 establishes a Poisson approximation assuming the maximum degree is $O(N\log\log N/\log N)$, and they ask immediately afterward whether the assumption is best possible. Every sublinear maximum degree suffices. No fixed positive linear allowance suffices uniformly. [Original question, page 2](https://mathweb.ucsd.edu/~ebender/reprints/104.pdf#page=2) · [Journal record](https://doi.org/10.37236/1468)

## Exact statement

At index $n$, let $G_n$ be a simple graph on $N=n+1$ labelled vertices. Let $s_n$ be its edge count, $\Delta_n$ its maximum degree and $\mu_n=2s_n/N$. Choose a tree uniformly among all simple undirected trees on the same vertices, and write $X_n$ for its number of common edges with $G_n$. Lean proves that the following conditions are equivalent.

1. For each fixed nonnegative integer $k$, the difference between $\Pr(X_n=k)$ and $e^{-\mu_n}\mu_n^k/k!$ tends to zero.
2. For every real $M$ and every $\varepsilon>0$, all sufficiently large $n$ with $\mu_n\le M$ satisfy $\Delta_n/N<\varepsilon$.

Condition 2 only examines subsequences with bounded Poisson mean. The formalization also proves that convergence at $k=0$ alone implies condition 2. There is no upper bound on the number of edges. The main theorems are `CayleyOverlap.undirected_degree_criterion` and `CayleyOverlap.sublinear_maximum_degree`. [Undirected graph statement](BenderCanfield.lean) · [Degree criterion and its converse](CayleyTreeOverlap.lean)

For each positive linear allowance the counterexamples have one star and isolated vertices. Their means are at most two and their error at $k=0$ fails to converge to zero. The source already points out a full star as an obstruction. [Star family](StarSharpness.lean)

## What Lean checks

- Terminating parent maps are in bijection with Mathlib's connected acyclic undirected graphs. Each child contributes one edge, and the marked-child count equals the cardinality of the common edge set. Multilinearity of the determinant then gives the weighted matrix-tree theorem for this representation. [Tree bijection](TreeEncoding.lean) · [Weighted determinant](RootedTreeDeterminant.lean)
- The generating function $P(z)=\mathbb E[z^{X_n}]$ is a product of terms $1+(z-1)p_i$, with $p_i$ the eigenvalues of the graph Laplacian divided by $N$. The normalization also gives Cayley's tree count $N^{N-2}$ for $N\ge2$. The parameters lie in the unit interval, sum to $\mu_n$, and have squared sum $\sum_v(d_v^2+d_v)/N^2$. [Normalized polynomial](MarkedTree.lean) · [Spectrum and degree moments](GraphSpectrum.lean)
- For $0\le z\le1$, the difference between $P(z)$ and $e^{-(1-z)\mu_n}$ is at most $(1-z)(\Delta_n+1)/N$ in absolute value. A real-variable argument extracts each fixed coefficient by bounding the remaining power-series tail at a small positive argument. A separate lower bound for the zero-overlap error supplies necessity. [Product estimate](BernoulliPGF.lean) · [Coefficient lemma](CoefficientLimit.lean) · [Counting probabilities](TreeProbability.lean) · [Zero-overlap bound](ZeroOverlap.lean)

Bapat proved the spanning-tree Bernoulli decomposition for arbitrary host graphs before the question was posed. Hough, Krishnapur, Peres and Virág give the historical attribution after Theorem 7. The formal proof specializes the decomposition to complete hosts and derives the fixed-$k$ criterion directly. The accompanying mathematical manuscript also states a total-variation criterion using the Barbour–Hall inequalities. Total-variation convergence is outside this Lean package's verified scope. [Bapat (1992)](https://www.jstor.org/stable/44956214) · [Hough et al.](https://arxiv.org/pdf/math/0503110#page=5) · [Barbour and Hall](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-the-rate-of-poisson-convergence/CE857B754E93AEEFA388082A313F340D) · [Mathematical manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/main/cayley-tree-overlap/degree-criterion.md)

## Reproduction

The package pins Lean v4.33.1 and records its Mathlib revision in `lake-manifest.json`. From this directory, run

```powershell
lake exe cache get
lake --wfail build
```

In this research workspace, apply the repository's CPU affinity before launching Lake. The local check uses the same pinned Mathlib through a Lake package override. The main theorems' axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

A [single-file version](TreeOverlapCriterion.lean) is also available for the project proof checker. Run `lake env lean -DwarningAsError=true /path/to/TreeOverlapCriterion.lean` in the pinned mathlib environment.
