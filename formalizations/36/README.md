# Two-component mixtures of generalized Dirichlet and Beta–Liouville laws

**Hrishikesh Huilgolkar · 5 December 2026.** AI assistance was used to write and check the Lean formalization. This package concerns the few-component part of Nguyen and Gupta’s Remark 25. It supplies counterexamples for each number of categories $J\ge3$ and also for the inverted Beta–Liouville family at any fixed positive scale. [Original question](https://arxiv.org/html/2603.21914v1#S5) · [Public research manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/af3cc586a35b40b81eae784be554934db08aaa43/nested-dirichlet/mixture-identifiability.md)

## The counterexample

Let $B_{a,b}$ be the beta law with positive shapes $a,b$. As Borel probability measures,

$$
\tfrac35 B_{2,1}+\tfrac25 B_{1,3}
=\tfrac35 B_{1,2}+\tfrac25 B_{3,1}.
$$

The mixing distributions have disjoint two-point supports in parameter space. The density identity follows by multiplying $x+(1-x)^2=(1-x)+x^2$ by $6/5$. It is also a consequence of the classical adjacent beta splitting identity. The parameterized version in Lean proves that for every pair $a,b>0$, the left coefficients $a(a+b+1), b(b+1)$ on $B_{a+1,b}, B_{a,b+2}$ give the same sum as the right coefficients $b(a+b+1),a(a+1)$ on $B_{a,b+1}, B_{a+2,b}$. All coefficients are positive with common total $a^2+ab+b^2+a+b$, so dividing by that total gives two probability mixtures. [Simone, Appendix 2, crediting Ahmad and Al-Hussaini](https://doi.org/10.1007/s11749-022-00800-7)

Set $m=J-2$. In each construction the component density is a common positive interior factor times the scalar beta density at an observable coordinate.

| Family | Beta coordinate and common factor | Relation to the source family |
|---|---|---|
| Generalized Dirichlet | First share $r=x_1$, factor $m!/(1-r)^m$ | Take a beta first stick. Split its remainder according to an independent uniform Dirichlet on $J-1$ shares. Its successive fractional sticks have beta shapes $(1,m),(1,m-1),\dots,(1,1)$. Scaling their simplex by $1-r$ multiplies its volume by $(1-r)^m$. |
| Beta–Liouville | $r=\sum_{i<J}x_i$, factor $m!/r^m$ | Take all angular parameters equal to one. Scaling the independent angular simplex by its beta radius gives the stated factor, also obtained by substitution in the paper's normalized density. |
| Inverted Beta–Liouville | $s=\sum_{i<J}y_i$, $r=s/(\lambda+s)$, factor $(m!/r^m)\lambda/(\lambda+s)^{m+2}$ | Invert with $x_i=y_i/(\lambda+s)$. The Jacobian in $m+1$ observed coordinates is $\lambda/(\lambda+s)^{m+2}$. This is the positive-scale density immediately preceding Proposition 24. |

Lean checks equality of the two mixtures at every point of the ambient coordinate space, with zero density off the respective support. It supplies an interior test point with beta coordinate $1/4$ for each family and dimension. There the four densities are pairwise distinct. The formulas are continuous in the interior, so the differences also hold on neighborhoods there. The uniform-split parameter substitutions and coordinate Jacobians above explain the connection between the formalized density definitions and the general models. As a separate theorem about measures, Lean proves that adjoining any common independent random object and applying any common measurable observation preserves the mixed beta law. The affine-hyperplane identifiability theorem and the single-component assertions of the public manuscript are outside this package.

## Verification

For generalized Dirichlet and Beta–Liouville mixtures, `all_sizes_nonidentifiable` proves the answer for every $J\ge3$ using equality of probability measures. The predicate `Identifiable` quantifies over all positive, normalized mixtures with fewer than $J$ distinct parameter vectors. It asks whether equality of their observed laws forces a relabeling that preserves both parameters and weights. The proof gives two mixtures, each with two components and weights $3/5$ and $2/5$. The four component laws are pairwise distinct. Applying the first-coordinate map in the generalized Dirichlet model, or the sum-of-coordinates map in the Beta–Liouville model, recovers the original scalar beta law and proves that distinctness.

[TwoComponentMixtures.lean](TwoComponentMixtures.lean) imports mathlib’s actual normalized beta densities and probability measures. The project pins Lean 4.33.1 and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With Lean’s `elan` tool manager available, open this directory and run:

```sh
lake exe cache get
lake --wfail build
```

The manifest records the transitive revisions. On 5 December 2026, `lake --wfail build` completed with exit code 0. All twelve printed axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`. There is no verified Left to Solve ID for the exact small-mixture question.
