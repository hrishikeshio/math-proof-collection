# When two mixtures of random shares can look identical

Hrishikesh Huilgolkar · Local research draft

Nguyen and Gupta's Remark 25 asks whether few-component identifiability for ordinary Dirichlet mixtures extends to generalized Dirichlet and Beta–Liouville mixtures, and asks for identifiable subclasses. Two components on each side already suffice for failure in both families. There are also structured subclasses identifiable even for a continuously varying choice of parameters. [Nguyen and Gupta, Remark 25](https://arxiv.org/html/2603.21914v1#S5)

## Two different recipes for the same density

Let \(B_{p,q}\) denote the beta probability law of shapes \(p,q>0\). On \((0,1)\) one has
\[
 \tfrac35 B_{2,1}+\tfrac25 B_{1,3}
        =\tfrac35 B_{1,2}+\tfrac25 B_{3,1}.
\]
To check it, cancel the common density factor \(6/5\). The remaining equality is \(x+(1-x)^2=(1-x)+x^2\). All four component laws are distinct.

* In a generalized Dirichlet vector, the fractions of the remaining total taken at successive steps are independent beta variables. This follows directly by applying the triangular change of variables \(u_j=x_j/(1-\sum_{k<j}x_k)\) to the density in Nguyen and Gupta. Use the displayed identity for the first fraction and give every subsequent fraction exactly the same law in all four components. The resulting equality survives the invertible change back to shares and works for every number \(J\ge2\) of categories.
* For Beta–Liouville, write \(r=\sum_{j<J}x_j\) and \(v_j=x_j/r\). Its density factors into a beta law on \(r\) and an independent Dirichlet law on \(v\), by the Jacobian \(r^{J-2}\). Vary the radius law according to the displayed identity and hold the angular law fixed. This also yields two different two-component mixtures for the inverted Beta–Liouville model with any common scale \(\lambda>0\), using \(y_j=\lambda x_j/(1-r)\).

For a single generalized Dirichlet component, each pair of beta shapes is determined by its stick fraction's mean and variance. For a single Beta–Liouville component with \(J\ge3\), the radius and angular parameters are similarly determined by their respective observed laws. Thus two is the exact first failing component count in those settings. For \(J=2\) the angular vector has one entry identically equal to one, so its nominal parameter is redundant even for one Beta–Liouville component. Earlier work already established nonidentifiability of unrestricted beta and Dirichlet mixtures and its transfer to these larger models. The two-against-two comparison specifically addresses the small-component question. [Nguyen and Gupta, Propositions 20, 23 and 24](https://arxiv.org/html/2603.21914v1#S5)

## Arbitrary mixing on a fixed affine slice

Let \(d\ge2\). If a probability measure on Dirichlet shapes \(\alpha\in(0,\infty)^d\) is supported on any **known affine hyperplane** \(H=\{\alpha:n\cdot\alpha=c\}\), \(n\ne0\), then the resulting mixture law uniquely determines that entire measure. It may have infinitely many atoms, or none, and its support can be unbounded.

Choose \(\alpha_0\in H\), an orthonormal basis matrix \(B\) for \(n^\perp\), and write \(\alpha=\alpha_0+B\theta\). Put \(w(\alpha)=\Gamma(\sum\alpha_i)/\prod\Gamma(\alpha_i)\). Dividing the mixture density by \(x^{\alpha_0-\mathbf1}\) expresses it as the Laplace transform
\[
          M(t)=\int e^{\theta\cdot t}w(\alpha)\,dG(\alpha),
          \qquad t=B^\mathsf{T}\log x .
\]
The derivative of the map from the open simplex to \(t\)-space is nonsingular whenever \(n\cdot x\ne0\). Indeed a vector in its kernel must have components \(dx_i=k n_ix_i\), while tangency to the simplex imposes \(\sum dx_i=0\). There is a simplex point with \(n\cdot x\ne0\), since \(n\ne0\). The map is a diffeomorphism between neighborhoods of that point and its image.

If two mixing laws have the same density almost everywhere, the two positive transforms are finite and equal almost everywhere on a ball in that image. Each is finite throughout a smaller ball: take vertices from the common full-measure set whose convex hull contains that smaller ball, and apply Hölder's inequality. Both transforms are continuous in the interior of this hull by exponential domination at the vertices. They agree there. At a common interior point \(t_0\), the tilted measures \(e^{\theta\cdot t_0}w(\alpha)\,dG\) are finite and have identical moment-generating functions on a neighborhood of zero. Uniqueness of the moment-generating function gives equality of the tilted measures, and division by the positive weight recovers the original laws.

For Did's model with known \(b_i\), the slice is \(\sum\alpha_i/b_i=1\). Here one can even recover an arbitrary parent law \(G_U\) from a *global* transform. Given \(t_i=b_i\log x_i-b_d\log x_d\) for \(i<d\), solve uniquely for \(x_d\in(0,1)\) from
\[
      x_d+\sum_{i<d} e^{t_i/b_i}x_d^{b_d/b_i}=1.
\]
Then the density times \((\prod x_i)/x_d^{b_d}\) is the Laplace transform of \(w(b\cdot U)dG_U\) at \(t\), where \(b\cdot U\) denotes coordinatewise multiplication. The transform is known for every real \(t\). [Original two-stage question](https://mathoverflow.net/questions/55147/on-random-dirichlet-distributions)

For several observed, conditionally independent Dirichlet blocks, fix a known affine slice in each block. Their joint mixing law is identifiable by exactly the same argument on the product of the local charts, permitting arbitrary dependence of their parameters. Examples include generalized Dirichlet with known total shape at each beta stick and Beta–Liouville with known angular and radial total shapes. This is a Laplace-transform argument for an exponential family with sufficiently many observable statistics. Nguyen and Gupta prove the finite-mixture result for fixed total. Le, Bariletto, Rinaldo and Ho give a general criterion for compact exponential families in their Proposition 5. [Nguyen and Gupta, Section 3](https://arxiv.org/html/2603.21914v1#S3) · [Le et al., Section 5.2](https://arxiv.org/html/2608.08597v1#S5.SS2)
