# Which transformations preserve the von Mises family?

Hrishikesh Huilgolkar

A fixed measurable map of the circle takes every von Mises law to another von Mises law precisely when, up to a set of arclength zero, it is a rotation or a reflection. In particular it preserves the concentration parameter. Igor posed this question on MathOverflow. On the associated Cross Validated post, whuber gave the quantile construction for a single specified law and numerical evidence for the family-wide classification. [Original question](https://mathoverflow.net/questions/173099/what-transformations-preserve-the-von-mises-distribution) · [whuber's answer](https://stats.stackexchange.com/questions/105905/what-transformations-preserve-the-von-mises-distribution)

## The bijective case from three input laws

Write \(x=(\cos u,\sin u)\). The natural parameter is \(\theta=\kappa(\cos\mu,\sin\mu)\). If \(\sigma\) is normalized arclength measure, the density is \(e^{\theta\cdot x}/Z(\theta)\) with \(Z(\theta)=I_0(|\theta|)\). For a Borel bijection \(T\), just three input laws with affinely independent parameters \(\theta_0,\theta_1,\theta_2\) suffice. Write \(\beta_j\) for their output parameters.

Take logarithms of the likelihood ratios relative to the zeroth law. For \(i=1,2\),
\[
 (\theta_i-\theta_0)\cdot T^{-1}(y)
       = c_i+(\beta_i-\beta_0)\cdot y
\]
for almost every \(y\). The two independent rows on the left show \(T^{-1}(y)=v+My\). The law of this last expression has full support on the circle, because the original zeroth law has a positive density. Since the output also has full support and the affine formula is continuous, the affine image of the circle equals the circle. Its convex hull is the unit disk, whose center fixes \(v=0\); then \(|My|=1\) on the circle makes \(M\) orthogonal. Conversely, every orthogonal map takes parameter \(\theta\) to its orthogonal image.

## Arbitrary measurable maps

Let \(X\) be uniform on the circle and set \(Y=T(X)\). Tilting the input by \(e^{\theta\cdot X}\) gives the unnormalized output measure
\[
              \nu_\theta(D)=\mathbb E[e^{\theta\cdot X}{\bf1}_{Y\in D}].
\]
Under the preservation assumption, for \(\theta\ne0\) its density with respect to \(\sigma\) is \(F(\theta,y)=\exp(A(\theta)+B(\theta)\cdot y)\). The functions \(A,B\) are real analytic here. Indeed the normalized output mean is analytic in \(\theta\), and it equals \(\nabla\log Z(B)\), whose derivative is the positive definite covariance of a von Mises vector. The mean uniquely specifies \(B\) by strict convexity, and the inverse function theorem gives the local analytic inverse. Normalization gives \(A=\log Z(\theta)-\log Z(B)\).

Because \(|X|=1\), the Laplacian in the two parameter coordinates satisfies \(\Delta_\theta\nu_\theta=\nu_\theta\). This follows by differentiating the integral for every measurable \(D\). The same identity holds pointwise for \(F\) since the densities and their parameter derivatives are continuous in \(y\). Upon division by \(F\), comparison of the first and second angular harmonics yields
\[
 \Delta B+2(DB)\nabla A=0,\qquad (DB)(DB)^{\mathsf T}=sI,
 \qquad \Delta A+|\nabla A|^2+s=1 .
\]

If \(B\) is nonconstant, some open disk has \(s>0\) and the determinant of \(DB\) has constant sign there. The two rows of \(DB\) have equal length and are perpendicular. They satisfy the Cauchy–Riemann equations or the conjugate Cauchy–Riemann equations, so both components of \(B\) are harmonic there. The first identity gives \(\nabla A=0\) there. Analyticity extends both conclusions to the connected punctured plane. Consequently \(s=1\). Each harmonic component \(B_i\) has \(|\nabla B_i|=1\); taking the Laplacian of the squared norm gives \(2\sum_{j,k}(\partial_{jk}B_i)^2=0\). Thus \(B=O\theta+v\) with \(O\) orthogonal, and \(A\) is constant. The identity \(Z(\theta)=e^A Z(O\theta+v)\) extends by continuity to zero. Both sides have a unique minimum, since \(Z\) is strictly convex and symmetric about the origin. Hence \(v=0\) and \(A=0\).

The unnormalized identity now reads \(\nu_\theta(dy)=e^{\theta\cdot O^{\mathsf T}y}\sigma(dy)\). At zero and in its first derivatives it gives \(Y\sim\sigma\) and \(\mathbb E[X\mid Y]=O^{\mathsf T}Y\). The conditional mean has squared norm one, the same as \(X\), so its mean squared prediction error is zero. Therefore \(Y=OX\) almost surely.

If \(B\) is constant, all the tilted output laws coincide with one fixed law \(\nu\), including the untilted law by continuity. For every measurable \(D\), their normalization gives
\[
 \mathbb E[e^{\theta\cdot X}({\bf1}_{Y\in D}-\nu(D))]=0.
\]
Differentiating at zero gives the same equality for all polynomials in \(X\), which are dense in the continuous functions on the circle. Hence \(Y\) is independent of \(X\). As \(Y=T(X)\), its law would have to be a point mass. Every von Mises law in question has a positive density, ruling this out.

## The equation for one prescribed pair of laws

For any fixed \(\kappa>0\), let \(H_\kappa(u)\) integrate the normalized centered angular density from \(0\) to \(u\), with the lift \(H_\kappa(u+2\pi)=H_\kappa(u)+1\). For any \(c\in\mathbb R/\mathbb Z\) and either sign, the smooth circle bijection defined by
\[
              H_1(T(u))=c\mathbin{\pm} H_\kappa(u)\pmod1
\]
satisfies Igor's displayed differential equation. Conversely, a differentiable circle bijection satisfying that equation has nonzero derivative everywhere, has constant orientation, and integrating gives this formula. Thus the specified transport exists for every concentration, as in whuber's quantile argument. The family-wide result requires a single transformation across the input parameters.

The [spherical classification](spherical-channels.md) treats randomized transformations, different sphere dimensions, and preservation on an open subset of parameters. The [one-concentration theorem](one-concentration.md) proves that for deterministic circle maps it already suffices to test every mean direction at one fixed concentration.
