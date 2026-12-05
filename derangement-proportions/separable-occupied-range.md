# How many different distances do the cards move?

Hrishikesh Huilgolkar · Local mathematical draft · 3 December 2026

For a permutation \(\pi\), record the signed distance \(\pi(i)-i\) that each card moves. In the order \(2,1,4,3\) the four signed distances are \(1,-1,1,-1\), giving two distinct distances. Let \(V_n\) be their number in a uniform separable permutation of length \(n\). Then
\[
              \frac{\log n}{n}V_n\longrightarrow\pi
                   \qquad\text{in every finite }L^p,\ p\ge1.
\tag{1}
\]
Here \(\pi\) on the right denotes the circle constant. Equivalently, the permutation matrix occupies about \(\pi n/\log n\) of its diagonals parallel to the main diagonal. We also identify the exact large-displacement probability in the critical Boltzmann tree and prove the size of the residual term in Eric Cowan's summed renewal equation. A companion argument proves that the probability of an empty main diagonal is of order $1/(\log n)^2$, resolving Cowan's Conjectures 11–12 in the negative. [Proof of the derangement bound](separable-derangement-exponent.md)

Dougherty-Bliss, Galván, Polley and Shuster counted pairs of a permutation and an occupied diagonal and gave a coefficient recurrence. Cowan derived an exact nonlinear renewal equation for the same events and predicted the size of its summed residual in Remark 13. The Omega Institute proposed the lower-bound scale for critical occupation. Cinna Davis proved matching upper and lower bounds for the critical occupation probability and the identity expressing it as a difference of Green convolutions. We use these results with their stated normalizations. [Dougherty-Bliss et al., §§2–5](https://arxiv.org/abs/2608.27583) · [Cowan, §§3–5](https://doi.org/10.5281/zenodo.22044502) · [Davis, occupation loss and conservation](https://itsdavis.com/solved-conjectures/results/separable-derangements-asymptotic/proof/) · [The Omega Institute, preliminary occupation analysis](https://github.com/the-omega-institute/trureturing/issues/15063) · [Davis, matching logarithmic bounds](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/)

## The probability that a critical tree hits a distant diagonal

Write
\[
 R=3-2\sqrt2,\quad Q(z)=\frac{1+z-\sqrt{1-6z+z^2}}4,\quad
 s=Q(R)=1-\frac1{\sqrt2},\quad c=\frac{\sqrt{1-R^2}}4 .
\]
The unsigned Schröder-tree generating function is \(Q\). Choosing one of the two signs for its root makes the internal signs alternate and constructs a separable permutation. At \(R\), a finite unsigned tree of size \(n\) has probability \(R^n/s\). Let \(h_+(d),h_-(d)\) be its probabilities of hitting diagonal \(d\), with the indicated prescribed root sign. Davis gives
\[
 h_+=2p_0G-G*W,\quad \sum_e W(e)=2p_0,\quad
 W(e)=\sum_{k\ge2}s^{k-1}\{k h_-(e)-1+(1-h_-(e))^k\},\quad p_0=R/s.
\tag{2}
\]
The functions are even, \(h_-(d)=h_+(d)+W(d)\) for \(d\ne0\), and
\(h_\pm(d)\asymp [\sqrt{|d|}\log|d|]^{-1}\) at large displacements. The Green function in this positive-kernel normalization satisfies \(G(d)=\gamma |d|^{-1/2}+O(|d|^{-1})\), where \(\gamma=1/(4c\sqrt{2\pi})\). Indeed its Fourier multiplier is \((1-\widehat\nu)^{-1}\) with \(\widehat\nu=|1-Q(Re^{i\theta})|^{-2}-1\). Since \(Q(Re^{i\theta})=s-c\sqrt{-i\theta}+O(|\theta|)\), its leading singularity is \(1/(4c\sqrt{|\theta|})\). [Davis, proof, §§2–3](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/proof/) · [Davis, logarithmic bounds, §1](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/)

Let \(A=\sum_{k\ge2}\binom{k}{2}s^{k-1}=s/(1-s)^3\). Then \(W=A h_-^2+O(h_-^3)\). Set \(T(d)=\sum_{|e|>d}W(e)\asymp1/\log d\). We apply Davis's three-region convolution estimate to the actual loss in (2). On \(|e|>2d\) the contribution of \(G(d)\) is \(G(d)T(2d)\), and the subtracted part is \(O(d^{-1/2}\log^{-2}d)\) by summing \(|e|^{-3/2}\log^{-2}|e|\). On \(d/2<|e|\le2d\) the same error follows from \(W(e)\ll d^{-1}\log^{-2}d\) and \(\sum_{|j|\le3d}G(j)=O(\sqrt d)\). For \(|e|\le d/2\), pair the two signs and Taylor expand the leading term in \(G\). The resulting difference is \(O(e^2d^{-5/2}+d^{-1})\). Here \(\sum_{|e|\le d/2}e^2W(e)=O(d^2/\log^2d)\). Since \(T(2d)-T(d)=O(1/\log^2d)\), this proves
\[
                 h_+(d)/G(d)=T(d)+O(\log^{-2}d).
\]
Taking the difference of \(1/T\) at \(d\) and \(d-1\) now gives
\[
 \frac{2W(d)}{T(d)T(d-1)}
          =\frac{2A\gamma^2}{d}\left(1+O(1/\log d)\right).
\]
Summing this scalar recurrence and substituting back yields, for either sign,
\[
 h_\pm(d)=\frac{c\sqrt\pi}{s\,\sqrt{|d|}\log|d|}
       \left(1+O\left(\frac{\log\log|d|}{\log|d|}\right)\right).
\tag{3}
\]
Indeed \(1/(2A\gamma)=c\sqrt\pi/s\).

## The subcritical summed equation

Use Cowan's notation \(L=(1-Q)^{-1}\), \(S=L-1\). Let \(D_d(z)\) count nonempty separable permutations occupying diagonal \(d\), and let \(E_d\) count the sum-indecomposable ones doing so (negative-root trees, including the singleton). Put
\[
 r_d=L E_d,\qquad U_d=\frac{r_d^2}{1+r_d}=E_dD_d,\qquad
 U=\sum_d U_d,\qquad \mathcal V=\sum_d D_d,\qquad \tau=L^2-1.
\]
Cowan's closure is \(D_d=Lr_d/(1+r_d)\). His summed renewal equation gives the exact identities
\[
 (1-\tau)\sum_d r_d=Lz-\tau U,\qquad
              \mathcal V=\frac{L}{1-\tau}(Lz-U).
\tag{4}
\]
In particular \(U\) has nonnegative coefficients. Since \(r_d(R)=\sqrt2\,s h_-(d)\), equation (3) gives, with \(C=4\pi c^2\),
\[
       \sum_{|d|>x}U_d(R)
       =\frac C{\log x}
          \left(1+O\left(\frac{\log\log x}{\log x}\right)\right).
\tag{5}
\]
Also \(U(R)=L(R)R\). At \(z=R e^{-1/N}\) we have \(r_d(z)\le e^{-|d|/N}r_d(R)\), since every object in \(L E_d\) has size greater than \(|d|\). By (3), \(\sum_d r_d(z)=O(\sqrt N/\log N)\). Since \(1-\tau=O(N^{-1/2})\), let \(N\to\infty\) in (4), using nonnegativity and monotone convergence.

Uniformly in \(d\), \(r_d(R)-r_d(z)\le (LQ)(R)-(LQ)(z)=O(N^{-1/2})\), since the coefficients of \(E_d\) are bounded by those of \(Q\). On \(0\le t\le r_d(R)\), the derivative of \(t^2/(1+t)\) is at most \(2r_d(R)\). Thus the sum of \(U_d(R)-U_d(z)\) over \(|d|\le N/\log^4N\) is \(O(\log^{-3}N)\) by (3). For \(|d|\ge N\log^4N\), the sum of \(U_d(z)\) is exponentially small in \(\log^4N\), by the coefficientwise cutoff and summability in (5). The critical mass of the intervening shell is \(O(\log\log N/\log^2N)\), by (3) and summation. Hence
\[
 U(R)-U(R e^{-1/N})=
 \frac C{\log N}
       \left(1+O\left(\frac{\log\log N}{\log N}\right)\right).
\tag{6}
\]
Both \(Lz-U\) and \((1-\tau)\sum_d r_d\) have the same equivalent. In Cowan's normalization \(C=1/\kappa\), where \(\kappa=4/[\pi(1-R^2)]\) is his logarithmic Green-square coefficient. Equation (6) verifies the summed-charge part of Remark 13 along the positive real axis. Cowan's further prediction for the empty main diagonal concerns a single distinguished lattice site.

## Recovering each individual permutation size

Use radius-scaled coefficients \(u_j=R^j[z^j]U\), \(p_j=R^j[z^j]Lz\) and \(h_j=R^j[z^j]H\) for \(H=L/(1-\tau)\). Thus \(p_j=O((j+1)^{-3/2})\) and \(\sum(u_j-p_j)=0\). The tail \(\sum_{j>n}u_j\sim C/\log n\) follows from (6). For example its Laplace transform is \([U(R)-U(Re^{-t})]/(1-e^{-t})\); apply Karamata's Tauberian theorem for nonnegative coefficients and then the monotone density theorem to the decreasing tail. Consequently \(\sum_{j>n}(u_j-p_j)\sim C/\log n\).

We require local control near the last coefficient of the convolution in (4). From \(L=\sqrt2-2c\sqrt{1-z/R}+O(1-z/R)\) we obtain \(H\sim(4c\sqrt{1-z/R})^{-1}\), so (6) gives \(\mathcal V(Re^{-1/n})=O(\sqrt n/\log n)\). In the product \(U_d=E_dD_d\), one of the two lengths is at least \(n/2\). Its scaled coefficient at any specified length and \(d\) is uniformly \(O(n^{-3/2})\). The coefficients at the smaller lengths summed over all \(d\) and all lengths at most \(n\) are \(O(\sqrt n/\log n)\), by positivity and \(E_d\le D_d\) coefficientwise. Therefore
\[
                 u_n=O((n\log n)^{-1}).
\tag{7}
\]
The square-root expansion of the explicit algebraic function \(H\) gives \(h_n\sim (4c\sqrt{\pi n})^{-1}\) and \(h_n-h_{n-1}=O(n^{-3/2})\). Its only singularity on the convergence circle is \(R\), since \(L\) has aperiodic nonnegative coefficients and \(L(R)=\sqrt2\).

Set \(v_j=u_j-p_j\). The scaled coefficient of \(\mathcal V\) at \(n\) is
\[
       h_n\sum_{j>n}v_j +\sum_{j\le n}(h_n-h_{n-j})v_j .
\]
The second term is \(o(n^{-1/2}/\log n)\). Indeed for \(j\le\eta n\), \(0<\eta<1/2\), the first-difference bound and (7) give \(O(\eta n^{-1/2}/\log n)\) in the limit at fixed \(\eta\). For \(\eta n<j<(1-\eta)n\), the total variation in this shell is \(o(1/\log n)\) by the tail equivalent of \(u\) and the bound on \(p\), and both \(h\)'s are \(O_\eta(n^{-1/2})\). For \(j\ge(1-\eta)n\), summing the local bound (7) against \(h_{n-j}=O((n-j+1)^{-1/2})\) gives \(O(\sqrt\eta\,n^{-1/2}/\log n)\). Let \(\eta\downarrow0\). Since \(R^n[z^n]S\sim (c/\sqrt\pi)n^{-3/2}\), division gives
\[
                        \mathbb E V_n\sim\pi n/\log n .
\tag{8}
\]
This also holds conditional on either root sign. Indeed summing Cowan's linear kernel equation gives \(\sum E_d=z+(2Q-Q^2)\mathcal V\). Its multiplier equals \(1/2\) at \(R\) and has scaled coefficients \(O((j+1)^{-3/2})\). Its convolution preserves the equivalent of \([z^n]\mathcal V\) times \(1/2\): below \(n/2\) use dominated convergence, and above \(n/2\) use the previously bounded partial sums of the range series. Both sign classes contain \([z^n]S/2\) objects for \(n\ge2\).

## Concentration

Fix \(k=\lfloor n/\log^4 n\rfloor\). Stop each root-to-leaf path at its first subtree of at most \(k\) leaves. These subtrees partition all leaves. Given the tree above them and their sizes, they are independent and uniform at their specified sizes and signs: the outer tree imposes only size conditions, and each replacement of the same size is valid. Within any such block the absolute permutation displacements are a translation of its internal displacements. Thus the sum \(Z_n\) of the block ranges dominates \(V_n\).

For \(1\le r\le k/2\) the probability that a uniform leaf belongs to a stopped block of size \(\le r\) is \(O(\sqrt{r/k})\), uniformly for large \(n\). To see this, point at a crossing edge whose child has \(i\le r\) leaves and whose parent has \(i+t>k\) leaves. Point also at one of the child's leaves. This edge is unique for each eligible leaf. Write \(b_i=[z^i]Q\). The factors counting the child, its ordered siblings, and the context above the parent are respectively \(i b_i\), \([z^t]A(z)\), and \([z^{n-i-t}](1-A(z))^{-1}\), with \(A(z)=(1-Q(z))^{-2}-1\). The latter two follow by choosing the distinguished child of every internal ancestor. Their scaled coefficients are \(O(t^{-3/2})\) and \(O((n-i-t+1)^{-1/2})\), by the same square-root expansion. Divide by \(n b_n R^n\asymp n^{-1/2}\). For \(i\le r\), split the \(t\)-sum at \((n-i)/2\). Its first part is \(O(n^{-1/2}k^{-1/2})\) and its second part \(O(n^{-1})\). Summing \(i b_i R^i=O(i^{-1/2})\) completes the bound.

Take \(r=\lfloor n/\log^B n\rfloor\) with \(B>4+2p\), where \(p\ge1\) is fixed. If \(M\) is the total number of leaves in stopped blocks of size at most \(r\), then \(\mathbb E(M/n)^p\le\mathbb E(M/n)=O(\sqrt{r/k})\), so \(\|M\|_p=o(n/\log n)\). For every other block of size \(m\), (8) holds uniformly with mean \((\pi+o(1))m/\log n\), since \(\log m/\log n\to1\) throughout this interval. The independent conditional block ranges lie in \([0,m]\). Since \(\sum m^2\le nk\), Hoeffding's inequality gives \(\|Z_n-\mathbb E(Z_n\mid\text{outer tree and sizes})\|_p=O_p(\sqrt{nk})=o(n/\log n)\). Hence \(Z_n\log n/n\to\pi\) in each finite \(L^p\). By (8), the nonnegative difference \(Z_n-V_n\), divided by \(n/\log n\), tends to zero in mean. This yields (1) in probability and, using domination by \(Z_n\) at any larger moment, in every finite \(L^p\).

## Spatial distribution of the occupied diagonals

The location of these distinct displacements has the same macroscopic distribution as that of all the cards with multiplicity. On \([-1,1]\) let
\[
 \mu_n=\frac1n\sum_{i=1}^n\delta_{(\pi(i)-i)/n},\qquad
 \nu_n=\frac{\log n}{\pi n}\sum_{d\ {\rm occupied}}\delta_{d/n},
\]
where the denominator contains the circle constant. Their bounded-Lipschitz distance tends to zero in every finite \(L^p\).

For a fixed test function \(f\) of supremum norm and Lipschitz constant at most one, use the same stopped blocks. The translation \(a\) from local to global displacements is known from the outer signed tree and the sizes. Replacing \(f(d/n)\) throughout a block by \(f(a/n)\) changes each evaluation by at most \(k/n\). Repeated sites in different blocks contribute total excess at most \(Z_n-V_n\). Their normalized excess tends to zero in \(L^p\), by the concentration result and domination by \(Z_n\). The remaining difference is a sum of block range discrepancies weighted by \(f(a/n)\). Its mean conditional on the outer data and its centered \(L^p\) norm are both \(o(n/\log n)\) before normalization, by exactly the uniform estimates above. For the supremum over test functions take a finite net in the uniform norm by Arzelà–Ascoli. A net of mesh \(\epsilon\) costs at most \(\epsilon(1+\nu_n([-1,1]))\), bounded by \(O_p(\epsilon)\) in \(L^p\), then let \(\epsilon\) decrease to zero.

It follows that \(\nu_n\) converges in distribution in the weak topology to the image of the Brownian separable permuton under \((x,y)\mapsto y-x\). Indeed the corresponding assertion for \(\mu_n\) is the continuous image of the permuton limit proved by Bassino, Bouvel, Féray, Gerin and Pierrot. [The Brownian limit of separable permutations](https://arxiv.org/abs/1602.04960)
