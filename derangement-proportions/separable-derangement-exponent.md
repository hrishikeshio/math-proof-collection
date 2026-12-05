# The logarithmic exponent for separable derangements

Hrishikesh Huilgolkar · Local mathematical draft · 3 December 2026

Let \(q_n\) be the probability that a uniform separable permutation on \(n\) cards moves every card. There are constants \(0<c_1<c_2<\infty\) such that, for all sufficiently large \(n\),
\[
                 \frac{c_1}{(\log n)^2}\le q_n\le\frac{c_2}{(\log n)^2}.
\]
In particular,
\[
              \lim_{n\to\infty}\frac{\log q_n}{\log\log n}=-2 .
\tag{1}
\]
In particular \(q_n\log n\to0\). This gives a negative answer to Conjectures 11 and 12 of Eric Cowan, whose proposed equivalent is \(C/\log n\) with \(C>0\) and whose proposed constant is \(1/[\pi(3\sqrt2-4)]\). His summed residual estimate holds with the constant he predicts, as shown in the companion note. The step identifying that residual with the avoidance probability at the distinguished main diagonal is explicitly conjectural in his Remark 13. A further argument proves that \(q_n(\log n)^2\) converges to a positive finite limit and characterizes it by a harmonic function on the integers. [Leading constant](separable-derangement-constant.md)

Cinna Davis previously proved \(q_n\to0\), answering Vatter's Question 4.5, and bounded it between two negative powers of \(\log n\). The present argument uses Davis's positive infinite-spine representation and two-large-branch construction and the sharp critical occupation constant developed in the companion note. [Cowan, Conjectures 11–12 and Remark 13](https://doi.org/10.5281/zenodo.22044502) · [Davis, limit and supporting proofs](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/) · [Davis, inverse-polylogarithmic bounds](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/) · [Critical occupation equivalent, equation (3)](separable-occupied-range.md)

## The probability of avoiding the line at a direct node

Use \(R=3-2\sqrt2,\ Q(z)=(1+z-\sqrt{1-6z+z^2})/4,\ s=Q(R)=1-1/\sqrt2,\ c=\sqrt{1-R^2}/4\). A critical Boltzmann side tree of size \(m\) has probability \(R^m/s\) for each shape. At every level of the infinite spine the arity \(k\ge2\) and index of its continuing child have joint probability \(s^{k-1}\) for each index. All other children are independent side trees. The levels have alternating signs. A skew level gives a displacement step \(J\), the difference of the total sizes of the side trees on the two sides. A direct level leaves the displacement unchanged. Conditional on all the skew levels, the probability that none of the side children at a given direct level hits required displacement \(x\) is
\[
 a(x)=\sum_{k\ge2} k s^{k-1}(1-h_-(x))^{k-1}.
\]
Here \(h_-\) is the negative-root critical Boltzmann occupation probability. These exclusions at the different direct levels are conditionally independent. For every \(x\), \(0<a(x)<1\): the binary term is positive since the singleton misses any nonzero displacement, and the negative binary two-leaf tree misses zero. Occupation is positive at every \(x\), by the identity singleton or a suitable skew sum containing a singleton at the required displacement. The same observations bound \(a\) uniformly away from zero. By the sharp critical occupation formula and \(\sum k(k-1)s^{k-1}=2s/(1-s)^3\),
\[
  1-a(x)\sim -\log a(x)\sim
         \frac{v}{\sqrt{|x|}\log |x|},\qquad v=4c\sqrt{2\pi}.
\tag{2}
\]
[Davis, small-spine records and the product over direct levels, §2](https://itsdavis.com/solved-conjectures/results/separable-derangements-asymptotic/proof/)

The symmetric step law \(\nu\) has characteristic function \(|1-Q(Re^{it})|^{-2}-1=1-4c\sqrt{|t|}+O(|t|)\). Write \(\ell_j=R^j[z^j](1-Q(z))^{-1}\), so \(\sum\ell_j=\sqrt2\) and \(\ell_j\sim (c/\sqrt\pi)j^{-3/2}\). For \(k\ge1\), \(\nu(k)=\sum_{j\ge0}\ell_j\ell_{j+k}\), so by dominated convergence
\[
              \nu(k)\sim b k^{-3/2},\qquad b=\sqrt{2/\pi}\,c.
\tag{3}
\]
The sum of \(H\) independent steps is denoted by \(S_H\), with \(S_0=0\). Fourier inversion gives \(\sup_x\Pr(S_H=x)=O(H^{-2})\), since the characteristic function has modulus below one away from the origin and near zero is bounded in modulus by \(\exp(-c'\sqrt{|t|})\). [Davis, walk Green function and local bound](https://itsdavis.com/solved-conjectures/results/separable-derangements-asymptotic/proof/)

## An upper bound with every exponent below two

For \(1<\beta<2\) and \(\phi(x)=(\log(2+|x|))^\beta\), the walk operator \(P\phi(x)=\mathbb E\phi(x+J)\) satisfies
\[
 P\phi(x)-\phi(x)\sim
          2\pi\beta b\, x^{-1/2}(\log x)^{\beta-1}\qquad(x\to+\infty).
\tag{4}
\]
Pair \(+k,-k\) in the sum, rescale \(k=xt\), and on compact sets \(t\in(0,\infty)\setminus\{1\}\) use (3) and the mean value theorem. After dividing by \(\beta b x^{-1/2}(\log x)^{\beta-1}\), the integrand tends to \(t^{-3/2}\log|1-t^2|\). Here are explicit controls at the three excluded ranges. For \(k<\eta x\) with \(\eta<1/2\), the symmetric second difference of \(\phi\) is \(O(k^2(\log x)^{\beta-1}/x^2)\), giving \(O(\eta^{3/2})\) in the scaled sum. For \(|k-x|<\eta x\), the difference toward the origin, divided by \((\log x)^{\beta-1}\), is bounded by a constant times \(\log((2+x)/(2+|x-k|))\). The other difference is bounded on this scale. Summation gives \(O(\eta(1+|\log\eta|)+x^{-1}\log x)\). For \(k>Mx,\ M>2\), both scaled differences before the \(t^{-3/2}\) weight are \(O(1+\log^\beta(k/x))\). This integrable tail tends to zero as \(M\to\infty\). The limiting integral equals \(2\pi\): integrating \(t^{-3/2}\log(1+t)\) by parts gives \(2\int_0^\infty dt/[\sqrt t(1+t)]=2\pi\); the remaining \(t^{-3/2}\log|1-t|\) integral gives \(-2\,{\rm PV}\int_0^\infty dt/[\sqrt t(1-t)]=0\) by \(t\mapsto1/t\). The log boundary terms cancel on taking symmetric cutoffs around one. This proves (4).

By (2)–(4), the leading coefficient in \(aP\phi-\phi\) is \(2\pi\beta b-v=2c\sqrt{2\pi}(\beta-2)<0\). Adding a sufficiently large nonnegative constant gives \(\Phi=\phi+C\) satisfying \(aP\Phi\le\Phi\) on every integer, since \(a(x)<1\) on the remaining finite set. Iteration bounds
\[
       \mathbb E_x\!\left[\Phi(S_H)\prod_{j=0}^{H-1}a(S_j)\right]\le\Phi(x).
\]
With start \(x=0\), on \(|S_H|\ge H\) the terminal weight is at least \((\log H)^\beta\), and the complementary probability is \(O(1/H)\). Thus survival through \(H\) direct levels is \(O_\beta((\log H)^{-\beta})\). The same bound holds if the initial level is skew: the walk then starts after one increment, \(\mathbb E\Phi(J)<\infty\) by (3), and the uniform local probability estimate is unchanged.

To pass to exactly \(n\) leaves take \(H=\lfloor n^{1/4}\rfloor\). In the infinite spine, the total side size \(L\) in \(2H+1\) levels exceeds \(n/4\) with probability \(O(H/\sqrt n)\): a single level has an \(O(t^{-1/2})\) size tail by its geometrically decaying arity and the Schröder size law, and truncating each size at \(n/4\) followed by Markov's inequality gives the bound for the sum. A concrete record of all these levels with \(L\le n/4\) has probability \(R^L\) under the spine law. In a uniform finite tree the corresponding record on its largest-child path has probability \(b_{n-L}/b_n\), where \(b_m=[z^m]Q\); the remaining child dominates every recorded side branch. The ratio of these probabilities is bounded above by a constant and below by \(1-O(1/n)\), uniformly, from \(R^m b_m=(c/(2\sqrt\pi))m^{-3/2}(1+O(1/m))\). Thus the finite mass outside these records is \(O(H/\sqrt n+1/n)\). A derangement avoids each side child at every recorded direct level. The preceding survival upper bound proves \(q_n=O_\beta((\log n)^{-\beta})\). [Davis, finite record comparison](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/logarithmic-bounds/)

## A matching lower exponent

Let \(V(x)=-\log a(x)\). For skew steps in the critical spine,
\[
              \mathbb E V(S_j)\sim\frac2{j\log j}.
\tag{5}
\]
Indeed \(S_j/j^2\Rightarrow Z\) where \(\mathbb E e^{itZ}=e^{-4c\sqrt{|t|}}\). Its bounded continuous density follows from Fourier inversion. The characteristic function and the Fourier transform of \(|x|^{-1/2}\) give
\[
 \mathbb E|Z|^{-1/2}
   =\sqrt{2/\pi}\int_0^\infty t^{-1/2}e^{-4c\sqrt t}\,dt
   =\frac1{c\sqrt{2\pi}}.
\]
For example insert \(e^{-\lambda t}\) in the transform first and let \(\lambda\downarrow0\); the resulting kernel is bounded by a constant times \(|x|^{-1/2}\), integrable against the stable density. On \(\alpha j^2<|S_j|<Mj^2\), (2) shows \(j\log j\,V(S_j)\) has limiting mean equal to \((v/2)\mathbb E[|Z|^{-1/2}{\bf1}_{\alpha<|Z|<M}]\). Uniformly, the region \(|S_j|\le j\) contributes \(O(j^{-1/2}\log j)\) after scaling, by the \(O(j^{-2})\) local bound and summing \((1+|x|)^{-1/2}\). The region \(j<|S_j|<\alpha j^2\) similarly contributes \(O(\sqrt\alpha)\), using \(\log|S_j|\ge\log j\). The part \(|S_j|>Mj^2\) contributes \(O(M^{-1/2})\). This proves (5), since \(v/(2c\sqrt{2\pi})=2\).

We recall precisely the finite-tree counting input from Davis. Fix \(J=\lfloor\delta\sqrt n\rfloor\), where \(\delta>0\) is sufficiently small and fixed, and two skew levels \(j_1\in[J+1,2J]\), \(j_2\in[3J+1,4J]\). Ordinary independent spine records are selected at all the other levels up to the second distinguished one, starting with a skew root. A history is eligible when all its side trees together have at most \(n/200\) leaves and when every direct-level side child before \(j_1\) misses the required diagonal. For each pair of levels, the fraction of negative-root, size-\(n\) derangements arising from such histories, measured relative to all negative-root trees, is at least \(c_0/n\) times the infinite-spine probability of eligibility. Completions for different pairs are disjoint. Specifically, Davis inserts a skew sibling of size in \([n/8,n/6]\) at the first level and two macroscopic children at the second. The sum over their two free size parameters supplies order \(n^2\) acceptable choices while their three Schröder counts cost order \(n^{-3}R^L\) relative to the total. Each distinguished branching can be recovered from its size. These are the same construction and completion bounds as the cited proof, §3, equations (9)–(10). [Davis, exact two-branch counting argument](https://itsdavis.com/solved-conjectures/results/separable-derangements-asymptotic/proof/)

Fix \(\eta>0\). The event \(G\) that all ordinary skew records together have side size at most \(n/400\) has probability at least \(1-\eta\) after choosing \(\delta\) sufficiently small, by the same tail truncation bound. Write \(H=\sum_{j<j_1}V(S_j)\) over the early direct-level requirements. By (5), \(\mathbb EH\le(2+o(1))\log\log n\) uniformly in the two distinguished levels. Given the skew records the early exclusions have probability \(e^{-H}\). Jensen's inequality on \(G\) gives
\[
 \mathbb E[{\bf1}_G e^{-H}]
 \ge \Pr(G)\exp(-\mathbb E[H\mid G])
 \ge (1-\eta)(\log n)^{-2/(1-\eta)+o(1)}.
\]
Conditional on the skew history and on all the early exclusions, each direct record still has a uniform \(O(t^{-1/2})\) size tail: conditioning at each early level divides its unconditional tail bound by at most \(1/\inf a\), and the records remain independent. Later direct records are unconstrained. By reducing the same fixed \(\delta\) if needed, their total size is at most \(n/400\) with conditional probability at least \(1/2\). Thus the displayed lower bound, up to a fixed factor, applies to eligible histories. Summing the disjoint completion bounds over \(J^2\) pairs and multiplying by the probability \(1/2\) of the negative root proves \(q_n\ge c_\eta(\log n)^{-2/(1-\eta)+o(1)}\). Letting \(\eta\downarrow0\) in this bound and \(\beta\uparrow2\) in the upper bound proves (1).
## Bounds of the same order

We first sharpen the walk comparison. Put \(L(x)=\log(2+|x|)\), and let \(D=L(x+J)-L(x)\). Then
\[
            \mathbb E D=2\pi b\,x^{-1/2}+O(x^{-1}),\qquad
            \mathbb E D^2=O(x^{-1/2})\quad(x\to+\infty).
\tag{6}
\]
In fact \(\nu(k)=b k^{-3/2}+O(k^{-2})\): expand \(\ell_{j+k}=(c/\sqrt\pi)(j+k)^{-3/2}+O((j+k)^{-5/2})\) in (3). For \(j\le k\) the leading power differs from \(k^{-3/2}\) by \(O(jk^{-5/2})\); for \(j>k\) the tail of the \(\ell_j\)'s is \(O(k^{-1/2})\).

Here are the discretization details in the first estimate of (6). Pair the two signs to get \(D_k=\log((2+x+k)(2+|x-k|)/(2+x)^2)\). Replacing \(\nu(k)\) by \(bk^{-3/2}\) costs \(O(x^{-1})\). For \(k<x/2\) use \(|D_k|\ll k^2/x^2\); for \(x/2\le k\le2x\) the sum of \(|D_k|\) is \(O(x)\) by summing the absolute logarithm at \(|k-x|\); above \(2x\) use \(O(1+\log(k/x))\). Next replace \(D_k\) by \(\log|1-(k/x)^2|\) and omit \(k=x\). For \(k<x/2\) the difference is \(O(k^2/x^3)\) by differentiating \(\log(1-k^2/x^2)\) in \(x\). For \(k\ge x/2,\ k\ne x\), it is \(O(x^{-1}+|x-k|^{-1})\) by separating the three logarithms. After weighting, the total cost including the omitted summand is \(O(x^{-3/2}\log x)\). Finally the mesh-\(1/x\) sum of \(g(t)=t^{-3/2}\log|1-t^2|\), with the singular site omitted, differs from its integral by \(O((\log x)/x)\). The integral and endpoint mesh contributions on \(|t-1|\le1/x\) have that bound; outside it the total variation is \(O(\log x)\), since \(g'=O(t^{-1/2})\) at zero, \(O(|t-1|^{-1}+|\log|t-1||)\) near one, and integrable at infinity. The integral is \(2\pi\) as computed in (4). For the second estimate of (6), sum each squared one-sided log difference against \(O(k^{-3/2})\). The near terms have size \(O(k^2/x^2)\), the middle range contributes \(O(x^{-3/2})\) times a squared log sum of size \(O(x)\), and the far tail is bounded by summing \(O(k^{-3/2}(1+\log^2(k/x)))\). These give (6).

Use now \(\phi=L^2+K L\log L\), with fixed positive \(K\) to be chosen. The second derivative of \(u\log u\) is bounded on \(u\ge\log2\); (6) thus gives
\[
  P\phi-\phi=x^{-1/2}\{2\pi b(2L+K\log L+K)+O_K(1)\}.
\]
Equation (3) of the occupation note sharpens (2) to
\(1-a(x)=4\pi b(x^{1/2}L)^{-1}\{1+O((\log L)/L)\}\).
Consequently
\[
 aP\phi-\phi
 \le x^{-1/2}\{(-2\pi b K+C_0)\log L+O_K(1)+o_K(\log L)\}.
\]
The constant \(C_0\) is independent of \(K\): the leading \(L^2\) part of \(\phi\) incurs an \(O(\log L)\) error in the killing term, and the \(K L\log L\) part incurs only \(O(K(\log L)^2/L)\). Taking \(K\) large and adding a constant as before gives a positive superharmonic weight bounded below by a positive multiple of \(L^2\). The earlier finite-record argument then proves \(q_n=O((\log n)^{-2})\).

For the lower bound, the accumulated expected hazard has a bounded error,
\[
           \sum_{j=1}^J\mathbb E V(S_j)=2\log\log J+O(1).
\tag{7}
\]
Indeed replacing the truncated Green function \(\sum_{j=0}^J\nu^{*j}\) by the full \(G\) on \(|x|\le J^2\) costs at most \(O(J^{-1})\sum_{|x|\le J^2} V(x)=O(1/\log J)\), by the local bound. The truncated mass on the complement contributes at most \(O(J)\sup_{|x|>J^2} V(x)=O(1/\log J)\). Removing \(j=0\) changes only a constant. Finally \(G(x)=\gamma |x|^{-1/2}+O(|x|^{-1})\), \(\gamma=(4c\sqrt{2\pi})^{-1}\). Multiplying by the version of (2) with relative error \(O((\log\log |x|)/\log |x|)\) yields \(G(x)V(x)=\gamma v/(|x|\log |x|)\) up to an absolutely summable error. Sum over both signs and use \(\gamma v=1\). This proves (7).

In the lower-bound counting proof, take \(\delta>0\) small and fixed and \(m=\lfloor\sqrt J\rfloor\). Impose separately that the first \(m\) skew records have total side size at most \(n/800\), event \(G_1\), and that the remaining ordinary skew records have total at most \(n/800\), event \(G_2\). These events are independent; \(\Pr(G_1)=1-O(n^{-1/4})\), and \(\Pr(G_2)\ge9/10\) by choosing \(\delta\) small. The hazard through step \(m\) is independent of \(G_2\), and its conditional expectation given \(G_1\) is at most its unconditional mean divided by \(1-O(n^{-1/4})\). By (7) this is at most \(2\log\log n+O(1)\). The unconditional expected remaining hazard through \(j_1\le 2J\) is \(O(1)\), by subtracting (7) at \(m\) from (7) at \(2J\). Since this hazard is nonnegative and \(\Pr(G_1\cap G_2)\) is bounded below, its conditioned expectation remains \(O(1)\). Jensen on \(G_1\cap G_2\) now gives at least \(c(\log n)^{-2}\) for the joint mass with the early direct-level exclusions. The conditional bound on direct-record sizes and Davis's disjoint two-branch completions apply exactly as before. This proves \(q_n=\Omega((\log n)^{-2})\) at every sufficiently large size.
## The exact probability of an empty moving diagonal

Let \(|d_n|=o(n)\) and \(\log(2+|d_n|)/\log n\to\delta\) for \(0\le\delta\le1\). Then
\[
       \Pr\{\sigma_n(i)-i\ne d_n\text{ for every }i\}
                         \longrightarrow\delta^2 .
\tag{8}
\]
For example, the diagonal at offset \(\lfloor\sqrt n\rfloor\) is empty with limiting probability \(1/4\). This identifies the probability of exact emptiness in the moving-diagonal limit distribution, which has an atom at scaled count zero. [Full distribution on a moving diagonal](separable-moving-diagonals.md)

The calculation in (6) also supplies a lower comparison function. With \(L=\log(2+|x|)\), the same estimates with the opposite sign of \(K\) show that for sufficiently large positive \(K\) and constants \(C_\pm\),
\[
 \phi_+=L^2+K L\log L+C_+ \ \ge aP\phi_+,\qquad
 \phi_-=L^2-K L\log L-C_- \ \le aP\phi_- .
\]
The lower function can be negative on a finite set; iteration of the positive operator still preserves its inequality. Take \(H=\lfloor\sqrt n/\log^\eta n\rfloor\), \(0<\eta<1/4\). For the walk started at \(d_n\), \(\phi_\pm(d_n+S_H)/\log^2 n\to1\) in \(L^1\). Indeed for every \(0<t<1\) the probability of \(|d_n+S_H|< n^{1-t}\) is \(O(n^{-t}\log^{2\eta}n)\) by the uniform local bound. Above \(n^{1+t}\) use \(\Pr(|S_H|>u)\le CH/\sqrt u\), by truncation of absolute increments. Integrating this bound against any fixed log power controls its normalized upper tail in mean. These estimates also apply with \(H+1\). Since \(0\le\prod a\le1\), the two iterated inequalities now squeeze its expected value between \(\phi_-(d_n)/\log^2n+o(1)\) and \(\phi_+(d_n)/\log^2n+o(1)\), both tending to \(\delta^2\). With a skew initial level, average the starting value over one additional step; (6) changes it by only \(O(1)\), uniformly in \(d_n\).

Finally the probability of any hit outside these \(H\) direct-level side-child groups is \(o(1)\) at finite size. Use the finite-spine comparison in the moving-diagonal proof: with probability \(1-o(1)\) the ordinary and finite lists of \(2H\) levels agree and have total side size \(l\le u=n/\log^\eta n\). Negative-level side leaves lie at absolute displacements at least \(n-O(u)\). For the remaining distinguished subtree, the same proof gives \(\sup_{l,q}\Pr_{\rm spine}(L_{\rm side}=l,S_H=q)=O(H^{-4})\). At each allowed \(l\) the sum over \(q\) of the probabilities that this residual tree hits \(d_n-q\) equals its expected range, now known to be \(O(n/\log n)\), uniformly in \(l\le u\) and both signs. On these records the finite-to-infinite weight ratio is at most two. Therefore the whole residual hitting probability on good records is at most \(O(H^{-4}n^2/\log n)=o(1)\). This proves (8). [Finite-spine comparison and joint local estimate](separable-moving-diagonals.md) · [Expected range at each size and sign](separable-occupied-range.md)
