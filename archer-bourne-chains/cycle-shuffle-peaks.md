# Peaks in shuffles of order-isomorphic cycles

**Hrishikesh Huilgolkar** · 5 December 2026

Let \(\sigma\) be an \(n\)-cycle. Write \(C_r(\sigma)\) for the permutations of \(rn\) letters whose \(r\) cycles each become \(\sigma\) on replacing their labels by their ranks. An interior peak of a word \(\pi\) is a position \(1<i<|\pi|\) with \(\pi_{i-1}<\pi_i>\pi_{i+1}\). Adin, Elizalde, Gessel and Roichman explicitly ask for a peak analogue of their Theorem 1.12 on shuffles of two equal cycles. [Original question, §5](https://arxiv.org/html/2611.15723v1#S5) · [Theorem 1.12](https://arxiv.org/html/2611.15723v1#S1.Thmtheorem12)

**For each prescribed peak set, its count in \(C_2(\sigma)\) is exactly half its count among the ordinary interleavings of \(\sigma\) and a second copy with all labels increased by \(n\).** For arbitrarily many copies the complete peak-number distribution depends only on \(n,r\) and the number of peaks of \(\sigma\). We give explicit formulas, including one for joint peak and descent numbers.

## The half-count

Write \(F=F_{n,\operatorname{Des}(\sigma)}\) for Gessel's fundamental quasisymmetric function. The cycle-shuffle theorem gives \(\sum_{\pi\in C_r(\sigma)} F_{rn,\operatorname{Des}(\pi)}=h_r[F]\). The power-sum operation \(\psi_j\) in this identity replaces each variable \(x_i\) by \(x_i^j\). In particular the two-copy generating function is \((F^2+\psi_2F)/2\). The ordinary shuffle generating function is \(F^2\). [Adin–Elizalde–Gessel–Roichman, Lemma 3.1 and Lemma 4.1](https://arxiv.org/html/2611.15723v1#S3)

Apply Stembridge's enriched \(P\)-partition map \(\Theta\), sending \(F_{N,\operatorname{Des}(\pi)}\) to the peak function \(K_{N,\operatorname{Pk}(\pi)}\). These functions are linearly independent for distinct interior peak sets of a fixed size of permutation. We will show that on positive homogeneous degree
\[
 \Theta(\psi_j F)=
 \begin{cases}
 \psi_j(\Theta F),&j\text{ odd},\\
 0,&j\text{ even}.
 \end{cases}                                                     \tag{1}
\]
Thus the two peak-set enumerators are in the ratio \(1:2\), coefficient by coefficient in the peak basis. In particular every ordinary-shuffle count for a prescribed peak set is even. [Stembridge, *Enriched \(P\)-partitions*](https://doi.org/10.1090/S0002-9947-97-01804-7) · [Gessel and Zhuang, §4.3, peak sets and ordinary shuffles](https://arxiv.org/abs/1706.00750)

Here is a signed-alphabet proof that also keeps track of descents. Take \(a\) ordered pairs of letters
\[
     -1<+1<-2<+2<\cdots<-a<+a .
\]
The weights of \(-i,+i\) are \(yx_i,x_i\). For a word on distinct labels, use weakly increasing assignments of these letters to its positions. Equal positive letters require increasing labels, and equal negative letters require decreasing labels. Let \(\Phi_{\boldsymbol{x},y}\) send its fundamental function to the weight sum of assignments. This is an algebra map. Indeed, two assignments on the two factors of an ordinary shuffle specify a unique shuffled assignment: sort by the assigned letter, sorting ties in increasing label order at positive letters and in decreasing label order at negative letters. At \(y=1\), as \(a\) varies, this is the enriched map \(\Theta\).

For clarity consider its action on a monomial quasisymmetric function \(M_\alpha\), where \(\alpha=(\alpha_1,\dots,\alpha_s)\) is a composition. In the ordered signed alphabet split \(\alpha\) into consecutive, possibly empty chunks, one for each letter. A positive letter of weight \(x\) takes a chunk \(\beta\) of length at most one and contributes \(x^{|\beta|}\). A negative letter contributes \((-1)^{|\beta|-\ell(\beta)}(yx)^{|\beta|}\) for every chunk. Sum the products over splits. To verify this rule, expand a fundamental function as the sum of the \(M_\alpha\) whose cuts include all the descents. Within a nonempty constant positive block only the no-cut term survives. In a negative block of length \(b\), summing \((-1)^{b-1-\#\mathrm{cuts}}\) over the allowed cuts gives one precisely when all \(b-1\) positions are descents, and zero otherwise. This recovers exactly the assignments just defined.

Since \(\psi_j M_\alpha=M_{j\alpha}\), the chunk rule proves
\[
 \Phi_{\boldsymbol{x},y}(\psi_j F)=
 \Phi_{\boldsymbol{x}^{\,j},\,(-1)^{j-1}y^j}(F).                \tag{2}
\]
At \(y=1\) and even \(j\) a single negative-positive pair acts as the empty alphabet on all positive degrees. Indeed for a nonempty chunk of length \(s\) the only ways to split it at this pair leave zero or one part on the positive side. Their signs are \((-1)^s\) and \((-1)^{s-1}\) with the same unsigned monomial. Cancellation in every nonempty pair proves (1). For odd \(j\), (1) follows directly from (2).

## A formula for any number of copies

Set all \(x_i=1\) and write \(E_a(n,p)\) for the number of enriched assignments at \(y=1\) to a word of length \(n>0\) with \(p\) peaks. Its explicit expression is
\[
 E_a(n,p)=[t^a]\frac{2^{2p+1}t^{p+1}(1+t)^{n-1-2p}}{(1-t)^{n+1}}.   \tag{3}
\]
The weighted proof below also proves (3). If \(p=\operatorname{pk}(\sigma)\), then for every \(r\ge1\)
\[
 \sum_{\pi\in C_r(\sigma)}E_a(rn,\operatorname{pk}(\pi))
    =[z^r]\left(\frac{1+z}{1-z}\right)^{E_a(n,p)/2}.             \tag{4}
\]
Indeed \(\sum_{r\ge0}h_r[F]z^r=\exp(\sum_{j\ge1}\psi_j(F)z^j/j)\). Equation (1) keeps only odd \(j\). At the all-ones alphabet each surviving term is the same, giving (4).

In particular one can recover the peak polynomial by successive evaluations \(a=1,\ldots,\lfloor(rn-1)/2\rfloor+1\). In the \(a=k+1\) equation, the coefficient of the count with \(k\) peaks is \(2^{2k+1}\), and all counts with more peaks have coefficient zero. This is a triangular, finite formula depending only on \(n,p,r\). Keeping the independent \(x_i\) in (1) similarly shows that the distribution of the entire output peak set depends only on the input peak set and length.

For example, \(C_2(231)\) and \(C_2(312)\) each have \(\binom63/2=10\) elements. The first input has one peak. Equations (3)–(4) at \(a=1,2\) give zero peakless outputs and \(8^2/(2\cdot8)=4\) outputs with one peak. The second input has zero peaks and gives one peakless output, then \((12^2/2-24)/8=6\) outputs with one peak. The respective polynomials are
\[
             4u+6u^2,\qquad 1+6u+3u^2 .
\]

## Joint peaks and descents

For \(d=\operatorname{des}(\pi)\) let \(E_{a,y}(n,p,d)\) retain a factor \(y\) per negative letter. Then
\[
 \sum_{a\ge0} E_{a,y}(n,p,d)t^a
 =\frac{t^{p+1}(1+y)^{2p+1}(t+y)^{d-p}
              (1+yt)^{n-1-d-p}}{(1-t)^{n+1}}.                    \tag{5}
\]
Fix the signs on the \(n\) positions. Across an ascent the unsigned index must increase strictly exactly when the next sign is negative. Across a descent it must increase strictly exactly when the current sign is positive. If there are \(b\) strict comparisons, the generating series over unsigned alphabet sizes is \(t^{b+1}/(1-t)^{n+1}\) by stars and bars. At each position we may choose its sign independently. A peak contributes \(t(1+y)\); a site with outgoing descent only contributes \(t+y\); a site with incoming ascent only contributes \(1+yt\); every remaining site contributes \(1+y\). The respective multiplicities are \(p,d-p,n-1-d-p,p+1\), proving (5).

For \(p=\operatorname{pk}(\sigma)\), \(d=\operatorname{des}(\sigma)\), formula (2) gives
\[
 \sum_{\pi\in C_r(\sigma)}
       E_{a,y}(rn,\operatorname{pk}(\pi),\operatorname{des}(\pi))
 =
 [z^r]\exp\left(\sum_{j=1}^r
       E_{a,\,(-1)^{j-1}y^j}(n,p,d)\frac{z^j}{j}\right).          \tag{6}
\]
These values determine the full joint law. Indeed, after taking the generating series in \(a\), the left side equals the joint polynomial in variables
\[
           U=\frac{t(1+y)^2}{(t+y)(1+yt)},\qquad
           V=\frac{t+y}{1+yt}
\]
times the common prefactor \(t(1+y)(1+yt)^{rn-1}/(1-t)^{rn+1}\). The variables \(U,V\) are algebraically independent: at \(y=0\) one has \(U=1,V=t\), and \(\partial U/\partial y=-(1-t)^2/t\) there, giving nonzero Jacobian for \(0<t<1\).

Gessel and Zhuang previously obtained plethystic formulas for the joint peak and descent numbers for whole cycle types when the descent-set enumerator is symmetric, and the enriched transform in (5) belongs to this earlier theory. The equal standardized cycle family here refines a cycle type, and its fundamental enumerator can be nonsymmetric. Equations (1)–(6) use the quasisymmetric cycle-shuffle identity to handle each such family individually. [Gessel and Zhuang, *Plethystic formulas for permutation enumeration*](https://doi.org/10.1016/j.aim.2020.107370)

The same formulas allow any prescribed multiset of standardized cycles. Group the distinct standardized cycles as \(\sigma_1,\ldots,\sigma_h\), with multiplicities \(r_i\). Each permutation in the family splits uniquely into its \(h\) groups. The descent-set shuffle theorem for groups with no order-isomorphic cycles makes its fundamental enumerator \(\prod_i h_{r_i}[F_{|\sigma_i|,\operatorname{Des}(\sigma_i)}]\). Since the signed-alphabet evaluation is multiplicative, multiply the corresponding right sides of (4), or of (6), at the same \(a,y\), then recover the polynomial at the total size \(N=\sum_i r_i|\sigma_i|\). [Adin–Elizalde–Gessel–Roichman, Theorem 1.6](https://arxiv.org/html/2611.15723v1#S1)

## Exactly how many moments agree with ordinary shuffling

Put \(N=rn\), let \(P_r(u)=\sum_{\pi\in C_r(\sigma)}u^{\operatorname{pk}(\pi)}\), and let \(O_r(u)\) count peaks among all ordinary interleavings of \(r\) copies on successive disjoint intervals of labels. At \(u=1\) there are \(N!/(n!)^r\) ordinary interleavings, and the number of cycle shuffles is \(1/r!\) times this. For \(r=1,2\) the polynomials themselves satisfy \(P_r=O_r/r!\). For every \(r\ge3\) the difference is divisible by **exactly** the \(n\)-th power of \(1-u\):
\[
 \left.\frac{P_r(u)-O_r(u)/r!}{(1-u)^n}\right|_{u=1}
 =\frac{(N-2n)!}{3(r-3)!(n!)^{r-2}}.                            \tag{7}
\]
In particular, under the respective uniform laws all moments through order \(n-1\) agree, and the \(n\)-th factorial moments differ.

To see this, let \(E=E_a(n,p)\). The enriched sum for the ordinary interleavings is \(E^r\). Expand (4) as the sum of \(E^{\ell(\lambda)}/z_\lambda\) over the partitions \(\lambda\vdash r\) into odd parts, with \(z_\lambda=\prod_j j^{m_j}m_j!\). Removing the all-ones partition leaves \((3,1^{r-3})\) as the unique surviving partition of maximum length. The resulting polynomial in \(a\) has degree \(N-2n\) and leading coefficient \((2^n/n!)^{r-2}/[3(r-3)!]\), since (3) has leading term \(2^n a^n/n!\). A polynomial in \(a\) of degree \(k\) and leading coefficient \(c\) has a generating series with leading pole \(ck!/(1-t)^{k+1}\) at \(t=1\). By (3) the same series is
\[
 \frac{2t(1+t)^{N-1}}{(1-t)^{N+1}}
 \bigl(P_r(u)-O_r(u)/r!\bigr),\qquad u=\frac{4t}{(1+t)^2}.
\]
Now \(1-u=(1-t)^2/(1+t)^2\). Comparing the leading terms gives (7).

For a prescribed multiset of standardized cycles, let the distinct standardized permutations have lengths \(n_i\) and multiplicities \(r_i\), with \(N=\sum_i n_i r_i\). The ordinary shuffles interleave all copies on disjoint labeled alphabets. There are \(N!/\prod_i(n_i!)^{r_i}\) of them and \(1/\prod_i r_i!\) times as many cycle shuffles. Give each family its uniform probability measure and denote the corresponding factorial-moment expectations by \(\mathbb E_O,\mathbb E_C\). If all \(r_i\le2\), the two laws agree on every **peak set**, by the product formula and the two-copy result. Otherwise let \(s=\min\{n_i:r_i\ge3\}\). The first \(s-1\) factorial peak moments agree, and, using \((x)_j=x(x-1)\cdots(x-j+1)\),
\[
   \mathbb E_C (K)_s-\mathbb E_O (K)_s
   =\frac{(-1)^s(s!)^3}{3(N)_{2s}}
       \sum_{i:\,n_i=s}(r_i)_3.                                  \tag{7a}
\]
To see the normalization, in the product of enriched sums extract the degree \(N-2s\) correction to the all-ones partitions. It uses exactly one part \(3\) in one of the shortest eligible groups. Relative to the all-ones leading coefficient in \(a\), this has factor \((r_i)_3(s!)^2/[3\cdot 2^{2s}]\). All these corrections have the same sign, and every other correction loses more degrees. Following the pole comparison just used introduces \(4^s/(N)_{2s}\) after normalizing at \(u=1\). Taking the \(s\)-th derivative contributes \((-1)^s s!\), proving (7a).

## Mean and variance

For \(n\ge2,\ r\ge2\), the peak count \(K\) in a uniform member of \(C_r(\sigma)\) has mean
\[
 \boxed{\displaystyle
 \mu=\frac{(N-n)(N+n-3)/3+(n-1)p}{N-1}.}                         \tag{8}
\]
Thus the mean for two three-cycles of standardized order \(231\) is \(8/5\), and it is \(6/5\) for standardized order \(312\).

Use \((m)_j=m(m-1)\cdots(m-j+1)\) and put \(b=(n-2)/3-p,\ B=(n-1)b/(N-1)\). The variance is
\[
\begin{split}
 \operatorname{Var}(K)={}&\frac{2(N+1)}{45}+\frac{B}{3}-B^2\\
 &+\frac{r(n)_4\{b^2-b/3-2(n+1)/45\}
             +r(r-1)(n)_2^2b^2}{(N)_4}
 +{\bf1}_{n=2}\frac{8r(r-1)(r-2)}{3(N)_4}.                      \tag{9}
\end{split}
\]
For \(r=1\) the distribution is concentrated on \(p\). For \(n=1\) the only cycle shuffle is the identity and has zero peaks.

For a derivation first take a uniform ordinary shuffle. For a word of length \(m\) with \(k\) peaks write \(\beta=(m-2)/3-k\). In \(E_a(m,k)\) the leading coefficient is \(2^m/m!\); relative to that coefficient the coefficients of \(a^{m-2}\) and \(a^{m-4}\), when present, are
\[
 \frac{(m)_2}{4}\beta,\qquad
 \frac{(m)_4}{32}\left(\beta^2-\frac{\beta}{3}-\frac{2(m+1)}{45}\right).
\]
The intervening coefficients vanish. For instance put \(t=e^{-2z}\) in (3). Its pole is exactly \(\cosh(z)^{m-1-2k}/[2\sinh(z)^{m+1}]\). Removing the leading factor \(1/(2z^{m+1})\), its logarithm has coefficients \(\beta\) at \(z^2\) and \(-\beta/6-(m+1)/45\) at \(z^4\). Each polynomial monomial \(a^j\) contributes the single principal-part term \(j!/(2z)^{j+1}\).

The ordinary-shuffle identity sums \(E_a(N,K)\) to \(E_a(n,p)^r\). Dividing by the leading coefficient on each side and equating the terms two degrees lower gives \(\mathbb E((N-2)/3-K)=B\), which is (8). Four degrees lower, equate the second displayed coefficients and include the product of two terms of relative degree \(-2\) from different factors. Solving for the variance gives the first two lines of (9) through the fraction with numerator \(r(n)_4\{b^2-b/3-2(n+1)/45\}+r(r-1)(n)_2^2b^2\). The falling factorials automatically remove absent input coefficients. For \(n\ge3\), (7) transfers both moments to the cycle shuffle. For \(n=2,\ r\ge3\), the second derivative of the difference in (7), divided by \(N!/[r!(n!)^r]\), gives the final term in (9). When \(r=2\) all moments transfer by the half-count theorem.

The general ordinary-shuffle peak distribution is classical. The two models compared in (7) condition on the specific standardized cycle \(\sigma\), which distinguishes them from results on a uniformly random member of a whole conjugacy class. [Gessel–Zhuang, Theorem 4.8](https://arxiv.org/abs/1706.00750) · [Fulman–Kim–Lee, results for fixed cycle type](https://dornsife.usc.edu/jason-fulman/wp-content/uploads/sites/224/2023/06/peakpaper.pdf)

## Left peaks and the extra letter

A left peak is an interior peak or position \(1\) if the word begins with a descent. **For two equal copies of any nontrivial cycle, the exact half-count holds for every prescribed left peak set as well.** For all repeat counts \(r\), replace (3) in (4) by
\[
 E^L_a(n,l)=[t^a]\frac{(4t)^l(1+t)^{n-2l}}{(1-t)^{n+1}},
 \qquad l=\operatorname{lpk}(\sigma).
\]
Both the numerator and the specified basis of left peak functions come from Petersen's left enriched \(P\)-partitions. Gessel and Zhuang explicitly give the ordinary-shuffle left peak algebra. [Petersen, Theorem 4.6](https://arxiv.org/abs/math/0508041) · [Gessel–Zhuang, §4.4](https://arxiv.org/abs/1706.00750)

Indeed the left enriched alphabet puts one extra positive letter \(0\) of weight \(x_0\) before the signed pairs. In (1) every even Adams operation still cancels on any nonempty signed pair. The remaining contribution is the evaluation of \(F_{n,\operatorname{Des}(\sigma)}\) on the sole letter \(0\), with weight \(x_0^j\). It is zero unless the entire input word is increasing. A nontrivial cycle has a descent, so this even term vanishes. Odd Adams operations still raise all individual letter weights to the \(j\)-th power. Applying the same complete homogeneous identity, and using independence of the left peak functions, proves the assertions. This hypothesis is necessary: two copies of a singleton yield only the identity, while their two ordinary interleavings have different left peak sets.

With nontrivial input cycles, the sharp factorial-moment comparisons (7) and (7a) hold unchanged for left peaks. The left enriched polynomial has the same leading coefficient \(2^n/n!\) in \(a\), and its scalar factor \((1+t)^N/(1-t)^{N+1}\) at \(u=4t/(1+t)^2\) has the same leading pole. For example \(231\) and \(312\) both have one left peak. In either two-cycle shuffle the resulting left peak polynomial is \(2u+7u^2+u^3\), despite the differing interior peak distributions computed above.
