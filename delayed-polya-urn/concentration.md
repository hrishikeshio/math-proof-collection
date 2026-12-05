# How much does waiting reduce the randomness in Pólya's urn?

Hrishikesh Huilgolkar · Local research draft

For a delay of exactly two draws the entire limiting distribution has an explicit density, including for three or more colors. [Two-color transform](two-step-density.md) and [elementary multicolor proof](multicolor-density.md).

Start with \(a\) red balls out of \(b\) balls, where \(0<a<b\). At each positive integer time draw a uniform ball, return it, and schedule a new ball of the same color. A draw at time \(i\) with delay \(D\) contributes to the urn before the draw at time \(i+D\). Matjaž Krnc asked for concentration results, including the case of a constant delay. The numerical answer in the original discussion suggested that the limiting fraction becomes increasingly concentrated and approximately normal as the delay grows. The following theorem proves that prediction for constant delays. [Original question and numerical answer](https://mathoverflow.net/questions/347210/)

Put \(p=a/b\). For each fixed \(D\ge1\) the red fraction converges almost surely to a random variable \(Z_D\) of mean \(p\). For fixed initial counts and \(D\to\infty\),
\[
       D\,\operatorname{Var}(Z_D)\longrightarrow C p(1-p),\qquad
       \sqrt D\,(Z_D-p)\ \Longrightarrow\ N(0,Cp(1-p)).
\]
The universal constant is
\[
 C=\int_0^\infty W(u)^2\,du,\qquad
 W(u)=\int_0^\infty e^{-uv-\operatorname{Ein}(v)}\,dv,\qquad
 \operatorname{Ein}(v)=\int_0^1\frac{1-e^{-vy}}{y}\,dy .
\]
In particular the characteristic width is \(D^{-1/2}\). There is also an explicit finite-\(D\) exponential concentration bound below. For genuinely random independent delays, the final section proves almost sure convergence for every distribution on the positive integers, including distributions with infinite mean.

## Exact influence of a single draw

Write \(X_i=1\) for a red draw and zero otherwise, \(S_n=\sum_{i\le n}X_i\), \(S_0=0\), and \(q_i=\mathbb E[X_i\mid X_1,\ldots,X_{i-1}]\). Then
\[
                 q_i=\frac{a+S_{(i-D)_+}}{b+(i-D)_+}.
\]
Define a deterministic kernel and its moments by
\[
 g_D(t)=\exp\left(-\sum_{\ell=1}^{D-1}\frac{1-t^\ell}{\ell}\right),
             \qquad w_{D,i}=\int_0^1t^{b+i-1}g_D(t)\,dt .
\]
In this section abbreviate \(w_{D,i}\) to \(w_i\). The weights satisfy
\[
              (b+i)(w_i-w_{i+1})=w_{i+D},\qquad
                         (b+i)w_i\longrightarrow1 .
\]
Indeed \(-((1-t)g_D(t))'=t^{D-1}g_D(t)\), so the first identity is integration by parts. The second follows from continuity and \(g_D(1)=1\). Also \(0<w_i\le1/(b+i)\).

Put \(B_i=S_i-ip\) and \(\varepsilon_i=X_i-q_i\). The latter are bounded martingale differences. For \(n\ge D\), summation by parts gives
\[
 \sum_{i=1}^n w_i\varepsilon_i
      = w_n B_n+\sum_{i=n-D+1}^{n-1}(w_i-w_{i+1})B_i.                 \tag{1}
\]
In fact \(q_i-p=B_{i-D}/(b+i-D)\) for \(i>D\), and this term cancels the earlier differences by the weight identity. The last sum in (1) is \(O_D(1/n)\), since \(|B_i|\le i\) and \(w_i-w_{i+1}\le1/((b+i)(b+i+D))\). The martingale on the left converges almost surely and in \(L^2\), as \(\sum w_i^2<\infty\). Its limit equals that of \(B_n/(b+n)\). Thus the empirical red fraction and the actual urn fraction have the same limit, namely
\[
                     Z_D=p+\sum_{i\ge1}w_i\varepsilon_i.
\]
This also proves \(\mathbb E Z_D=p\). Conditional on the past, the range of each centered increment has length \(w_i\). The conditional Hoeffding bound and optimization of its exponential parameter give, for \(z>0\),
\[
            \Pr(|Z_D-p|\ge z)\le2\exp\left(-\frac{2z^2}{\sum_iw_i^2}\right).
\]
At \(D=1\) the weights reduce to \(1/(b+i)\), the usual Pólya martingale coefficients.

## The exact variance when the delay is two

For one initial ball of each color the numerical answer in the source found a limiting variance close to \(0.06606\). Its exact value is
\[
            \operatorname{Var}(Z_2)=\frac14-\frac1{2e}
                 =0.0660602794\ldots .
\]
For general initial counts it equals \(p(1-p)\) times
\[
              \frac1{2e}\int_0^1 e^t t^{b-2}
                            \bigl((b-1)(1-t)+t^2\bigr)\,dt .
\]

To prove this let \(v_n=\mathbb E B_n^2/(p(1-p))\), where \(B_n=S_n-np\) as above. Every \(X_n\) has distribution \(\mathrm{Bernoulli}(p)\), and for \(n\ge2\) we have \(q_n-p=B_{n-2}/(b+n-2)\). Expand \(B_n^2=(B_{n-1}+X_n-p)^2\) and use
\[
 2\mathbb E[B_{n-1}B_{n-2}]
   =\mathbb E B_{n-1}^2+\mathbb E B_{n-2}^2-p(1-p).
\]
It follows that \(v_0=0,\ v_1=1\), and
\[
 (b+n-2)v_n=(b+n-1)v_{n-1}+v_{n-2}+b+n-3,\qquad n\ge2 .
\]
Multiplication by \(z^n\) and summation give, for \(F(z)=\sum_{n\ge0}v_nz^n\),
\[
 z(1-z)F'(z)+(b-2-bz-z^2)F(z)
          =\frac{(b-1)z}{1-z}+\frac{z^3}{(1-z)^2}.
\]
After division by \(z(1-z)\), the integrating factor is \(e^z z^{b-2}(1-z)^3\). Hence
\[
 (1-z)^3 F(z)=e^{-z}z^{2-b}\int_0^z
                 e^t t^{b-2}\bigl((b-1)(1-t)+t^2\bigr)\,dt .
\]
The right side is entire after removing the singularity at zero. Expanding at \(z=1\) shows that \(v_n/n^2\) tends to half its value there. Since \(B_n/n\to Z_2-p\) almost surely and in \(L^2\), this is exactly \(\operatorname{Var}(Z_2)/(p(1-p))\). At \(b=2\) an antiderivative of the integrand is \(e^t(t^2-3t+4)\), giving the stated value.

## How quickly a given run approaches its limit

Let \(P_n=(a+S_n)/(b+n)\) include the \(D-1\) most recent scheduled balls, and fix \(n\ge2D\). Conditional on the observed history,
\[
 \Pr\left(|Z_D-P_n|\ge z+\frac{3D}{b+n}\,\middle|\,X_1,\dots,X_n\right)
                       \le 2e^{-2(b+n)z^2}\qquad(z>0).
\]
The actual fraction before the next draw differs from \(P_n\) by at most \((D-1)/(b+n)\), so the same bound holds for it with \(4D/(b+n)\) in the threshold. To see the estimate, \(1-g_D(t)\le(D-1)(1-t)\) gives
\[
 0\le (b+n)^{-1}-w_n\le\frac{D-1}{(b+n)(b+n+1)} .
\]
Using this and the last sum of (1), the finite martingale \(p+\sum_{i\le n}w_i\varepsilon_i\) differs from \(P_n\) by at most \(3D/(b+n)\). The tail Hoeffding bound uses \(\sum_{i>n}w_i^2\le1/(b+n)\).

The width \(n^{-1/2}\) is sharp in mean square for each fixed \(D\):
\[
       n\,\mathbb E[(Z_D-P_n)^2]\longrightarrow \mathbb E[Z_D(1-Z_D)]>0 .
\]
Indeed, the martingale tail has second moment \(\sum_{i>n}w_i^2\mathbb E[q_i(1-q_i)]\), where \(n\sum_{i>n}w_i^2\to1\) and \(q_i\to Z_D\) almost surely. The deterministic \(O_D(1/n)\) remainder is negligible on multiplying the root mean square by \(\sqrt n\). Finally \(\operatorname{Var}(Z_D)\le p(1-p)\sum_iw_i^2\le p(1-p)/b\), by \(\mathbb E q_i=p\) and concavity of \(q(1-q)\). This proves strict positivity of the limit.

## Large delays

If \(i/D\to u>0\), the change of variables \(t=1-v/D\) gives
\[
                         D w_{D,i}\ \longrightarrow\ W(u).
\]
For fixed \(v\), the exponent \(\sum_{\ell<D}(1-(1-v/D)^\ell)/\ell\) converges to \(\operatorname{Ein}(v)\) by Riemann summation, with a removable singularity at the lower endpoint. The integrand has the following uniform majorant. Since \(\sum_{\ell<D}1/\ell\ge\log D\) and \(\sum_{\ell<D}t^\ell/\ell\le-\log(1-t)\),
\[
 g_D(t)\le\min(1,1/(D(1-t))),\qquad
 D w_{D,i}\le B(i/D),\quad
 B(u)=\int_0^\infty e^{-uv}\min(1,1/v)\,dv .
\]
Here \(t^{b+i-1}\le e^{-iv/D}\) on the substituted interval, where the \(i\) in the exponent is the positive integer draw index. For \(0<u\le1\), splitting at \(v=1,1/u\) gives \(B(u)=O(1+|\log u|)\); for \(u\ge1\), \(B(u)\le1/u\). Its square is integrable. Extend \(D w_{D,i}\) constantly to \(( (i-1)/D,i/D]\); since \(B\) decreases it dominates these extensions. Consequently
\[
                   D\sum_{i\ge1} w_{D,i}^2\longrightarrow C,\qquad
                   \sqrt D\,\max_i w_{D,i}=O((1+\log D)/\sqrt D).
\]
The constant is positive and finite. For instance \(1<C\le\pi^2/4\). To see these bounds, \(1-e^{-v}<v\) gives \(\operatorname{Ein}(v)<v\), while \(e^v\ge1+v\) gives \(\operatorname{Ein}'(v)=(1-e^{-v})/v\ge1/(1+v)\), so \(e^{-\operatorname{Ein}(v)}\le1/(1+v)\). Squaring the integrals and integrating in \(u\) gives the lower bound \(\int_0^\infty(1+u)^{-2}du=1\) and the upper bound
\[
 \int_0^\infty\!\int_0^\infty
  \frac{dv\,dw}{(1+v)(1+w)(v+w)}
   =\int_0^\infty\frac{\log v}{v^2-1}\,dv=\frac{\pi^2}{4}.
\]
The last integral is twice its integral over \((0,1)\) by inversion. Expanding \(1/(1-v^2)\) there gives the sum over odd reciprocal squares.

It remains to control the conditional variances. For every \(u>0\) other than \(u=1\), \(q_{\lceil Du\rceil}\to p\) in \(L^1\). On \(0<u<1\) it already equals \(p\). For the induction step, if \(m/D\to t>0\), then
\[
 \mathbb E\left|\frac{a+S_m}{b+m}-p\right|
 \le\frac{\sqrt m+\sum_{i\le m}\mathbb E|q_i-p|}{b+m}.
\]
The first term uses orthogonality of the \(\varepsilon_i\). If the convergence for \(q_{\lceil Dz\rceil}\) holds for almost every \(z\le t\), bounded convergence for the step functions in \(z\) makes the right side tend to zero. Taking \(m=\lceil Du\rceil-D\) advances the assertion by one unit interval. The same argument covers fixed integer boundaries \(u>1\).

Using the square-integrable majorant again,
\[
              D\sum_i w_{D,i}^2q_i(1-q_i)\longrightarrow Cp(1-p)
                       \quad\hbox{in }L^1 .
\]
Taking expectations gives the variance equivalent. For the distributional limit first truncate to \(i\le AD\) with \(A>1\) fixed. The predictable variance converges to \(p(1-p)\int_0^A W(u)^2du\), and the largest possible increment goes to zero. The martingale central limit theorem therefore gives a centered normal limit with that variance. The discarded tail after multiplication by \(\sqrt D\) has second moment bounded by \(\int_A^\infty B(u)^2du+o(1)\), which goes to zero as \(A\to\infty\). This proves the asserted Gaussian law.

## Independent random delays of any size

Suppose now the delays \(D_i\) are positive, finite, independent and identically distributed, independently of the random choices of parents. The actual red fraction and the fraction \(P_n=(a+S_n)/(b+n)\) including all pending balls converge almost surely to the same random variable of mean \(p\), without any moment condition on the delays.

Include the full delay schedule in the initial information, and write \(\mathcal F_n\) for that information together with the draws through time \(n\). Just before draw \(n+1\), there are \(b+n\) balls counting the pending ones. Let \(H_n\) be the number still pending and \(A_n\) the red fraction among the active balls. Then \(|P_n-A_n|\le H_n/(b+n)\).

Give every one of these \(b+n\) balls its own tag and let all later copies inherit the tag of their parent. Conditional on \(\mathcal F_n\), each active tag has the same probability of appearing on a given future copy, and that probability is at least as large as for any one currently pending tag. To see this, compare an active root and a pending root. The active root itself remains available at every later draw, while the pending root contributes to the choice only after activation. Every copy made after time \(n\) has a scheduled activation independent of its tag. By induction the expected number of eligible copies of the active tag is therefore at least that of the pending tag before each draw, and division by the deterministic eligible population proves the comparison. For two active roots the same argument gives equality.

At any later time \(m\ge n\), the conditional expected fractions of tags among *all* \(b+m\) balls sum to one. The \(H_n\) pending-root weights are each at most every active-root weight. Their aggregate is thus at most \(H_n/(b+n)\). The remaining weights are equal on active roots, proving
\[
 \left|\mathbb E[P_m\mid\mathcal F_n]-A_n\right|\le H_n/(b+n),
 \qquad \left|\mathbb E[P_m\mid\mathcal F_n]-P_n\right|\le 2H_n/(b+n).
\]
Since \(0\le P_m\le1\), choose a subsequence tending weakly in \(L^2\) to some \(Z\). For each fixed \(n\), pass to this weak limit in the last inequality: testing its upper and lower bounds on indicators of \(\mathcal F_n\)-events yields the same bounds for \(\mathbb E[Z\mid\mathcal F_n]-P_n\). The martingale \(\mathbb E[Z\mid\mathcal F_n]\) converges almost surely. Meanwhile for any fixed \(K\) the last \(K\) draws account for at most \(K\) pending balls, so
\[
 H_n\le K+\sum_{i=1}^n{\bf1}_{D_i>K}.
\]
The strong law followed by \(K\to\infty\) gives \(H_n/n\to0\) almost surely. Both \(P_n\) and \(A_n\) converge to the martingale limit. Conditional on the entire schedule, the original \(b\) roots have symmetric expected descendant weights, so \(\mathbb E P_n=a/b\). Bounded convergence proves the mean claim. The same proof applies to any deterministic delay schedule for which \(H_n=o(n)\).

There is also a finite-time mean-square estimate. Write \(Z\) for the actual limit, \(M_n=\mathbb E[Z\mid\mathcal F_n]\), and \(J_i\) for the number of active balls just before draw \(i\). For a fixed finite horizon \(m\ge i\), the change in its conditional prediction when draw \(i\) is revealed is precisely the future expected weight of ball \(i\) multiplied by \(X_i-q_i\). Indeed, after time \(i\) the expected weights of all \(b+i\) roots depend only on the delay schedule; only the last root's color has just been revealed. Its weight is at most \(1/J_i\), since each of the \(J_i\) older active balls has at least its weight. Passing to the limit \(m\to\infty\) gives \(|M_i-M_{i-1}|\le1/J_i\).

Choose any fixed \(K\) with \(\Pr(D_1\le K)\ge1/2\). For \(i>K\), \(J_i\) is at least \(b\) plus the number of delays at most \(K\) among the first \(i-K\). A binomial lower-tail bound gives \(\mathbb E[J_i^{-2}]=O_K(i^{-2})\): outside an event of probability \(O(e^{-c(i-K)})\) this binomial count is at least \((i-K)/4\). Orthogonality gives \(\mathbb E[(Z-M_n)^2]=O_K(1/n)\). Let \(h_n=\mathbb E H_n=\sum_{\ell=1}^{n}\Pr(D_1>\ell)\). The pending indicators are independent, so \(\mathbb E H_n^2\le h_n+h_n^2\). Combining the conditional prediction bound with the martingale estimate yields
\[
   \mathbb E[(Z-P_n)^2]+\mathbb E[(Z-A_n)^2]
                    =O_K\left(\frac1n+\frac{h_n^2}{n^2}\right).
\]
Here \(b\) is fixed. In particular the bound is \(O(1/n)\) whenever \(h_n=O(\sqrt n)\); finite mean delay suffices.

**A large mean delay alone need not concentrate the limit.** Give delay 1 probability \(1-\delta\), with the remaining probability on any positive integer delays. For \(\delta\le1/2\) one may use \(K=1\) in the last estimate, with constants uniform in the remaining delay law, and \(h_n\le n\delta\). On the event that the first \(n\) delays all equal 1, couple the draws through \(n\) with those of an ordinary Pólya urn so their fractions \(P_n\) coincide. For fixed \(n\) this event has probability tending to one as \(\delta\to0\). The uniform root-mean-square bound \(O(n^{-1/2}+\delta)\), followed by \(n\to\infty\), now proves convergence in distribution of \(Z\) to the ordinary limit \(\mathrm{Beta}(a,b-a)\). For example take \(\delta=M^{-1/2}\) and put the remaining mass at delay \(M\). The mean delay grows like \(\sqrt M\), yet the limiting red fraction approaches a distribution with strictly positive variance. The constant-delay Gaussian concentration theorem therefore depends on more than the numerical value of the mean delay.

The random-delay argument gives convergence; the variance equivalent and the Gaussian limit above concern increasing deterministic delays. Literature searches for delayed reinforcement located the source's numerical discussion and work on other urn protocols, including simultaneous batches of draws before updating the urn. I found no previous formula for these delay-dependent influence weights or the large-delay variance in the sources checked. [Source discussion](https://mathoverflow.net/questions/347210/) · [A related batch-updated urn model](https://doi.org/10.1007/s10959-024-01366-w)

## Geometric waiting times retain positive variance

Suppose the delays have the geometric distribution on \(1,2,\ldots\) with mean \(L\). For every fixed initial urn with \(0<a<b\), its limiting red fraction satisfies
\[
                       \liminf_{L\to\infty}\operatorname{Var}(Z_L)>0 .
\]
This addresses the geometric family used in the simulation in the original question. In particular, taking the geometric mean wait to infinity and taking a deterministic wait to infinity have different outcomes.

Put \(N=\lfloor\sqrt L\rfloor\). Observe the urn just before draw \(3N\), after the reinforcements then due have entered. Consider the event that exactly one ball has entered, from a draw \(s\le N/2\) whose delay lies between \(N\) and \(3N/2\). Its arrival time \(s+D_s\) is at most \(2N\). The admissible cases for \(s\) are disjoint. For each case require that every other draw \(j<3N\) have delay exceeding \(3N-j\). The schedule event therefore has probability at least
\[
 \lfloor N/2\rfloor\Pr(N\le D\le 3N/2)
       (1-1/L)^{\binom{3N}{2}}
                \longrightarrow \tfrac14 e^{-9/2}.
\]
On this event, condition also on the returning ball being red, an event of probability \(p=a/b\). Write \(p_1=(a+1)/(b+1)>p\). Conditional on the indicated schedule and color, all draws other than \(s\) before the reinforcement are independent Bernoulli draws of mean \(p\). Those at and after its arrival are independent Bernoulli draws of mean \(p_1\). These are precisely the \(3N-2\) pending balls, and at least \(N\) of them came from the latter group. Their average consequently exceeds \(p+(p_1-p)/4\) with probability tending to one, uniformly in the possible arrival time, by the variance bound for an average of independent Bernoulli variables. The active red fraction equals \(p_1\).

Condition now on the observational history, which records past colors and arrivals while leaving future arrival times unrevealed. All pending balls have independent geometric remaining times by memorylessness. Future sampling is color-blind. Trace any future ball back to its ancestor among the balls active or pending at the observation time. Each currently active unit has the same expected descendant weight as every other currently active unit. The pending units likewise have equal expected weights within their class since their remaining delays are exchangeable. Thus the conditional expectation of any future total red fraction (active plus pending) is a convex combination of the two present class averages. Taking the limit gives the same statement for \(\mathbb E[Z_L\mid\text{history}]\). For positive real initial masses, the active weights are proportional to their masses, by the same uniform sampling argument.

The event above where both averages exceed \(p+(p_1-p)/4\) has limiting lower probability at least \(p e^{-9/2}/4\), and is measurable in that history. Since \(\mathbb E Z_L=p\), conditional Jensen's inequality yields the explicit positive lower bound
\[
 \liminf_{L\to\infty}\operatorname{Var}(Z_L)
 \ \ge\ \frac{p e^{-9/2}}4\left(\frac{p_1-p}4\right)^2 .
\]
