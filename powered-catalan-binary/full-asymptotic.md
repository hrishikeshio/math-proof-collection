# A multiplicative asymptotic for the powered Catalan numbers

Hrishikesh Huilgolkar · Local research manuscript

Let \(a_n\) count permutations of \(n\) letters avoiding \(1\!-\!23\!-\!4\). The pattern consists of four increasing entries, with the middle two adjacent. Elizalde asked for the precise asymptotic behavior of \(a_n\) in Section 7 of his paper. Callan proved a recurrence identifying \(a_n\) with the powered Catalan numbers. Cervetti later asked for a closed expression for their generating function. [Elizalde, Sections 6–7](https://arxiv.org/pdf/math/0505254) · [Callan's recurrence and bijection](https://arxiv.org/pdf/1008.2375) · [Cervetti, Section 6](https://arxiv.org/pdf/2103.00246) · [OEIS A113227](https://oeis.org/A113227)

Write \(w=W(n/e)\), the positive solution of \(we^w=n/e\), and \(h=n/w\). Then

\[
\boxed{\displaystyle
 a_n\sim
 \frac{\exp(h-2)}{\sqrt{2\pi}\,h^{3/2}\sqrt{1+w}}
 \left(\frac{h}{e}\right)^n.}                                         \tag{1}
\]

Equivalently, if \(T_n(c)=\sum_k{n\brace k}c^k\) is the Touchard polynomial, then
\[
a_n\sim \frac{e^{e-2}}{\sqrt{2\pi}\,h^{3/2}}\, T_n(e).
\]

## Solve the production recurrence

Callan's recurrence counts \(a_n\) by walks of \(n-1\) steps from level 1. From level \(j\) there is one step to \(j+1\), and \(i\) colors for a step to each \(1\le i\le j\). Let \(G_j(z)\) count walks by length, initially at \(j\). Then

\[
G_j=1+zG_{j+1}+z\sum_{i=1}^j iG_i,\qquad
A(z)=\sum_{n\ge0}a_nz^n=1+zG_1.
\]

Define formal power series
\[
P_m(z)=\prod_{i=0}^{m-1}(1-iz)^{-1},\qquad
Q_j(z)=\sum_{k\ge0}\frac{P_{j+k}(z)}{k!},\qquad j\ge0.
\]
Every coefficient converges absolutely. For each fixed \(d\), the coefficient of \(z^d\) in \(P_m\) is bounded by \(\binom{m+d}{d}m^d\). All \(Q_j\) have constant term \(e\).

From \(P_m-P_{m-1}=(m-1)zP_m\) we obtain
\[
Q_j-Q_{j-1}=z\bigl((j-1)Q_j+Q_{j+1}\bigr),\qquad j\ge1.
\]
Put \(D=Q_0-zQ_1\). The \(j=1\) identity gives \((1-z)Q_1=D+zQ_2\). For \(j\ge2\), the displayed recurrence is exactly the difference between two successive walk equations. Hence \(G_j=Q_j/D\) satisfies the equations at every level. Their coefficients are uniquely determined by induction on the number of steps, giving
\[
\boxed{\displaystyle A(z)=\frac{Q_0(z)}{Q_0(z)-zQ_1(z)}.}              \tag{2}
\]

## An exact positive moment sequence

Write \(b_m=[z^m]Q_1\). For \(m\ge1\) we have
\[
b_m=\sum_{j\ge1}j^m\frac{j^j}{(j!)^2}\,L_j,\qquad
L_j=\sum_{\ell\ge0}\frac{(-1)^\ell}{\ell!}
                  \frac{j^\ell j!}{(j+\ell)!}.                        \tag{3}
\]
Indeed, for \(k\ge1\) the partial fraction at \(z=1/j\) of \(P_{k+1}\) has numerator \((-1)^{k-j}j^{k-1}/((j-1)!(k-j)!)\), for \(1\le j\le k\). Multiply by \(j^m/k!\), set \(k=j+\ell\), and sum. Absolute convergence of the interchange follows by bounding the \(\ell\)-sum in absolute value by \(e\) and summing \(j^{m+j}/(j!)^2\). For \(m=0\) one adds the contribution 1 from \(k=0\), equivalent to an atom of mass 1 at \(j=0\).

The alternating terms defining \(L_j\) have strictly decreasing absolute values, so \(0<L_j\le1\). Each term tends to \((-1)^\ell/\ell!\) as \(j\to\infty\), with absolute value at most \(1/\ell!\). Consequently \(L_j\to e^{-1}\). Formula (3) gives log-convexity of \(b_m\) by Cauchy–Schwarz. Moreover, Stirling's formula gives
\[
\frac{j^j}{(j!)^2}L_j
  \sim \frac{e^{-1}}{\sqrt{2\pi j}}\,\frac{e^j}{j!}.                  \tag{4}
\]

## The saddle of the positive sum

Set \(S_m=\sum_{j\ge1}j^m e^j/j!=e^eT_m(e)\), for \(m\ge1\), using the exponential generating function \(\exp(e(e^t-1))\). Write \(w_m=W(m/e)\) and \(h_m=m/w_m\). Under weights proportional to \(j^m e^j/j!\), the integers \(j\) concentrate near \(h_m\). More explicitly,
\[
S_m\sim
\frac{\exp(h_m)}{\sqrt{1+w_m}}\left(\frac{h_m}{e}\right)^m,\qquad
\mathbb E[j^{-s}]\sim h_m^{-s}\quad\text{for each fixed }s\ge0.       \tag{5}
\]

Here are details of the discrete saddle estimate. Stirling's formula expresses the summand as \((2\pi j)^{-1/2}\exp(\Phi_m(j))(1+O(1/j))\), with
\[
\Phi_m(t)=m\log t-t\log t+2t,\qquad
\Phi_m'(h_m)=0,\qquad
\Phi_m''(h_m)=-(1+w_m)/h_m.
\]
Write \(\sigma=\sqrt{h_m/(1+w_m)}\). For \(|j-h_m|\le\sigma\log m\), Taylor expansion gives \(\Phi_m(j)=\Phi_m(h_m)-(j-h_m)^2/(2\sigma^2)+o(1)\) uniformly, since \(\Phi_m'''(t)=O((1+w_m)/h_m^2)\) on \([h_m/2,2h_m]\). As \(\sigma\to\infty\), the discrete Gaussian sum here is asymptotic to \(\sqrt{2\pi}\sigma\). On the remainder of \([h_m/2,2h_m]\) uniform strict concavity gives an exponential loss of at least \(\exp(-c\log^2 m)\) relative to the maximum. Outside that interval and up to \(j=m\), monotonicity gives a loss \(\exp(-c'm)\) by evaluating \(\Phi_m\) at either endpoint. From \(j=m\) onward, the successive-term ratio is at most \(e^2/(m+1)\). This proves the sum estimate and also controls all the discarded terms after multiplication by \(j^{-s}\). Since \(j/h_m\to1\) uniformly in the central window, the expectation estimate follows. In particular \(S_{m-1}/S_m\sim 1/h_m\).

Combining (3)–(5) yields
\[
b_m\sim \frac{e^{-1}}{\sqrt{2\pi h_m}}S_m,\qquad
\frac{b_{m-1}}{b_m}\sim\frac1{h_m}.                                  \tag{6}
\]
For the first equivalence, finitely many small \(j\) contribute negligibly, and (4) holds uniformly for all remaining \(j\) beyond any prescribed cutoff. For the second, use \(h_{m-1}/h_m\to1\) and (5).

## Division preserves the leading term

Let \(d_i=[z^i]D\), so \(d_0=e\). We have \(d_m=o(b_m)\) as \(m\to\infty\). To see this, for \(m>0\)
\[
[z^m]Q_0=\sum_{k\ge0}\frac{[z^m]P_{k+1}}{(k+1)!}.
\]
The corresponding sum for \(b_m\) uses denominator \(k!\). For fixed \(K\), the terms \(k<K\) in either sum have at most exponential growth times a polynomial in \(m\) and are \(o(b_m)\) by (6). For \(k\ge K\) the extra factor \(1/(k+1)\) is at most \(1/(K+1)\). Let \(K\) grow, and use \(b_{m-1}=o(b_m)\) for the term from \(zQ_1\).

We next show
\[
\sum_{i=1}^m |d_i| b_{m-i}=o(b_m).                                   \tag{7}
\]
We have \(|d_i|\le Cb_i\) for a fixed \(C\). For \(2\le i\le m-2\), log-convexity gives \(b_i b_{m-i}\le b_2 b_{m-2}\), so their total is \(O(mb_{m-2})=o(b_m)\) by (6). The terms \(i=1,m-1\) are \(O(b_{m-1})\), and the last term is \(o(b_m)\).

Let \(f_m=[z^m](Q_1/D)\). The coefficient recurrence \(e f_m=b_m-\sum_{i=1}^m d_i f_{m-i}\) implies \(|f_m|\le C' b_m\) by induction. Indeed, beyond a fixed index the sum in (7) is at most \(eb_m/2\), so one can take \(C'\ge2/e\) large enough to cover the initial indices. Now (7) gives \(f_m\sim b_m/e\). Hence
\[
a_n=f_{n-1}\sim\frac{e^{-2}}{\sqrt{2\pi}\,h_n^{3/2}}S_n
\]
by (6), \(S_{n-1}/S_n\sim1/h_n\), and \(h_{n-1}/h_n\to1\). Substitution of (5) proves (1).

The [direct peak-counting argument](logarithmic-asymptotic.md) gives the scale \(\log T_n(e)\) independently from the same walk rule. The formal quotient (2) determines the multiplicative correction.

## A finite-polynomial equivalent

With \(T_m(x)=\sum_{k=0}^m {m\brace k}x^k\), the same result has the form

\[
 a_{n+2}\sim \frac{e^{e-2}}{\sqrt{2\pi}}\sqrt{T_n(e)T_{n+1}(e)}.
\]

Both factors on the right are classical polynomials given by finite sums. To obtain this formula directly, set \(M_n=\sum_{j\ge0}j^n e^j/j!=e^e T_n(e)\) and give the integer \(j\) probability proportional to \(j^n e^j/j!\). Its mean \(m_n=M_{n+1}/M_n\) tends to infinity. Its variance is at most its mean. Indeed, writing \(w_j=j^n e^j/j!\), the inequality \(w_i(j+1)w_{j+1}\le (i+1)w_{i+1}w_j\) for \(i\le j\) follows from \(i(j+1)\le(i+1)j\). Multiplying the difference by \(j-i\) and summing over both indices gives \(M_nM_{n+2}-M_{n+1}^2\le M_nM_{n+1}\).

Since \((\sqrt j-\sqrt{m_n})^2\le(j-m_n)^2/m_n\), the mean square of the left-hand difference is at most one. Expanding it yields \(0\le1-\mathbb E[\sqrt j]/\sqrt{m_n}\le1/(2m_n)\). Thus the sum \(\sum_j\sqrt j\,w_j\) is asymptotic to \(\sqrt{M_nM_{n+1}}\). Applying the Stirling weight estimate (4) and the coefficient division to \(a_{n+2}\) gives the formula above. [Dobiński sum and finite Touchard formula, Paris, equations (1.1) and (1.3)](https://arxiv.org/pdf/1606.07883#page=1)

R. B. Paris independently evaluated the large-degree asymptotic of the positive-argument Touchard polynomials. With \(x=e\), his Theorem 1 gives the ordinary-moment estimate in (5). At index \(t\), put \(w=W(t/e)\), \(h=t/w\). For the leading exponent \(h+t(\log h-1)\), differentiation gives \(\log h\), since \(h'=1/(1+w)\). Consequently \(T_{n-i}(e)/T_n(e)\sim h_n^{-i}\) for each fixed \(i\), by comparing the leading terms at the two indices. Using \(i=1,2\) in the finite-polynomial formula recovers (1), including its leading constant. [Paris, Theorem 1 and its account of the earlier leading term](https://arxiv.org/pdf/1606.07883#page=8)

## Prior work checked

Elizalde's Proposition 6.1 supplies upper and lower coefficient bounds and his Section 7 asks for the precise asymptotic. Callan supplies the production recurrence used above. Sergei N. Gladkovskii recorded a continued fraction in OEIS in 2012. The official OEIS data, revision 104 of August 12, 2026, contains that continued fraction and no conjectural asymptotic formula. [Elizalde](https://arxiv.org/pdf/math/0505254) · [Callan](https://arxiv.org/pdf/1008.2375) · [Official OEIS entry source](https://github.com/oeis/oeisdata/blob/main/seq/A113/A113227.seq)

Beaton, Bouvel, Guerrini and Rinaldi developed enumerative models for the sequence. Cervetti gave a generating tree and discussed the generating function, and Frosini, Guerrini and Rinaldi subsequently studied an underdiagonal-path model. A search under the sequence number, the permutation and inversion-sequence descriptions, and the terms Bessel, Touchard and Lambert did not locate an earlier multiplicative equivalent. This is a literature-search finding, and the prior methods above retain their original attribution. [Beaton et al.](https://arxiv.org/abs/1808.04114) · [Cervetti](https://arxiv.org/abs/2103.00246) · [Frosini et al.](https://www.mdpi.com/2227-7390/13/3/517)

Duchi, Guerrini and Rinaldi gave a generating tree and a direct bijection between these permutations and valley-marked Dyck paths. [Generating tree and bijection](https://www.irif.fr/~duchi/av-fi.pdf)
