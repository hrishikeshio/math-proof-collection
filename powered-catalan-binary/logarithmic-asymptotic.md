# Powered Catalan numbers on the Bell-number scale

Hrishikesh Huilgolkar · Local research note

Let \(a_n\) count permutations on \(n\) letters avoiding \(1\!-\!23\!-\!4\). The forbidden configuration is an increasing subsequence of length four whose middle entries are adjacent in the permutation. David Callan identified this sequence with the powered Catalan numbers. Sergi Elizalde asked for its precise asymptotic behavior. His Proposition 6.1 gives coefficientwise bounds with exponential generating functions involving \(e^{2e^z}\) and \(e^{4e^z}\), respectively. We determine the parameter between 2 and 4 at the scale \(n/\log n\). [Elizalde, Sections 6–7](https://arxiv.org/pdf/math/0505254) · [Callan's recurrence](https://arxiv.org/pdf/1008.2375) · [OEIS A113227](https://oeis.org/A113227)

Write \(W(t)e^{W(t)}=t\) for \(t>0\), and let \(h=n/W(n/e)\). Then

\[
\boxed{\quad\log a_n=n\log h-n+h+O(\sqrt{n\log n}).\quad}                 \tag{1}
\]

With \(T_n(c)=\sum_{j=0}^n {n\brace j}c^j\) denoting the Touchard polynomial and \(B_n=T_n(1)\) the Bell number, this implies

\[
\log a_n=\log T_n(e)+O(\sqrt{n\log n}),\qquad
\lim_{n\to\infty}\frac{\log n}{n}\log\frac{a_n}{B_n}=1.
\]

## Count by the highest level

Callan's recurrence represents \(a_n\) as the number of colored walks of \(n-1\) steps starting at level 1. From level \(j\) one can rise to \(j+1\) in one way, or go to any level \(i\le j\) in \(i\) ways. Write \(a_{n,H}\) for the count of those walks whose highest level is exactly \(H\), with \(1\le H\le n\). Define

\[
\Phi_n(H)=n\log H-H\log H+2H.
\]

We first bound the count at a given peak. In the walk generating functions each step has weight \(1/L\), in addition to its number of colors. Set \(L=H+4\sqrt H\) and \(L'=H+2\sqrt H\).

Let \(F_j\) be the sum of the weights of walks from \(j\) that stop upon their first visit to \(j+1\). A step from \(j\) to \(i\le j\) must be followed by passages through \(i+1,\ldots,j\) before the walk can try the upward step again. Repeating such excursions and finally stepping to \(j+1\) gives

\[
F_j=\left(L-j-\sum_{i=1}^{j-1}i\,F_iF_{i+1}\cdots F_{j-1}\right)^{-1}.
\]

For \(1\le j<H\), induction gives \(F_j\le (L'-j)^{-1}\). Indeed each previously bounded \(F_i\) is at most \(1/(2\sqrt H)\), and the sum in the denominator is at most
\[
H\sum_{\ell\ge1}(2\sqrt H)^{-\ell}\le\sqrt H.
\]
This also establishes convergence of the excursion sum used at each stage. The first passage from 1 to \(H\) has weight at most \(\prod_{j=1}^{H-1}(H-j)^{-1}=1/(H-1)!\).

To bound the suffix starting at \(H\), set
\[
U_0=1,\qquad U_j=\prod_{i=1}^j(1-i/L')^{-1}.
\]
The identity \(L'U_j=L'+\sum_{i=1}^j iU_i\) follows by telescoping. Also \(U_{j+1}/U_j\le L'/(L'-H)\le L-L'\) for \(j<H\). Thus, for \(V_j=(L/L')U_j\),
\[
V_j\ge 1+\frac1L\left(\sum_{i=1}^j iV_i+
                 {\bf1}_{j<H}V_{j+1}\right)
\]
where the last summand is omitted at \(j=H\). Induction by the allowed length shows that \(V_j\) bounds the total weight of all finite walks confined to levels \(1,\ldots,H\) starting at \(j\). In particular,
\[
V_H\le (L/L')\,\frac{(H+1)^H}{H!}.
\]

Decompose at the first visit to \(H\), extract the contribution of walks of exactly \(n-1\) steps, and apply Stirling's estimate to both factorials. Uniformly in \(H\),
\[
\log a_{n,H}\le \Phi_n(H)+O\bigl(n/\sqrt H+\log(2H)\bigr).               \tag{2}
\]
For small \(H\) it is helpful to retain the unexpanded bound \(a_{n,H}\le L^{n-1}V_H/(H-1)!\).

## Matching walks near the optimal peak

Let \(H\) be an integer nearest to \(h\). The equation \(n=h(\log h-1)\) gives \(n=H(\log H-1)+O(\log H)\). Take \(K=H-\lceil10\sqrt H\rceil\), which is positive for large \(n\). Use walks with the following shape. Rise from 1 to \(H\), allowing arbitrary holds at each level \(1,\ldots,K\). Hold at \(H\) for any remaining time. Then take an arbitrary weakly decreasing sequence of levels in \(1,\ldots,K\), including the possibility of an empty sequence. The first visit to \(H\) and the last visit to \(H\) identify the two ends of the plateau even when it contains zero holds.

Each level \(j\le K\) can appear any number of times independently in the pre-peak holds and the post-peak sequence. Let \(S\) be the sum of the corresponding \(2K\) independent geometric random variables, the two at level \(j\) having distribution \(\Pr(G_j=d)=(1-j/H)(j/H)^d\), \(d\ge0\). There are \(H-1\) forced uncolored rises and \(n-H\) remaining steps. An unused step contributes \(H\) colors from a hold at the peak. Consequently this family has exactly
\[
H^{\,n-H}\prod_{j=1}^{K}(1-j/H)^{-2}\Pr(S\le n-H)
\]
members. With \(g=H-K\), the mean and variance satisfy
\[
\begin{aligned}
\mathbb ES
 &=2H\sum_{u=g}^{H-1}u^{-1}-2K
 =H\log H-2H-2H\log 10+O(\sqrt H),\\
\operatorname{Var} S
 &\le 2H^2\sum_{u=g}^{H-1}u^{-2}=O(H^{3/2}).
\end{aligned}
\]
Chebyshev's inequality gives \(\Pr(S\le n-H)=1-O(H^{-1/2})\). Stirling's estimate yields
\[
\sum_{j=1}^{H-1}-\log(1-j/H)=H+O(\log H).
\]
Deleting the last \(g-1\) summands costs \(O(\sqrt H\log H)\). It follows that
\[
\log a_{n,H}\ge\Phi_n(H)-O(\sqrt H\log H).                                \tag{3}
\]

## Optimize and compare with Bell numbers

The strictly concave function \(\Phi_n(t)\) has its unique maximum at \(h\), and rounding to \(H\) above costs \(O(\log h/h)\). When \(t/h\) approaches a fixed \(c>0\), one has
\[
\Phi_n(t)-\Phi_n(h)=n(\log c+1-c)+o(n).
\]
Monotonicity on either side of \(h\) then gives a loss of order \(n\) outside \([h/2,2h]\). For \(H\ge(\log n)^4\), the error in (2) is \(o(n)\) uniformly. For \(H<(\log n)^4\), its unexpanded bound gives \(\log a_{n,H}=O(n\log\log n)\). Thus all counts outside the central interval are exponentially small relative to (3). Inside it the error in (2) is \(O(\sqrt{n\log n})\). Summing at most \(n\) counts and evaluating \(\Phi_n(h)=n\log h-n+h\) proves (1).

For fixed \(c>0\), the elementary identity
\[
T_n(c)=e^{-c}\sum_{k\ge1} k^n c^k/k!
\]
follows by expanding \(\exp(c(e^z-1))\). Stirling's estimate shows that its logarithm is
\[
\max_{t>0}\{n\log t-t\log t+(1+\log c)t\}+O(\log n).
\]
Indeed \(k\le n\) contributes at most \(n\) times the largest summand, whereas the ratio of successive summands for \(k\ge n\) is at most \(ec/(n+1)\). Rounding the maximizer and using the largest term give the reverse bound. The maximizer is \(n/W(n/c)\). For \(c=e\) this gives (1)'s Touchard interpretation. Differentiating the maximum with respect to \(\log c\) gives \(n/W(n/c)\), uniformly asymptotic to \(n/\log n\) for \(1\le c\le e\). Integration gives the stated Bell ratio.

The estimate controls the logarithm. The [formal generating function and moment argument](full-asymptotic.md) determines the multiplicative equivalent for \(a_n\).
