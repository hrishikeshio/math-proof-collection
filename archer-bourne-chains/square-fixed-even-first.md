# The exact eventual count for every even first entry

**Hrishikesh Huilgolkar** · Local mathematical manuscript · 5 December 2026

Let \(I_{2b,n}\) be the number of permutations starting with \(2b\), ending with \(1\), avoiding \(312\), and whose squares avoid \(132\). For every \(b\ge1\) and \(n\ge5b-1\),
\[
 \boxed{\displaystyle I_{2b,n}=2^b-1+2^{b-1}(n-4b)
           +\sum_{B=b+1}^{\lfloor(n-2b)/3\rfloor}
                    \left(\left\lfloor\frac{n-2b}{B}\right\rfloor-2\right).}       \tag{1}
\]
In particular \(I_{2b,n}=n\log n+O_b(n)\) for each fixed \(b\). At any fixed height \(H\ge2b\), the eventual count is constant if \(H\le2b+1\); from \(H=2b+2\) it is a linear quasipolynomial with positive slope. Height is the longest decreasing-subsequence length. The proof also gives an exact finite prescription before the cutoff in (1). The first entries two and four have separate detailed derivations. [First two](square-first-two-unrestricted.md) · [First four](square-first-four-heads.md) · [Archer and Bourne, §5](https://arxiv.org/html/2505.05218v3#S5)

## Reducing the two ends

At lengths \(2b\le n\le3b\), use the [high-first classification](square-first-entry.md). A longer word has a unique shorter form
\[
       2b,\ldots,b+1,\quad 2b+\eta,\quad b,\ldots,1,
       \qquad \eta=\gamma\oplus\theta,\quad m=|\eta|\ge b,\quad |\theta|=b.
\]
One can add \(j\) new maxima by the [even-ending theorem](square-even-endings.md), where \(0\le j<\operatorname{pos}_\theta(1)\) and the first \(j\) entries of \(\theta\) avoid \(231\). The theorem gives exactly one extension for each eligible \(j\), preserves height, and recovers the shorter word uniquely. Here and below include the extension of size zero; count the corridor endpoint \(n=3b\) only once.

The high values in the square of this shorter form have relative order
\[
         \tau=(\eta_b,\ldots,\eta_1,\
                 \eta_{\eta_1+b},\ldots,\eta_{\eta_{m-b}+b}).                   \tag{2}
\]
The low part is the value complement of \(\theta\), then \(b+1,\ldots,2b\). Thus the test is that \(\eta\) avoid \(312\) and \(\tau\) avoid \(132\). The height is \(\max(2b,b+\operatorname{height}(\eta))\). A layered permutation is a direct sum of decreasing blocks, equivalently an avoider of both \(312\) and \(231\); such a permutation equals its inverse.

## Short middles and periodic layered middles

If \(m=b+e\) with \(0\le e<b\), split \(\theta=P Q\) with \(|P|=b-e\), \(|Q|=e\). The exact admissible middles are those for which \(\theta\) avoids \(312\), both \(P,Q\) are layered in relative order, and \(\gamma=\operatorname{std}(Q)\). Indeed, the initial part of (2) reads \(e+P\) in reverse, followed by \(\gamma\) in reverse. When \(e>0\), this latter group contains \(1\), so the remaining entries, which are \(e+Q\) indexed by \(\gamma\), must increase. This requires \(\gamma=\operatorname{std}(Q)^{-1}\). Both words avoid \(312\), so they are layered and equal. Avoidance in reversed \(P\) similarly requires \(P\) to avoid \(231\) as well as \(312\). A cross occurrence using two reversed \(P\) entries and one \(Q\) entry would give a \(312\) already in \(\theta\). The other groups cannot create an occurrence. At \(e=0\) these conditions simply say that \(\theta\) is layered.

For \(m\ge2b\), let \(t\) be the size of the first indecomposable component \(\alpha\) of \(\eta\); then \(t\le m-b\). It ends in \(1\). If \(t\le b\), the initial \(b\) entries of (2) contain \(1\), so all subsequent entries must increase. Consequently \(\operatorname{std}(\eta_{b+1},\ldots,\eta_m)=\gamma^{-1}\). Both avoid \(312\), so \(\gamma\) and that suffix are layered and have the same relative order. The suffix contains all of \(\theta\), making \(\eta=\gamma\oplus\theta\) layered. Its descent indicators \(s_i=[\eta_i>\eta_{i+1}]\) therefore satisfy \(s_i=s_{i+b}\) whenever both are defined, with \(s_{m-b}=0\).

Conversely every such period-\(b\) binary string with a zero, cut at \(m-b\), determines a valid middle. Its layers have size at most \(b\). In (2) the final entries increase by the equality of the two normalized subwords. The first \(b\) reversed entries avoid \(132\). If position \(b\) cuts through a layer, the retained portion of that layer consists of its largest values, at the start of (2) in increasing order. They all exceed the omitted values of that layer, which precludes a cross \(132\). This proves the converse also when \(b\) is a layer boundary.

For a fixed string of \(b\) bits other than the all-ones string, the allowed core lengths \(m\) are precisely its zero sites. At such a cut the first block of the terminal \(\theta\) has length \(L\) equal to the distance to the next cut in the periodic continuation: the final \(b\) positions start just past the previous occurrence of the cut one period earlier. As \(\theta\) is layered, the ending theorem supplies all \(j=0,\ldots,L-1\). These intervals tile the lengths. In particular all \(2^b-1\) strings contribute once when \(n\ge5b-1\): every base within \(b-1\) sites of the target then has \(m\ge2b\). The original \(b\) bits are recoverable from a core of this length. These words have height \(2b\).

## The long first component

Take \(t>b\) and write \(\eta=\alpha\oplus\beta\), \(|\beta|=\ell\ge b\). Write \(\beta=\delta\oplus\theta\). The initial \(b\) entries of (2) are at most \(t\); all entries after the first \(t+b\) positions exceed \(t\), hence must increase. Thus
\(\operatorname{std}(\beta_{b+1},\ldots,\beta_\ell)=\delta^{-1}\), and \(\delta\) is layered. The initial \(t+b\) square entries use \([t]\) together with \(t+\beta_1,\ldots,t+\beta_b\). These latter values must be \(t+1,\ldots,t+b\); otherwise a larger included value and a later omitted smaller one follow an initial entry at most \(t\). Write \(\sigma=(\beta_1,\ldots,\beta_b)\in S_b\) and \(\lambda=\alpha\oplus\sigma\).

The initial square prefix has the form
\[
       W=(\alpha_b,\ldots,\alpha_1,\
                          \lambda_{\alpha_1+b},\ldots,\lambda_{\alpha_t+b}).
\]
It ends in \(r=\alpha_{b+1}\). The first \(b\) entries must all exceed \(r\), since each precedes an entry greater than \(t\). They therefore consist of \(r+1,\ldots,r+b\): an intermediate missing value would give \(312\) with the largest of them and \(r\). Write the beginning of \(\alpha\) as \(r+\rho\), \(\rho\in S_b\). The word \(\rho\) is layered, since it avoids \(312\) and its reverse in \(W\) avoids \(132\). Put
\[
                    a=r+b,\quad d=r+2b,\quad k=t-a.
\]
The entries of \(W\) above \(a\) increase, since a descent there would follow an initial smaller value. All precede every value below \(r\), by its final \(r\). Thus the next \(k+b\) entries after the initial \(b\) are \(a+1,\ldots,t+b\), and we obtain
\[
     \operatorname{pos}_\alpha(a+j)=\alpha_j+b\quad(1\le j\le k),\qquad
     \{\alpha_{k+1},\ldots,\alpha_{k+b}\}=[t-b+1,t].                           \tag{3}
\]
The order of that final \(b\)-set is the inverse of \(\sigma\), as the corresponding \(W\) entries increase. Both orders avoid \(312\), hence \(\sigma\) is layered. The remaining entries of \(\alpha\), being after its maximum, decrease. They index the remaining values \([r]\) of \(W\) in increasing order, because the small values \(r,\ldots,1\) occur decreasingly in \(\alpha\). Finally \(\beta\) is layered since its initial \(\sigma\) and remaining \(\delta^{-1}\) are layered direct summands. Its descent indicators have period \(b\), by the normalized suffix relation. Thus \(\beta\) repeats \(\sigma\) with a possible terminal truncation at a block boundary. The ending theorem fills every length between successive cuts, once each, exactly as before. A given admissible \((\alpha,\sigma)\) contributes one word at every \(n\ge t+3b\), since the first allowed tail length is \(b\).

## Exactly two kinds of head

When \(k=0\), the word is \(\alpha=(r+\rho,r,r-1,\ldots,1)\) and \(\sigma=\rho^{-1}=\rho\). Conversely every \(r\ge1\) and layered \(\rho\in S_b\) give a valid head: \(W\) has the reverse of \(r+\rho\), then the increasing values \(a+1,\ldots,a+b\), then \(1,\ldots,r\). Its completed height is \(b+r+\operatorname{height}(\rho)\).

Suppose \(k>0\). If \(k\le b\), (3) puts the \(k\) highs \(a+j\) at distinct positions \(a+\rho_j\), all strictly below \(t=a+k\), since the terminal position contains \(1\). This would require \(k\) distinct positive integers \(\rho_j<k\). Hence \(k>b\). Call the values greater than \(a\) high and the others small. The lowest \(b\) high values, by (3), occupy the interval \([a+1,d]\); their order is \(\rho^{-1}\). In the first \(d\) sites the smalls precede all the highs: a high before \(a+1\), an intervening small and the value \(a+1\) form a forbidden triple, and from position \(a+1\) through \(d\) all sites are high.

First let \(k<d\). When \(k\ge2b\), the lowest and highest \(b\) high values are disjoint, so their position intervals \([a+1,d]\), \([k+1,k+b]\) are disjoint by (3). Necessarily \(k+b\le a\), placing the maximum before the smallest high. When \(b<k<2b\), the two label sets overlap in \(2b-k\) positions. Their position intervals therefore have the same overlap, giving \(|a-k|=k-b\); since \(a>b\) this gives \(a=2k-b>k\). The maximum is in the second position interval and outside the first, so again it precedes the smallest high. In either case no high occurs after \(d\), since all entries after the maximum decrease.

There are therefore \(k\) highs in the first \(d\) sites. By (3) the first \(k\) entries of \(\alpha\) are small. If \(k\ge2b\), those at \(j=k-b+1,\ldots,k\) are past the initial \(b\) and equal \(a+1-j\); all smalls past \(r+\rho\) are \(r,\ldots,1\) in order. Their high images, the top \(b\) labels, occupy \([d+1-k,d+b-k]=[k+1,k+b]\), so \(d=2k\). The overlap calculation already gives the same equality when \(b<k<2b\). Write \(B=k=d/2\). The initial \(B\) smalls give a high block of length \(B\) by (3). Its first \(B-b>0\) sites hold higher values than its last \(b\), which are in the order \(\rho^{-1}\). Consequently \(\rho^{-1}\) must decrease, as an ascent there would complete a \(312\). Both initial blocks therefore decrease. The remaining \(B-b\) smalls follow in descending order.

Now let \(k\ge d\). From (3), \(\alpha_{\alpha_j+b}=a+j\) for \(j\le k\). Take \(j=1\), then \(j=\alpha_1+b\le d\): this gives
\(\alpha_{d+1}=\alpha_1+d\), which is greater than \(a+b\) and at most \(a+d\). A value greater than \(a+d\) in the first \(d\) sites would precede the minimum high and \(\alpha_{d+1}\), making \(312\). Thus all highs through \(d\) equal \(a+j\) with \(j\le d\). Such a high is present there exactly when \(\alpha_j\le a\), by (3). There are equally many initial smalls and following highs in the first \(d\) sites, \(B=d/2\) of each. Since \(r>0\), \(B>b\). The same higher initial fragment before \(\rho^{-1}\) forces \(\rho\) to decrease, and (3) again determines two full decreasing blocks of length \(B\).

For clarity, the first block has values \(2B-b,\ldots,B-b+1\). Whenever a full block of input indices \(j=lB+i,\ 1\le i\le B\), lies in \(j\le k\), formula (3) transfers it to the next full decreasing block:
\[
       \alpha_{lB+i}=(l+2)B-b+1-i,\qquad
                  \alpha_j+b=(l+2)B+1-i .
\]
Write \(k=sB+q,\ 0\le q<B\). Induction supplies the first \(s+1\) full blocks. If \(q>0\), the last \(q\) input indices in (3) place the \(q\) largest highs, in decreasing order, at
\([(s+2)B-q+1,(s+2)B]\). For \(q\le b\) the latter endpoint is at or past \(t=(s+2)B+q-b\), whose value is \(1\). For \(q>b\), the first \(b\) positions of this interval contain the largest \(b\) highs and must start at \(k+1\) by (3), which forces \(q=B\). Both contradictions show \(q=0\).

Combining the regimes, the second kind of head has \(B\ge b+1,\ h\ge2\). It consists of \(h\) decreasing \(B\)-blocks on successive intervals starting at \(B-b+1\), followed by \(B-b,\ldots,1\). Its length is \(t=(h+1)B-b\). The maximum and the next \(b-1\) values occur in decreasing order, so \(\sigma\) is the reversal on \(b\) letters. Conversely, these words avoid \(312\). The displayed block formula verifies (3), the largest \(b\) labels give an increasing high square block, and the remaining small square values increase as before. The initial square prefix \(W\) is thus \(r+1,\ldots,t+b,1,\ldots,r\), where \(r=2(B-b)\). Every such head is valid and its completed height is \(2B\).

## Counts and height thresholds

For \(n\ge5b-1\), no short middle \(m<2b\) extends to length \(n\). The short-head family gives \(2^b-1\) words. The first kind of long head has \(t=b+r\); it contributes one for each \(1\le r\le n-4b\) and each of the \(2^{b-1}\) layered orders \(\rho\). A head of the second kind contributes exactly when \((h+1)B\le n-2b\). This proves (1). With \(M=n-2b\) the sum counts ordered pairs of positive integers with product at most \(M\), first coordinate \(>b\) and second coordinate \(\ge3\). Thus its difference from \(\sum_{j\le M}\lfloor M/j\rfloor\) is a finite sum of floor functions and affine terms in \(n\), for fixed \(b\). In particular \(I_{2b,n}=n\log n+O_b(n)\). By the same Lambert-series argument as for [first four](square-first-four-heads.md#exact-counts-and-transcendence), each fixed even-first indecomposable generating function has the unit circle as a natural boundary.

For height at most \(H\ge2b\), retain \(2^b-1\), replace \(2^{b-1}(n-4b)\) by
\[
       \sum_{\rho\ \mathrm{layered\ on}\ [b]}
                   [\,\min(n-4b,H-b-\operatorname{height}(\rho))\,]_+ ,
\]
and restrict \(B\le\lfloor H/2\rfloor\) in the sum in (1). Here \([z]_+=\max(z,0)\). The completed-height formulas above prove this finite expression directly. Thus the eventual slope is \(\sum_{b<B\le H/2}1/B\), with period dividing the least common multiple of those integers \(B\). At \(H=2b\) or \(2b+1\) the sum is empty and the count stabilizes.

At smaller \(n\), the short-middle test with \(\theta=P Q\) and the explicit ending extension covers all cores with \(m<2b\). For cores with \(m\ge2b\) retain the periodic layered middles actually cut at \(m\), and the two enumerated head types with available tail length at least \(b\); apply the ending extension up to the target size. These prescriptions are disjoint, apart from the single corridor endpoint mentioned above.

**First six at height seven.** At first entry six, raising the height bound from six to seven leaves every short middle, periodic middle and \(B\)-block contribution unchanged. The first kind of head adds \(\rho=321\) at \(r=1\), \(\rho=132,213\) at \(r=2\), and \(\rho=123\) at \(r=3\). Each begins at \(n=12+r\). Thus for every length the increase is
\[
       [n\ge13]+2[n\ge14]+[n\ge15].
\]
In particular the eventual count increases from eleven to fifteen. [First-six height-six count](height-six-first-six.md)

## A uniform formula at fixed height

Let \(D_{H,n}\) count all indecomposable solutions of height at most \(H\), summed over first entries. Put \(M=\lfloor H/2\rfloor\), with \(H\ge2\). For every \(n\ge H+3M-1\),
\[
 D_{H,n}=K_H+\sum_{B=2}^M\left(n-\left\lfloor n/B\right\rfloor
     -\frac{7(B-1)}2+\frac{[2\mid B]}2(-1)^n\right),\qquad
 K_H=\sum_{b=1}^M\left(2^b-1+
       \sum_{\rho\ \mathrm{layered\ on}\ [b]}(H-b-\operatorname{height}(\rho))\right).
\]
Indeed \(n\ge5b-1\) and \(n-4b\ge H-b-1\) for all \(b\le M\). Thus the periodic and first long-head families have stabilized. Odd first entries cannot occur here, since one of size \(a\) requires \(n\le a+\lfloor a/2\rfloor\) and \(a\le H\); for \(M=1\) the two thresholds are also separated. For \(1\le b<B\le M\) we have \(n-2b\ge2B\), so the long-block contribution is exactly \(\lfloor(n-2b)/B\rfloor-2\), including its possible zero. Sum this over \(b=1,\ldots,B-1\). The residues of \(n-2b\bmod B\) for \(b=0,\ldots,B-1\) exhaust the residues once for odd \(B\), and exhaust the residues of parity \(n\) twice for even \(B\). Subtracting the \(b=0\) term gives the displayed formula.

The slope is \(M-\sum_{B=1}^M1/B\). The bounded periodic correction has least period \(\operatorname{lcm}(1,\ldots,M)\). To verify minimality, for a root of unity \(z\ne1\) of order \(k\le M\), take the mean of the correction times \(z^n\) over a common period. Each fractional part \(\{n/B\}\) contributes \(-1/[B(1-z)]\) if \(k\mid B\), and zero otherwise. Thus the coefficient is nonzero for \(k>2\). At \(k=2\) the additional parity term yields \(\sum_{2\mid B}(1/2-1/(2B))>0\) when \(M\ge2\). Every period must therefore be divisible by each \(k\le M\). At \(M=1\) the formula is constant.
