# Counting 312-avoiding shuffles whose square has no three decreasing cards

**Hrishikesh Huilgolkar** · Local proof manuscript · 5 December 2026

Start with a shuffle in which no three selected cards read largest, smallest, middle. Apply it twice and require that no three selected cards now decrease. There are **27,549** qualifying shuffles on thirteen cards and **9,333,644,820,822,443,990** on 52 cards. This note enumerates all deck sizes by classifying the possible first components. Any number of cards may lie between selected cards.

Archer and Geary gave the decomposition into components, the counts through twelve cards, and a lower bound. Archer and Bourne solved the case with an additional bound of three on the length of a decreasing subsequence in the starting shuffle. They described the unrestricted enumeration as unknown in §5. [Archer and Geary, Table 2, Lemma 4.4, Theorem 4.6](https://arxiv.org/html/2312.14351v1#S4) · [Archer and Bourne, Theorem 4.6 and §5](https://arxiv.org/html/2505.05218v3#S5)

## The three possible components

Write \(\pi(i)\) for the card at position \(i\), and \(\phi=\pi^2\) for the repeated shuffle. A *direct sum* concatenates permutations on successive increasing ranges of values. Both \(312\) and \(321\) are indecomposable under this operation, and squaring respects it. Thus any direct sum of valid components works, and every valid permutation arises uniquely this way. In a \(312\)-avoider, everything before \(1\) is smaller than everything after \(1\). Its first component therefore ends precisely at \(1\).

**Theorem.** The nonempty indecomposable solutions are precisely these three disjoint families:

1. The fully reversed deck of every size.
2. Take three decreasing blocks of positive lengths \(s,m,t\), in that order. Give the first block the middle \(s\) values, the second the largest \(m\), and the last the smallest \(t\). This works exactly when \(t\ge\max(s,m)\).
3. Divide the deck into \(k\ge4\) consecutive packets of equal size \(q\ge1\). Reverse every packet and move the first packet to the end. There is one solution for each such pair \(k,q\).

For example, on eight cards the third rule with \(q=2\) gives \(4,3,6,5,8,7,2,1\). Repetition restores the order within each pair and moves two packets to the end, giving \(5,6,7,8,1,2,3,4\). Each of its two increasing stretches can supply at most one card to a decreasing subsequence.

## Why these exhaust the possibilities

Assume \(\pi(n)=1\), let \(a=\pi(1)\), and call \(1,\ldots,a\) low values and \(a+1,\ldots,n\) high values. Every low after the first appears in decreasing order or it would give \(312\) with \(a\). If \(a=n\) this gives family 1. Assume \(m=n-a>0\); then \(a\ge2\).

Put \(P=\{i:\pi(i)>a\}\) and let \(\beta\) be the relative order of the \(m\) high values in \(\pi\). Since \(\phi(n)=a\), all high values in \(\phi\) must occur in increasing order. Consider the ordered sets \(\pi^{-1}(P),P,[a+1,n]\) with their usual numerical orders. Applying \(\pi\) between the first two, then between the second two, gives increasing order overall. Thus the relative pattern of the subsequence of \(\pi\) with values in \(P\) is \(\beta^{-1}\). Both \(\beta\) and \(\beta^{-1}\) avoid \(312\). Hence \(\beta\) also avoids \(231\), and is a direct sum of decreasing blocks, called layers. Indeed the values before \(1\) in such a permutation are the next smallest values and they decrease; induction handles the suffix. In particular \(\beta=\beta^{-1}\). Each high layer occupies consecutive positions in \(\pi\): a low card between two members of one layer would make \(312\) with them.

### One high layer

The shuffle has the form in family 2, with \(a=s+t\), \(s,t\ge1\). Its set \(P\) is the interval \([s+1,s+m]\). If \(m>t\), this interval contains both \(a,a+1\), occurring in that increasing order in \(\pi\). This contradicts the fact that the subword on \(P\) has the decreasing order \(\beta\). Assume \(m\le t\).

Read the first \(a\) positions of \(\pi\) backwards. This gives consecutive increasing lists of values
\[
     (m+1,\ldots,t),\qquad (a+1,\ldots,n),\qquad (t+1,\ldots,a).
\]
Call their concatenation \(V\), with empty lists permitted. The square inserts \(1,\ldots,m\) just after the first \(s\) entries of \(V\). Indeed the successive indices supplied by \(\pi\) are \(a,\ldots,t+1\), then \(n,\ldots,a+1\), then \(t,\ldots,1\). The middle list of indices maps precisely to \(1,\ldots,m\). The word \(V\) already avoids \(321\); it has only one descent, just after its first \(t\) entries. The inserted entries are the smallest values and increase, so they cause a \(321\) exactly when the preceding \(s\) entries contain a descent. This proves the criterion \(s\le t\) and the converse for family 2.

### At least two high layers

Let the high layer lengths be \(\lambda_1,\ldots,\lambda_k\), with \(k\ge2\); these are the layers of the high subword, so the final packet count in family 3 will be \(k+2\). Let \(q=|P\cap[1,a]|\); it is positive, since otherwise all \(a\) low cards would be used by position \(a<n\), contradicting \(\pi(n)=1\). The pattern on \(P\) is \(\beta\). Its \(q\) smallest values appear decreasingly since they are low cards of \(\pi\). Thus they are all in its first layer and \(\lambda_1\ge q\).

There are two ways to obtain the relative pattern of \(\pi\) on just those labels that are high and also belong to \(P\). In the pattern on \(P\), delete its \(q\) smallest values. In the high pattern, instead delete the high labels outside \(P\). These latter deletions include the greatest high label \(n\), since position \(n\) is low. Deletion in a layered word simply shortens or removes layers and never merges surviving layers. If \(\lambda_1>q\), the first description shortens only the first layer and removes none. The last layer must then retain its length in both descriptions, an impossibility. So \(\lambda_1=q\).

Exactly one layer disappears in the second description. If it were any layer before the last, the surviving last layer would have to keep its original length, again impossible because \(n\) is deleted. Therefore it is the last one. It follows that the high layers have nonincreasing lengths and, writing \(\lambda_{k+1}=0\), their consecutive *value* intervals \(I_j\) have respectively \(\lambda_j-\lambda_{j+1}\) labels outside \(P\). In particular \(I_1\) contains a label in \(P\), since \(\lambda_2>0\).

There are exactly \(q\) high positions in \([1,a]\). Since the first layer of length \(q\) occupies consecutive positions, those positions are exactly this entire layer. Let \(s\) be the number of low cards before it, so these positions are \(s+1,\ldots,s+q\). All \(q\) low values belonging to \(P\), namely these same integers, must occur before any high value belonging to \(P\): they are the complete first layer of the pattern on \(P\). A high belonging to \(P\) already occurs in the first high layer. Hence \([s+1,s+q]\subseteq[a-s+1,a]\), giving \(2s\ge a\).

The first \(s\) indices supplied to the square are \(a,\ldots,a-s+1\). They read backwards, in succession, the \(a-s-q\) low positions immediately after the first high layer, that high layer itself, and \(2s-a\) positions of the initial low run. The first of those segments yields \(q+1,\ldots,a-s\). If \(2s-a>0\), a high square value is followed by a low value bigger than \(1\), while \(1\) is still to come: its index \(n\) occurs in a high layer of \(\pi\), after the initial \(s\) positions. This gives \(321\). Therefore \(a=2s\).

As the high layers of \(\pi\) are encountered in order \(I_1,\ldots,I_k\), the square reads the positions in each \(I_j\) backwards. All these positions exceed \(a\). The low values at these positions are among \(q,\ldots,1\); these are exactly the low values remaining in \(\pi\) after its first \(a\) positions. If two different \(I_j\)'s have any low positions, the first gives a larger low square value than the second, because the low entries in \(\pi\) decrease. Both appear after the first square high, which was already among the first \(s\) outputs. This is forbidden. The last \(I_k\) contains the low position \(n\), so no earlier interval has a low position. Thus \(\lambda_1=\cdots=\lambda_k=q\), and the last \(q\) cards of \(\pi\) are \(q,\ldots,1\).

The only potential gap between high layers is now the \(s-q\) low entries \(s,\ldots,q+1\) immediately after the first high layer. If the gap is nonempty, it contributes \(s+1,\ldots,2s-q\) to the square, since those indices lie in the initial low run. This happens after a square high, and before the last high layer of \(\pi\) supplies the square value \(1\). That again gives \(321\). Hence \(s=q\). This is exactly the equal-packet rotation of family 3. Conversely every such word avoids \(312\), and its square rotates the packets by two while restoring their internal increasing order. The square is a concatenation of two increasing runs, proving the converse.

## The exact enumeration

Let \(d_n\) count the nonempty indecomposables and \(c_n\) all solutions; set \(c_0=1\). Counting the three families gives
\[
\begin{aligned}
 D(x)=\sum_{n\ge1}d_n x^n
 &=\frac{x}{1-x}
 +\frac{x^3(1+x^2)}{(1-x)(1-x^2)(1-x^3)}
 +\sum_{q\ge1}\frac{x^{4q}}{1-x^q},\\
 C(x)=\sum_{n\ge0}c_nx^n&=\frac1{1-D(x)}.
\end{aligned}
\]
For the middle term separate \(m\le s\le t\) and \(s\le m\le t\), subtracting the overlap \(m=s\). Equivalently sum \(x^t(x+\cdots+x^t)^2\) over \(t\ge1\). The last term sums all multiples \(n=kq\) with \(k\ge4\).

For an integer calculation let \(\tau(n)\) denote the number of positive divisors of \(n\) and \([j\mid n]\) the divisibility indicator. Then
\[
 d_n=\tau(n)+\frac{(n-1)(n-2)}6+
      \left\lfloor\frac{n-1}2\right\rfloor-\left\lfloor\frac n3\right\rfloor
      -[2\mid n]-\frac13[3\mid n],\qquad
 c_n=\sum_{j=1}^n d_j c_{n-j}.
\]
Indeed one third of all ordered triples of positive integers summing to \(n\) have their last coordinate as a designated maximum if ties are assigned equal shares. The correction for two equal largest entries is \(\lfloor(n-1)/2\rfloor-\lfloor n/3\rfloor\), and for three it is \(2[3\mid n]/3\). The equal-packet family contributes \(\tau(n)-1-[2\mid n]-[3\mid n]\).

| \(n\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(d_n\) | 1 | 1 | 2 | 3 | 5 | 6 | 8 | 11 | 13 | 16 | 19 | 24 | 26 | 31 |
| \(c_n\) | 1 | 2 | 5 | 12 | 29 | 68 | 160 | 378 | 891 | 2,101 | 4,954 | 11,683 | 27,549 | 64,963 |

The values through twelve agree with Table 2 of Archer and Geary. The dominant singularity is the unique \(\rho\in(0,1)\) with \(D(\rho)=1\). Indeed \(D\) has nonnegative coefficients, increases from zero to infinity, and is analytic on the open unit disk. Its positive terms at lengths one and two give strict inequality \(|D(z)|<1\) at every other point of \(|z|=\rho\). The pole of \(1/(1-D)\) there is simple. Thus \(c_n\sim(\rho D'(\rho))^{-1}\rho^{-n}\), with exponential growth factor approximately **2.358102742**.

The same classification gives an exact generating function at any specified maximum starting height \(H\). Retain reversals of size at most \(H\). In family 2 retain \(t+\max(s,m)\le H\), since a longest decrease uses the trailing low block and one of the preceding blocks. In family 3 require \(2q\le H\). The height of a direct sum is the maximum of its component heights, so again take \(1/(1-D_H)\). At \(H=3\) this gives the previously published \((1-x)/(1-2x-x^3+x^5)\). [Archer and Bourne, Theorem 4.6](https://arxiv.org/html/2505.05218v3#S4)

Fixing the first card \(a\) gives another simple count. At \(n=a\) only the reversal qualifies. At \(n>a\) the number of indecomposables is
\[
 \max\{0,\min(2a-n,\lfloor a/2\rfloor)\}
   +[\,a\text{ even},\ a/2\mid n,\ n\ge2a\,].
\]
Indeed family 2 requires \(m=n-a,\ t=a-s\), giving \(1\le s\le\min(2a-n,\lfloor a/2\rfloor)\). Family 3 requires \(q=a/2\) and at least four packets.
