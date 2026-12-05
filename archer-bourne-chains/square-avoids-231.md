# Permutations avoiding 312 whose squares avoid 231

**Hrishikesh Huilgolkar** · Local mathematical manuscript · 5 December 2026

Let \(c_n\) count permutations \(\pi\) of \([n]\) avoiding the classical pattern \(312\) such that \(\pi^2\) avoids \(231\), with \(c_0=1\). Then
\[
 \boxed{\displaystyle
  \sum_{n\ge0}c_n x^n=
  \frac{(1-x)(1-x^2)(1-2x^3)}
       {1-2x-x^2-x^3+2x^4+3x^5-x^6+x^7-x^8}.}
\]
Archer and Geary proved that these permutations decompose into admissible direct-sum components. They enumerated the unimodal subclass, gave a lower bound for the unrestricted class and tabulated its counts through length twelve. Archer and Bourne later listed the unrestricted enumeration among their open directions. Their extra prohibition of \(4321\) gives a different sequence, OEIS A381858. [Archer and Geary, Theorem 3.4, Lemma 4.3, Theorem 4.5 and Table 2](https://arxiv.org/html/2312.14351v1#S4) · [Archer and Bourne, §§4–5](https://arxiv.org/html/2505.05218v3#S5) · [OEIS A381858](https://oeis.org/A381858)

## Two endpoint parameters

A nonempty \(312\)-avoider is indecomposable under direct sum exactly when it ends in \(1\). Indeed all values before the minimum must be smaller than all values after it. This cuts off a first direct-sum component ending in its smallest letter. Both prohibited patterns are indecomposable, and squaring commutes with direct sum. If \(I(x)\) counts nonempty admissible indecomposables, the full series is therefore \(1/(1-I(x))\).

For an admissible indecomposable put
\[
         a=\pi(1),\qquad d=\pi^{-1}(n),\qquad \phi=\pi^2 .
\]
The low values \(1,\dots,a\) appear decreasingly in \(\pi\): an ascent following \(a\) would complete a \(312\). The suffix from its maximum \(n\) decreases for the same reason. In \(\phi\), the high values \(a+1,\ldots,n\) appear decreasingly because \(\phi(n)=a\); an ascent of high values followed by \(a\) would form \(231\). The prefix up to position \(d\) also decreases, since \(\phi(d)=1\).

Suppose \(a\ne d\). Then \(\phi(1)=\pi(a)\ne n\), so the first square value must be at most \(a\). Its decreasing prefix through \(1\) consists entirely of low values. Reading these low values in decreasing order means reading their positions in \(\pi\) in increasing order. Those positions are \(\pi(1),\ldots,\pi(d)\), so the part of \(\pi\) up to \(n\) increases. When \(d=1\) we obtain the reversal. Otherwise \(a\ge2\); if \(a<d\), monotonicity would give \(\pi(a)>\pi(1)=a\), a contradiction. Thus \(a>d\).

The values \(d,d-1,\ldots,1\) are the last \(d\) entries of \(\pi\), since everything before and including \(n\) is at least \(a\), and the suffix decreases. The last \(d\) square entries are therefore \(n,\pi(d-1),\ldots,\pi(1)\). They contain exactly \(d-1\) values larger than \(a\), and every such value must occur there since their order decreases from \(n\). Thus \(a+d=n+1\). The entire permutation is uniquely
\[
               a,a+1,\ldots,n,\quad a-1,a-2,\ldots,1 .
\]
Conversely it avoids \(312\), and its square is
\(\delta_d\oplus\iota_{n-2d}\oplus\delta_d\), where \(\delta_j,\iota_j\) are decreasing and increasing words of length \(j\). This square avoids \(231\), including when the middle word is empty. The reversal with \(n>1\) is included at \(d=1\). Summing once over \(d\ge1,\ a>d\), the contribution from \(a\ne d\) is
\[
         O(x)=\sum_{d\ge1}\sum_{a>d}x^{a+d-1}
             =\frac{x^2}{(1-x)(1-x^2)}.                                \tag{1}
\]

## Deleting a three-cycle when \(a=d\)

The singleton has \(a=d=1\). For \(n>1\), equality \(a=d\) gives the invariant cycle \(1\mapsto a\mapsto n\mapsto1\), whose entries are distinct. Delete its three labels and positions and relabel the rest in increasing order. The result is a permutation \(\sigma\) of size \(m=n-3\) with a marked cut \(p=a-2\), where \(0\le p\le m\). Squaring and deletion commute because the deleted labels form a complete cycle.

Conversely, exactly one permutation \(\pi\) is recovered from \((\sigma,p)\). Insert the three-cycle and use the unique increasing relabeling on the old positions and labels. In addition to \(\sigma\) avoiding \(312\) and \(\sigma^2\) avoiding \(231\), admissibility is equivalent to four conditions:

| Word | Entries required to decrease |
| --- | --- |
| \(\sigma\) | Its values in \([p]\), and its suffix in positions \(p+1,\ldots,m\) |
| \(\sigma^2\) | Its prefix in positions \(1,\ldots,p\), and its values in \(p+1,\ldots,m\) |

For \(312\), the first value \(a\) of \(\pi\) forbids an ascent of smaller labels, and the maximum at position \(a\) forbids an ascent to its right. The final minimum cannot participate. The inserted terminal \(1\) maintains both decreasing conditions. For \(231\), the square starts with the maximum, which cannot participate. Its minimum at position \(a\) forbids an ascent on its left, and its terminal value \(a\) forbids an ascent of high labels. The inserted initial maximum maintains both required orders. This checks all occurrences using any of the three restored entries.

For nonempty indecomposable \(\sigma\), put \(u=\sigma(1)\) and \(e=\sigma^{-1}(m)\). The four cut conditions are equivalent to
\[
                         u,e\ \in\ \{p,p+1\}.                            \tag{2}
\]
Indeed, if \(u<p\), the low values of \(\sigma\) start before their maximum \(p\). If \(u>p+1\), the values of \(\sigma^2\) above \(p\) end in \(u\) rather than their minimum \(p+1\). The decreasing suffix of \(\sigma\) forces \(e\le p+1\), and the decreasing prefix of \(\sigma^2\), whose minimum occurs at \(e\), forces \(e\ge p\). Conversely the four endpoint orders from the previous section give all four cut conditions under (2). In the case \(u=p+1\), the smallest high square value \(p+1\) is appended at the final position, preserving its decreasing order.

If \(\sigma\) is decomposable, the extreme cuts \(p=0,m\) are impossible: respectively its entire word or its entire value sequence would have to decrease. For \(0<p<m\), the decreasing low labels must lie in the first direct-sum component, while the decreasing suffix must lie in the last. Thus \(p\) is their common boundary and \(\sigma=\delta_p\oplus\delta_{m-p}\). Its square is the identity, so \(p=m-p=1\). The sole decomposable choice is \(12\) with cut \(1\), and it satisfies every condition. The empty permutation supplies one cut of size zero.

## Counting the admissible cuts

Let \(A(x)\) count nonempty admissible indecomposables with \(a=d\), including the singleton. Each smaller such permutation contributes two distinct cuts \(p=u-1,u\) by (2). An indecomposable with \(u\ne e\) contributes one cut precisely when \(u=e+1\). By (1) there is exactly one of these at each positive even size \(m=2e\). The empty choice and the decomposable \(12\) contribute one cut each. The three-cycle insertion increases size by three. Thus
\[
    A(x)=x+x^3\left(1+2A(x)+\frac{x^2}{1-x^2}+x^2\right)
        =\frac{x+x^5-x^7}{(1-x^2)(1-2x^3)} .
\]
Finally \(I(x)=O(x)+A(x)\), giving the formula at the start. Direct coefficient comparison gives
\[
 c_0,\ldots,c_{13}=
 1,1,2,5,13,30,70,167,395,932,2206,5217,12334,29169.
\]
The coefficients through \(c_{12}\) agree with the published table. [Archer and Geary, Table 2](https://arxiv.org/html/2312.14351v1#S4.T2)

For example, take the five-card shuffle \(3,2,5,4,1\). It moves \(1\) to \(3\), \(3\) to \(5\), and \(5\) back to \(1\). Repeating the shuffle gives \(5,2,1,4,3\). Deleting the three cards in the cycle leaves the two fixed cards \(2,4\). Their relative order is \(12\), with one card on each side of the removed middle label. This is the exceptional decomposable choice in the proof.

Equating coefficients of the rational function gives, for \(n\ge8\),
\[
 c_n=2c_{n-1}+c_{n-2}+c_{n-3}-2c_{n-4}-3c_{n-5}
       +c_{n-6}-c_{n-7}+c_{n-8}.
\]
Starting with the displayed coefficients, this gives \(c_{52}=11{,}028{,}824{,}950{,}297{,}183{,}958\). The limiting growth factor is approximately \(2.364747541\). Indeed \(I(x)\) increases strictly from zero to infinity on \([0,2^{-1/3})\). Its unique positive solution \(I(r)=1\) gives a simple pole of the full series. Since the coefficients of both \(x\) and \(x^2\) in \(I(x)\) are positive, the triangle inequality excludes every other pole on \(|x|=r\). The limit of \(c_{n+1}/c_n\) is therefore \(1/r\).

## An exact formula for every height bound

Write \(\operatorname{ht}(\pi)\) for the length of a longest decreasing subsequence. Every admissible indecomposable satisfies
\[
                 \operatorname{ht}(\pi)=\max(a,n+1-d).                     \tag{3}
\]
The off-diagonal word in (1) has height \(a=n+1-d\), and (3) holds for the singleton. For a three-cycle insertion with cut \(p\), write \(q=m-p\). The final \(1\) can be appended to every decreasing subsequence among the earlier entries. Such a subsequence can use the initial \(a\) followed by all \(p\) old low values, or the inserted \(n\) followed by the \(q\) old entries on its right, or exclusively old entries. It cannot use both \(a\) and \(n\). Hence
\[
       \operatorname{ht}(\pi)=1+\max\bigl(p+1,q+1,\operatorname{ht}(\sigma)\bigr).
\]
The empty word and \(12\) have heights zero and one. For an indecomposable \(\sigma\), induction and (2) give \(\operatorname{ht}(\sigma)=\max(u,m+1-e)\le\max(p+1,q+1)\). The new height is therefore \(\max(p+2,q+2)=\max(a,n+1-d)\), proving (3). In particular the greatest possible size of an admissible indecomposable of height at most \(H\) is \(2H-1\). For \(H=1,2\) the singleton and \(231\) attain the bound. At each \(H\ge3\), the off-diagonal word with \(u=e+1=H-1\) has a unique extension, with \(a=n+1-d=H\), attaining the same bound.

To count the diagonal family at fixed height, let \(A(z,w)\) record \(a\) and \(b=n+1-d\) on this family, so its size is \(a+b-1\). Write \(v=zw\). The two extensions of a diagonal permutation increase \((a,b)\) by \((1,2)\) and \((2,1)\). The singleton contributes \(v\), the empty cut yields \(v^2\), and the \(12\) cut yields \(v^3\). The off-diagonal choice of size \(2e\) yields the pair \((e+2,e+2)\) for each \(e\ge1\). Thus
\[
             A(z,w)=\frac{v+v^2+v^3+v^3/(1-v)}{1-v(z+w)} .
\]
For every \(H\ge1\) the polynomial counting the allowed indecomposables is
\[
 I_H(x)=\sum_{1\le d<a\le H}x^{a+d-1}
       +\sum_{1\le a,b\le H} [z^aw^b]A(z,w)\,x^{a+b-1}.
\]
Height takes the maximum over direct-sum components. The full generating function for \((312,\delta_{H+1}:231)\) is consequently \(1/(1-I_H(x))\).

| Height bound \(H\) | \(I_H(x)\) |
| --- | --- |
| 1 | \(x\) |
| 2 | \(x+x^2+x^3\) |
| 3 | \(x+x^2+2x^3+3x^4+2x^5\) |
| 4 | \(x+x^2+2x^3+4x^4+3x^5+3x^6+3x^7\) |

The height-three row recovers Archer and Bourne's Theorem 4.4. For height four, which forbids \(54321\) in the initial permutation, the numerator of \(A(z,w)\) contributes one diagonal seed each at \((1,1),(2,2),(4,4)\) and two at \((3,3)\). The singleton seed has two one-step extensions and two two-step extensions staying in the box \(a,b\le4\); the \((2,2)\) seed has two one-step extensions there. Adding the off-diagonal contribution \(x^2+x^3+2x^4+x^5+x^6\) gives the last row. [Archer and Bourne, Theorem 4.4](https://arxiv.org/html/2505.05218v3#S4) · [OEIS A381858](https://oeis.org/A381858)
