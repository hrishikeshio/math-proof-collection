# Exact enumeration at first entry four, with arbitrary height

**Hrishikesh Huilgolkar** · Local mathematical manuscript · 5 December 2026

Consider permutations starting with \(4\), ending with \(1\), avoiding \(312\), and whose squares avoid \(132\). Their number is \(1,1,2,3\) at lengths \(4,5,6,7\). At every length \(n\ge8\) it is
\[
             2n-13+\sum_{3\le B\le (n-4)/3}
                         \left(\left\lfloor(n-4)/B\right\rfloor-2\right).
\]
This is the classical summatory divisor function at \(n-4\), less \(2\lfloor(n-4)/2\rfloor+1\). The count is asymptotic to \(n\log n\), and its ordinary generating function has the unit circle as a natural boundary. At each fixed height bound \(H\ge6\) the count instead grows linearly, with slope \(\sum_{3\le B\le H/2}1/B\) and a periodic remainder. Height is the longest decreasing-subsequence length. The proof classifies the possible initial components via square roots of a cyclic rotation. Archer and Bourne pose the longer decreasing-pattern question for all first entries. [Archer and Bourne, §5](https://arxiv.org/html/2505.05218v3#S5)

## The square of the initial component

Use the [two endings and periodic suffix](height-five-first-four.md#two-endings), whose proofs are independent of height. Apart from the short words listed there, the main form is
\[
             \pi=4,3,\ \bigl(4+(\alpha\oplus\beta)\bigr),\ 2,1,
\]
where the \(4\) is added to every entry of the entire direct sum. The first component \(\alpha\) is an indecomposable \(312\)-avoider of length \(t\) ending with \(1\). The suffix \(\beta\) has length at least two and is either increasing or a direct sum of adjacent transpositions. The other ending inserts a new maximum before the final \(1\) of a main form with transposition suffix. Write \(u,v\) for the first two entries of \(\beta\), thus \(uv=12\) or \(21\), and set
\[
 N=t+2,\qquad \lambda=\alpha\oplus uv,\qquad
 W=(\alpha_2,\alpha_1,\lambda_{\alpha_1+2},\ldots,\lambda_{\alpha_t+2}).
\]
For \(t\ge2\), the sole remaining test is that \(W\) avoid \(132\). The heads of sizes \(1,2\) have already been classified there. For \(t\ge3\), put \(r=\alpha_3\) and \(d=r+4\). The initial comparison in that proof gives \(r<\min(\alpha_1,\alpha_2)\). In fact
\[
                     \{\alpha_1,\alpha_2\}=\{r+1,r+2\}.        \tag{1}
\]
Indeed each value strictly between \(r\) and the larger of the first two must occur among them. A later intermediate value would make a \(312\) with that larger value and \(r\).

**Characterization.** Let \(c\) be cyclic successor on \([N]\) and compose permutations right to left. For any indecomposable \(312\)-avoider \(\alpha\) of length \(t\ge3\) satisfying (1) with \(r=\alpha_3\), the head and suffix are admissible exactly when
\[
                    F^2=c^d,\qquad F=c^2\lambda.               \tag{2}
\]
In particular an ascending first pair in \(\alpha\) requires \(uv=12\), and a descending first pair requires \(uv=21\).

To prove necessity, \(W\) ends in \(r\), so every value above \(r\) precedes every value below it. The first two values are \(r+1,r+2\) in some order. Every subsequent value above \(r+2\) must increase, as a descending pair would form \(132\) with the initial value. Put \(k=t-r-2\ge0\). The square prefix after the first two therefore runs through \(r+3,\ldots,N\) for the next \(k+2\) positions. In particular \(\alpha_{k+1},\alpha_{k+2}\) are \(t-1,t\) in some order, since their images under indexing \(\lambda_{\,\cdot+2}\) are \(N-1,N\). Every entry of \(\alpha\) after these positions follows its maximum and hence these remaining entries strictly decrease. The entries \(1,\ldots,r\) in \(\lambda\) occur in decreasing order as well, since \(\alpha_3=r\) precedes every smaller entry. Thus the last \(r\) entries of \(W\) form \(1,2,\ldots,r\). We have determined \(W\) up to the order of its first two values.

It follows immediately that \(F^2(j)=j+d\bmod N\) for \(1\le j\le N-2\). Indeed \(F^2(j)=2+W_{j+2}\bmod N\). At the two remaining positions, \(F(N-1)=u,F(N)=v\). The corresponding square values have set \(\{d-1,d\}\). Hence either (2) holds or \(F^2=(d-1,d)c^d\).

The alternative has no admissible root. If \(g=\gcd(N,d)>1\), swapping the neighboring values \(d-1,d\) joins two distinct \(N/g\)-cycles of \(c^d\). The resulting permutation has exactly one cycle of length \(2N/g\), whereas cycles of any given even length occur in pairs in a square. If \(g=1\), write cyclic position \(d-1+dj\bmod N\) with \(j=0,\ldots,N-1\), and choose \(q\) with \(dq\equiv1\bmod N\), \(0<q<N\). The swapped successor has a forward cycle on each of \([0,q-1]\) and \([q,N-1]\). Their lengths differ, because \(q=N/2\) would imply \(N\le2\). Its square root commutes with it, preserves both cycles, and on each cycle must be a power of the forward step. Both lengths must therefore be odd. On the last point of a cycle running through \(s,\ldots,s+L-1\), this unique square root has image \(s+(L-1)/2\). The last points here have original labels \(N,N-1\), respectively. At both images, twice the original label is \(d-1\bmod N\), by \(dq\equiv1\bmod N\). But their images are \(v,u\), namely \(1,2\) in some order. This would give \(2\equiv4\bmod N\), impossible for \(N=t+2\ge5\).

Equation (2) now forces \(\lambda_u=d-3,\lambda_v=d-2\), which gives the claimed assignment of the two signs. Conversely (2) determines \(W_i=i+r\bmod N\) for \(i\ge3\). Its first pair consists of \(r+1,r+2\), so \(W\) is an initial pair in either order followed by \(r+3,\ldots,N,1,\ldots,r\). It avoids \(132\), proving sufficiency. In particular the test covers the boundary \(k=0\), when \(d=N\) and (2) is the involution equation.

## A family of heads at unrestricted height

Take integers \(B\ge3\), \(h\ge1\), and put \(b=B-2\). List \(h\) decreasing blocks, each of size \(B\), on successively higher intervals starting at \(b+1\). Follow them by \(b,b-1,\ldots,1\). This is a \(312\)-avoider \(\alpha\) of length
\[
                       t=(h+1)B-2 .
\]
Its first pair decreases, \(r=2B-4\), and \(d=2B\). Use a transposition suffix. To check the square directly, for \(j=lB+i\), \(0\le l<h-1\), \(1\le i\le B\), one has
\[
       \alpha_j=(l+2)B-1-i,\qquad
       \alpha_{\alpha_j+2}=(l+2)B-2+i=r+2+j .
\]
The first two sites of the final high block contain \(t,t-1\), which give \(N-1,N\) in \(W\) because \(uv=21\). The remaining sites in \(\alpha\) descend, and the remaining values of \(W\) are on \([r]\). They increase by the same two decreasing orders in the preceding proof. Thus this head is admissible, including \(h=1\) when the first set of equalities is empty. Its height is \(B+b=2B-2\), and the completed first-four word has height \(2B\).

For each \(n\ge t+6\) there is exactly one completion of this head. An even residual length \(n-4-t\) uses a direct sum of transpositions, and an odd residual length uses the second ending with one fewer high entry. The first head determines both \(B\) and \(h\), so we can sum all pairs with \((h+1)B\le n-4\). Writing \(M=n-4\), this yields
\[
       \sum_{B=3}^{\lfloor M/2\rfloor}
          \left(\left\lfloor\frac M B\right\rfloor-1\right)
                    =M\log M+O(M)
\]
by the harmonic-sum estimate. At any fixed height \(H\ge6\), the single choice \(B=3\) already gives at least \(n/3-O(1)\) completions.

## All possible heads

Put \(a=r+2\) and \(k=t-a\), so \(d=a+2\), \(N=k+d\). The calculation of \(W\) gives
\[
                \alpha^{-1}(a+j)=\alpha_j+2\qquad(1\le j\le k).       \tag{3}
\]
These are precisely the positions of all \(k\) values greater than \(a\) in \(\alpha\). Call these values high and the others small. For \(k=0\), the complete list is \((t-1,t,t-2,\ldots,1)\) with an increasing suffix, and \((t,t-1,\ldots,1)\) with a transposition suffix. Both work in (2), or directly in \(W\).

**Ascending first pair.** Suppose \(\alpha_1=a-1,\alpha_2=a\). At \(k=1\) formula (3) puts \(a+1\) at the last site \(a+1=t\), whose value is \(1\). At \(k=2\) it puts \(a+2\) at \(a+2=t\). For \(k\ge3\), (3) puts \(a+3,a+1,a+2\) at the consecutive sites \(d-2,d-1,d\), forming \(312\). Thus \(k=0\) is the only possibility.

**Descending first pair.** Now \(\alpha_1=a,\alpha_2=a-1\), and \(uv=21\). If \(k=1\), (3) puts \(a+1\) beyond the last site; if \(k=2\), it puts \(a+1\) at the last site of \(\alpha\). Thus assume \(k\ge3\). In this case
\[
                  \alpha^{-1}(a+1)=d,\qquad
                  \alpha^{-1}(t)=k+1.                                \tag{4}
\]
The second equality holds since \(W_{k+3}=N-1\), and \(\lambda_{t+2}=N-1\) is its unique source. The first \(d\) sites contain a single initial block of small values followed by a block of highs ending in \(a+1\). Indeed, a high before \(a+1\) and any intervening small value would make a \(312\). All small entries of \(\alpha\) occur in the order \(a,a-1,\ldots,1\).

If \(k<d\), the maximum occurs at or before \(d\) by (4). Every entry following the maximum must decrease. Hence there are no highs after position \(d\), since the smallest high is there. Formula (3) now implies that \(\alpha_j\le d-2=a\) for every \(j\le k\). These first \(k\) entries are \(a,\ldots,a+1-k\). Thus (3) puts the maximum at \(d+1-k\); comparison with (4) yields \(d=2k\). There are exactly \(k\) small entries and \(k\) highs in the first \(d\) positions. Equation (3) specifies the high block in decreasing order, and only the \(k-2\) smallest entries remain, in decreasing order. This is precisely the construction above with \(B=k,\ h=2\).

If \(k\ge d\), then \(N\ge2d\). Commutation with \(c^d\) gives \(\alpha_{d+1}=a+d\), since this value is at most \(t\). No value before site \(d\) can exceed \(a+d\), since together with \(\alpha_d=a+1\) and \(\alpha_{d+1}=a+d\) it would form \(312\). Hence all highs in the first \(d\) sites equal \(a+j\) for some \(1\le j\le d\). Conversely, (3) shows that such a high falls in the first \(d\) sites precisely when \(\alpha_j\le a\). There are therefore equally many high and small values in the first \(d\) sites, say \(B=d/2\) of each. The first \(B\) smalls descend from \(a\); using (3) for \(1\le j\le B\) forces the following \(B\) highs to descend from \(a+B\) to \(a+1\).

These first \(2B=d\) sites determine all of \(\lambda\) by commutation with \(c^d\). For \(l\ge0\), \(1\le i\le B\), \(lB+i\le N\), the resulting formula is
\[
              \lambda_{lB+i}\equiv(l+2)B-1-i\pmod N.                  \tag{5}
\]
Apply it at \(N=lB+i\). Since \(F(N)=1\), we obtain \(2B+1-2i\equiv1\bmod N\). As \(0\le2(B-i)<N\), this forces \(i=B\). Thus \(B\) divides \(N\). On evaluating the residues in (5), the first \(N-B\) sites are decreasing blocks of size \(B\) on successive intervals, and the last block has residues \(B-2,B-3,\ldots,1,N,N-1\). Removing the final pair gives exactly the preceding construction at \(h=N/B-1\ge3\). The construction has already established that every member is admissible. This completes the classification at arbitrary height.

## Exact counts and transcendence

The exceptional lengths \(4,5,6,7\) have respectively \(1,1,2,3\) solutions. For \(n\ge8\), the two signs at \(t=1\) and the single sign at \(t=2\) give three solutions. For \(3\le t\le n-6\) there are two heads from \(k=0\). Finally, a head indexed by \(B\ge3,h\ge2\) contributes if \((h+1)B\le n-4\). Consequently the exact count is
\[
 \boxed{\displaystyle
       b_{4,n}=2n-13+
          \sum_{B=3}^{\lfloor(n-4)/3\rfloor}
                \left(\left\lfloor\frac{n-4}{B}\right\rfloor-2\right)
       \qquad(n\ge8).}
\]
There is a shorter equivalent formula. For \(M=n-4\) let \(D(M)\) be the number of ordered positive integer pairs with product at most \(M\). The sum in the box excludes rows and columns with indices \(1,2\). Those rows and columns together contain \(2M+2\lfloor M/2\rfloor-4\) pairs when \(M\ge4\). Thus, with \(\tau(m)\) the number of positive divisors of \(m\),
\[
 \boxed{\displaystyle b_{4,n}=D(M)-2\lfloor M/2\rfloor-1,\qquad
                      D(M)=\sum_{m\le M}\tau(m).}
\]
In particular \(b_{4,n}-b_{4,n-1}=\tau(n-4)-2\mathbf1_{2\mid n-4}\) for \(n\ge9\). Splitting the pairs across the diagonal gives
\(D(M)=2\sum_{j\le\lfloor\sqrt M\rfloor}\lfloor M/j\rfloor-\lfloor\sqrt M\rfloor^2\). Replacing the floors in the sum with their arguments costs \(O(\sqrt M)\). The harmonic-sum formula therefore yields
\[
          b_{4,n}=M\log M+(2\gamma-2)M+O(\sqrt M),
\]
where \(\gamma\) is Euler's constant. The generating function is
\[
 B_4(x)=x^4+x^5+2x^6+x^7+
       \frac{2x^7+x^8}{1-x}+\frac{2x^9}{(1-x)^2}
       +\frac1{1-x}\sum_{B\ge3}\frac{x^{3B+4}}{1-x^B}.
\]
The same first-entry slice with arbitrary later direct-sum components has generating function \(B_4(x)(1-x)/(1-2x)\), by the layered-tail decomposition. [Archer and Geary, Lemma 4.1](https://arxiv.org/pdf/2312.14351#page=10)

Indeed \(B_4(x)\) differs by a rational function from
\[
          \frac{x^4}{1-x}\sum_{j\ge1}\frac{x^j}{1-x^j}.
\]
This follows by expanding each fraction as a geometric series and using the second boxed formula. The rational correction has possible poles only at \(1,-1\). At a primitive \(k\)-th root of unity \(\zeta\), \(k\ge3\), let \(x=s\zeta,\ s\uparrow1\). The terms of the sum with \(k\nmid j\) contribute at most \(O_k((1-s)^{-1})\) in modulus: their denominators are uniformly bounded away from zero. For the multiples \(j=k\ell\le1/(1-s)\), the numerators \(s^j\) are bounded below by a positive constant, while \(1-s^j\le j(1-s)\). These positive terms alone contribute at least a constant times \(\log(1/(1-s))/(k(1-s))\). Thus \(B_4\) is singular at every such root. They are dense on the unit circle, which is its natural boundary. The generating function including later layered components has the same boundary for its meromorphic continuation past its pole at \(1/2\). Neither function is D-finite, since the singularities of a solution of a linear differential equation with polynomial coefficients must lie among the zeros of its leading coefficient. In particular both are transcendental.

For a fixed height \(H\ge4\) and \(n\ge8\), the two heads with \(k=0\) have completed heights \(t+1,t+2\), and a head \(B,h\) with \(h\ge2\) has completed height \(2B\). Put \(T=n-6\) and \([z]_+=\max(z,0)\). The exact height-bounded count becomes
\[
 3+[\min(T,H-1)-2]_++[\min(T,H-2)-2]_+
 +\sum_{B=3}^{\min(\lfloor H/2\rfloor,\lfloor(n-4)/3\rfloor)}
       \left(\left\lfloor\frac{n-4}{B}\right\rfloor-2\right).
\]
For \(H=4,5\) the eventual constants are four and six. For each \(H\ge6\) this is an eventual linear quasipolynomial with slope \(\sum_{B=3}^{\lfloor H/2\rfloor}1/B\), and period dividing the least common multiple of these \(B\). At \(H=6,7\), for example, the slope is \(1/3\).
