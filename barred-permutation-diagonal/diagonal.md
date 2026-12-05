# Two conjectures for permutations in OEIS A137550

Hrishikesh Huilgolkar

With three cards, five of the six orders pass the rule. The only failure is **3, 1, 2**. With five cards, **3, 1, 5, 4, 2** passes: the 5 and 4 between 1 and 2 supply the required witnesses. Exactly 43 orders pass for five cards. The result below proves that two other ways of producing these counts agree for every list length. The two counting recurrences were also evaluated independently against all 25 values tabulated in the [sequence entry](https://oeis.org/A137550).

Let \(a_n\) count the permutations of \([n]\) in which each subsequence \(x,y,z\) with \(y<z<x\) admits two intervening entries \(v,w\), in the order \(x,y,v,w,z\), with \(x<w<v\). Take \(a_0=1\). Lara Pudwell introduced this sequence and gave a prefix enumeration scheme in 2008–2010. David Callan proposed a second counting interpretation in 2012. In October 2026, MathOverflow user600777 proposed the following triangular array for the same sequence. [OEIS A137550, including Callan's conjecture](https://oeis.org/A137550) · [Pudwell's paper](https://doi.org/10.37236/301) · [Original MathOverflow question 516096](https://mathoverflow.net/questions/516096/recurrent-coefficients-with-a137550-on-a-main-diagonal)

**Theorem.** Both conjectures hold. In particular, \(a_n=T(n,n)\) for all \(n\ge1\), where

\[
\begin{aligned}
T(1,1)&=1, & T(n,1)&=T(n-1,n-1),\\
T(n,2)&=2T(n-1,1),&
T(n,k)&=T(n,k-1)+2T(n-1,k-1)-T(n-1,k-2)\quad(3\le k\le n).
\end{aligned}
\]

### Inserting a new minimum

Cut an admissible permutation into blocks just before each left-to-right maximum. Every block is decreasing. Indeed, if an adjacent ascent ends below an earlier entry, the ascent and the earlier entry form a 312 whose last two entries leave no room for the required witnesses. Write \(M_i\) for the head of the \(i\)-th block. The heads increase from left to right.

Removing the minimum and standardizing preserves admissibility, since the minimum cannot serve as one of the two witnesses. Conversely, insert a new minimum into a smaller admissible permutation. It can start a singleton block at the front, or end any one of the existing blocks. These are all possible sites by the decreasing-block property. Inserting at the front always works.

Call an existing block *active* when inserting at its end works. Look to its right for the first block of size at least two. If there is none, block \(i\) is active. If the first such block is \(j\), then

\[
i\text{ is active}\quad\Longleftrightarrow\quad
\text{the second-largest entry of block }j\text{ exceeds }M_i.
\tag{1}
\]

The new minimum can enter a 312 only as its middle entry. Every possible first entry is at most \(M_i\). The intervening singleton blocks and the head of \(j\) are increasing records larger than \(M_i\). If the second entry of \(j\) is smaller than \(M_i\), it completes a 312 starting with \(M_i\) and the new minimum, before any decreasing witness pair has appeared. If it is larger, it and its own block head provide the two witnesses before the first possible small last entry. In the case of a singleton suffix there is no possible small last entry.

### How the active blocks change

Divide the word into an initial run of singleton blocks and subsequent groups, each comprising one nonsingleton block and the consecutive singleton blocks immediately following it. Within each group the active blocks form an initial segment by (1), because the heads increase and the next nonsingleton is fixed. This holds also in the initial run. An empty segment contributes no choices.

Let \(p\) be the number of active leading singletons. Retain the positive active counts \(q\) of the subsequent groups, distinguishing groups even when they have the same count. The empty permutation starts with \(p=0\) and no groups. The following rules give every history of inserting successively smaller minima, with one choice for each indicated site.

1. A new singleton at the front changes \(p\) to \(p+1\). Its head is the new minimum, so it is active.
2. Choosing the \(i\)-th active singleton in the leading run changes it into a nonsingleton. Its second-largest entry is the new minimum. The preceding singletons become inactive, resetting \(p\) to zero. The chosen block and the remaining active singletons in the run form a new group of size \(p_{\rm old}-i+1\). Each size from 1 through \(p_{\rm old}\) occurs once.
3. Choosing the first active block of an established group leaves its active count \(q\) unchanged, since that block already had at least two entries. Choosing its \(i\)-th active block for \(2\le i\le q\) creates another nonsingleton. The group's initial \(i-1\) blocks become inactive and the new group has \(q-i+1\) active blocks. We may keep the same group label for this surviving part. Altogether each new count from 1 through \(q\) occurs once.

No other group changes under these operations. In rule 3 the preceding group's test still uses the same old nonsingleton as before. A zero-active group stays inactive unless superseded by fresh initial singletons as in rule 1. Thus the retained data give the correct choices at every subsequent step. Every admissible permutation has a unique history by deletion of successive minima.

### Removing the first group

There is one history consisting entirely of new leading singletons. Otherwise the history begins with \(p\ge1\) such insertions, then creates a first group of some size \(q\in[1,p]\). Suppose this group is chosen \(\ell\) more times. Its successive sizes form a weakly decreasing list in \([1,q]\), giving \(\binom{q+\ell-1}{\ell}\) choices. Immediately after its birth, the other groups and leading run start in the empty state. Their subsequent history is independent of the choices in this first group, and its length is \(k=n-p-1-\ell\). Interleaving and summing over \(q\) yields

\[
a_n=1+\sum_{\substack{p\ge1,\ \ell\ge0\\p+1+\ell\le n}}
\binom{n-p-1}{\ell}\binom{p+\ell}{\ell+1}\,a_{n-p-1-\ell}.
\tag{2}
\]

For fixed \(r=n-1-k\), the coefficient of \(a_k\) in the sum is
\(\sum_{\ell=0}^{r-1}\binom{k+\ell}{\ell}\binom{r}{\ell+1}\).
Its generating series in \(k\) is

\[
\sum_{\ell=0}^{r-1}\binom r{\ell+1}(1-z)^{-\ell-1}
=\bigl(1+(1-z)^{-1}\bigr)^r-1 .
\]

For \(k=0\), the separate all-singleton history restores the subtracted 1. Thus, with \(W(z)=2+z+z^2+\cdots\), equation (2) becomes

\[
a_n=\sum_{k=0}^{n-1}a_k[z^k]W(z)^{n-1-k}.
\tag{3}
\]

To compare, telescope the proposed array along a row. For \(j\ge2\) it gives
\(T(n,j)=2T(n-1,j-1)+\sum_{i=1}^{j-2}T(n-1,i)\).
In unwinding from \((n,n)\) to the first column, each step drops the second coordinate by a positive integer \(d\), with weight 2 for \(d=1\) and weight 1 otherwise. A path of \(r\) steps has \(\sum d=n-1\) and ends at \(T(n-r,1)=T(n-r-1,n-r-1)\), with the convention \(T(0,0)=1\). Its excess \(\sum(d-1)=n-1-r=k\) has total weight \([z^k]W(z)^r\). Hence the diagonal obeys (3) with the same initial value.

### Callan's inversion sequences

Callan asks whether \(a_n\) also counts words \(u_0,\ldots,u_{n-1}\) with \(0\le u_i\le i\), with positive consecutive entries strictly increasing, and with the following restriction across gaps. If a positive \(a\) is followed by \(k\ge1\) zeros and then a positive \(b\), one must have \(b-k\notin[1,a]\). Write \(c_n\) for this word count, including \(c_0=1\), and \(P(n,b)\) for the number ending in \(b>0\).

For \(1\le b<n\) consider the zeros just before the final \(b\). If there are at least \(b\) of them, removing the last \(b\) zeros and the final letter leaves an arbitrary word. If there are \(k<b\) zeros, the preceding letter is positive and must be strictly smaller than \(b-k\), also when \(k=0\). This yields

\[
P(n,b)=c_{n-b-1}+\sum_{k=0}^{b-1}\sum_{a=1}^{b-k-1}P(n-k-1,a).
\tag{4}
\]

In particular \(P(n,1)=c_{n-2}\). For \(b\ge2\), subtracting (4) at \((n-1,b-1)\) cancels all but the \(k=0\) terms:

\[
P(n,b)=2P(n-1,b-1)+\sum_{a=1}^{b-2}P(n-1,a).
\]

A word ending in zero comes from any preceding word. Thus \(c_n=c_{n-1}+\sum_{b=1}^{n-1}P(n,b)\). Induction in these two identities gives \(P(n,b)=T(n-1,b)\) and \(c_n=T(n,n)=a_n\), starting with \(c_0=c_1=P(2,1)=1\). This proves Callan's proposed interpretation and gives the off-diagonal entries a last-letter meaning.

### Generating function and growth rate

The ordinary generating series \(B(z)=\sum_{n\ge1}a_nz^n\) satisfies the formal identity

\[
B(z)=\frac z{1-2z}
+\frac{z^2}{(1-z)(1-2z)}
B\left(\frac{z(1-z)}{1-2z}\right).
\]

Indeed, after summing (3) over \(n\), the multiplier of \(a_k z^{k+1}\) is \([u^k](1-zW(u))^{-1}\). The rational series being expanded is \((1-u)/(1-2z-(1-z)u)\), giving the displayed identity.

The insertion rules give the asymptotic growth

\[
\boxed{\displaystyle a_n^{1/n}\sim\frac{n}{2e\log n}.}
\]

For a lower bound, create \(g\) unit groups in the first \(2g\) steps by alternating a fresh singleton with a group birth. Each of the remaining \(n-2g\) steps can use any of the \(g\) groups. This gives \(g^{n-2g}\) histories.

For the upper bound, let \(p\) be the total number of singleton pushes and \(g\ge1\) the number of births, so \(g\le p\). Record the locations of these two types of step. In the other \(n-p-g\) steps record a group label in \([g]\), numbering groups by birth order. To recover the entire history it suffices also to record an \(n\)-vector of nonnegative integers, giving the new group size at each birth and the decrease in group size at each ordinary step. The total size at births is at most \(p\), since each birth resets the leading count to zero. Subsequent decreases total at most the size at births. Thus this vector has sum at most \(2p\). The total for these \(p,g\) is at most

\[
\binom np\binom{n-p}g\binom{n+2p}{2p}g^{n-p-g}.
\]

The three binomial factors together are \(\exp(O(p\log(en/p)))\), uniformly in \(g\le p\le n\). If \(p\ge n/\sqrt{\log n}\), the logarithm of this bound is at most \(n\log n-n\sqrt{\log n}+O(n)\). For all smaller \(p\), the factors are uniformly \(\exp(o(n))\), and \(g^{n-p-g}\le g^{n-2g}\). There are at most \(n^2\) parameter pairs and one history without births. Hence, up to \(o(n)\) in the logarithm, the answer is the maximum of \((n-2g)\log g\). The real maximizer solves \(2g(1+\log g)=n\), so \(g\sim n/(2\log n)\). The nearest integer gives the same maximum to \(o(n)\). Substitution yields \(\log a_n=n(\log n-\log\log n-\log2-1)+o(n)\), as claimed.

This estimate also describes a uniformly sampled admissible permutation. Its number of left-to-right maxima is asymptotic in probability to \(u_n=n/(2\log n)\), and the proportion of its record blocks that are singletons tends to zero in probability. Indeed, for each fixed \(c>0\), the exponent at \(g=cu_n\) differs from its maximum by \(-n(c-1-\log c)+o(n)\). Strict concavity therefore suppresses both tails outside \((1\pm\varepsilon)u_n\) by an exponentially small probability. On this interval, each push beyond \(g\) costs the factor \(g^{-1}\) in the upper bound, so \(p-g\ge\varepsilon u_n\) likewise has exponentially small probability. There are exactly \(p\) record blocks, since only a push adds one. Each of the \(g\) births converts a different block to a nonsingleton. The number of singleton blocks is therefore at most \(p-g\).
