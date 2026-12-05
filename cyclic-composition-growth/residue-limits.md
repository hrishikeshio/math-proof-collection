# Limiting balanced proportions for cyclic reverse-layered permutations

**Hrishikesh Huilgolkar** · Working note, 2 December 2026

Let $C_n$ count the one-cycle permutations of $[n]$ that avoid 132 and 213. Such a permutation has a unique composition of $n$ into increasing blocks, with all entries of each block larger than all entries of later blocks. For even $n$, let $B_n$ count those compositions with a cut after position $n/2$. Brice Huang conjectured that $B_n/C_n$ stays bounded away from zero. Robert Laudone later developed a reduction with four inverse moves and proved a growth lower bound and several balanced-composition results. [Huang, §5, Conjecture 5.1](https://arxiv.org/pdf/1808.08462#page=15) · [Laudone, §§3, 4, 6](https://arxiv.org/html/2607.21466v1)

We refine the [earlier local growth proof](balanced.md) by identifying a reversible part of its upper-bound encoding. We use its finite certificate and its notation for the positive root $R<1/3$. No new numerical enumeration is required.

**Result.** For each $s=0,1,2,3$ there is a positive $c_s$ such that $C_{4j+s}\sim c_sR^{-j}$. For $s=0,2$ the proportion $B_{4j+s}/C_{4j+s}$ has a limit $p_s$ strictly between zero and one. The errors in these normalized limits decrease exponentially in $j$. In particular, $C_{n+4}/C_n\to1/R$ without a residue restriction. The argument leaves open whether $p_0=p_2$ and does not assign a numerical value to either limit.

## The cut representation

Let $J$ reverse all positions, and let $K$ reverse each block of a composition in place. The permutation is $JK$. The transposition edges of these two involutions form alternating paths and cycles. Single-cycle permutations correspond exactly to a diagram that is one path, with an isolated vertex counted as a path. Each odd-length block gives one unmatched site of $K$. Thus a cyclic composition has one odd block at odd sizes and two at even sizes. These facts are due to Huang.

Fold the diagram by contracting the $J$ edges. The left half provides one row of block cuts and the reflected right half another. A cut coordinate $x$ records positions $x$ and $n-x$, with $1\le x<n/2$. As in the earlier proof, mark the folded right endpoints of odd blocks and exclude these coordinates from the intervals; keep the middle and outside boundary conventions separately. On each open interval each row's allowed cuts have a fixed parity. There are at most three intervals and at most one in which these parities differ. Indeed the parities differ when the number of odd block endpoints already passed from the two outer ends is odd, and this number increases from zero to at most two. Endpoints at $n$ are counted from the beginning.

In this staggered interval, group successive folded coordinates in pairs beginning at its outside end, leaving its last coordinate unpaired if needed. Each pair, called a cell, has one possible cut in each row. In that interval name the row permitting the first coordinate of each pair the lower row. A *double cell* has both cuts. These choices of alignment, start and row order are deterministic.

## A reversible splice

Consider two consecutive double cells. Translate the first lower cut to coordinate $a$; its upper cut is at $a+1$. Suppose the next lower and upper cuts are at $a+2k$ and $a+2k+1$. Delete exactly the following two sets of original sites, reading each row toward the middle:

| Folded row | Sites deleted, inclusively |
| --- | --- |
| Lower | $a+1,\ldots,a+2k$ |
| Upper | $a+2,\ldots,a+2k+1$ |

Both deletions remove whole blocks, all of even length. Their two lists of lengths, divided by two, are compositions of $k$. Their internal partial sums are disjoint, because the chosen double cells were consecutive. Within the folded diagram on $a+1,\ldots,a+2k+1$, each internal site has both row edges inside the interval. Only its two endpoints can have edges to the exterior. The local diagram is a path between those endpoints, possibly accompanied by disjoint cycles. The latter cannot occur in a cyclic composition.

After deletion the new folded site $a+1$ takes its lower-row representative from the old site $a+2k+1$ and its upper-row representative from the old site $a+1$. Earlier sites stay put and later sites translate by $2k$. Thus deletion fuses the two ends of this local path and contracts the rest of the path with them. It preserves the single-path property. It also preserves the middle-cut status: on each outer side exactly $2k$ sites were removed and all cuts at the middle stay in place relative to it.

Conversely, at a double cell read the lower cut at $a$ and the upper cut at $a+1$. Insert a list of even blocks of total size $2k$ immediately after the lower cut and a second such list immediately after the upper cut, in the indicated folded row orders. Choose the two lists with disjoint internal partial sums and with their local folded diagram a path. The fused site splits into the two ends of this path, with at most one old incident edge assigned to each end, so a single old path remains a single path. The old double cell becomes two consecutive double cells. No odd endpoint is created, deleted or passed by the insertion. Fold coordinates farther inward shift by the even amount $2k$, so the allowed cut parities and the deterministic alignment are preserved. The original left/right convention is also preserved if the two row roles happen to be reversed. At the middle, both original halves grow equally.

For clarity, the number $h_k$ of allowed insertions is exactly that of §2 of the earlier proof. Label $k$ sites by $0,\ldots,k-1$, let $U,V\subseteq\{1,\ldots,k-1\}$ be the disjoint internal partial sums in the upper and lower lists after halving, and let $K_U,K_V$ reverse the corresponding blocks. Write $S(i)=i+1\pmod k$. Tracing alternating row edges identifies the two ends of the local path and gives the return permutation $SK_UK_V$. The local diagram is one path precisely when this permutation is one $k$-cycle. This criterion depends only on the two lists, not the exterior.

For example, $(1,2,2,1,2,2,2)$ has size twelve, odd-block endpoints 1 and 6, and double cells at folded coordinate pairs $(2,3)$ and $(4,5)$. The single intervening splice removes one length-two block from each side. The resulting composition $(1,2,1,2,2)$ has size eight and one double cell at $(2,3)$. The middle cut moves from 6 to 4.

## Exact generating functions

Leave a composition unchanged if it has no double cell. Otherwise collapse every gap between consecutive double cells, reading from the outside to the inside. The result has exactly one double cell. Retain the ordered list of the removed pairs of block lists. The splice reconstructs the composition uniquely by inserting the pairs in the recorded order, each time continuing at the newly made inner double cell. This is a bijection between cyclic compositions having a double cell and pairs consisting of a cyclic composition with exactly one double cell and a finite sequence of allowed insertions. The sequence may be empty. Each insertion of type $k$ adds $4k$ sites.

For fixed $s$ write $D_{i,s}(w)$ for the series whose $w^j$ coefficient counts cyclic compositions of size $4j+s$ with exactly $i$ double cells, for $i=0,1$. Set the size-zero count to zero. Define $H(w)=\sum_{k\ge1}h_kw^k$. The bijection gives the exact identity

$$\sum_{j\ge0} C_{4j+s}w^j = D_{0,s}(w)+\frac{D_{1,s}(w)}{1-H(w)}.$$

The same identity holds for the balanced counts, using $D^B_{i,s}$ for balanced base compositions, and for the unbalanced counts, using $D^U_{i,s}$.

All the $D$ series converge for $|w|<1/3$. There are at most polynomially many ways to locate the two odd endpoints and the possible single double cell. In each aligned interval the simultaneous cuts at a folded coordinate are forbidden in a cyclic diagram, since they would isolate two matching end segments as a proper invariant set. Thus each pair of coordinates permits at most three choices. In the staggered interval each ordinary cell likewise has at most three choices when a double cell is disallowed. The endpoint bits, middle bit, and unpaired coordinates have bounded multiplicity. This bounds each coefficient by $O((j+1)^3 3^j)$.

The earlier note gives $h_k\le3^{k-1}$, $H(R)=1$ for a unique $R\in(0,1/3)$, and $h_1=1$. There is no second solution $H(w)=1$ on $|w|=R$: equality in the triangle inequality would force all terms, including the positive linear term, to have positive real argument. The pole is simple since $H'(R)>0$. Hence for some $\rho$ with $R<\rho<1/3$ the coefficients satisfy

$$C_{4j+s}=\frac{D_{1,s}(R)}{R H'(R)}R^{-j}+O(\rho^{-j}).$$

This follows by subtracting the indicated simple pole and choosing a circle $|w|=\rho$ strictly before any other pole. The same reasoning applies to either middle-cut status.

The lower constructions in the earlier note imply $D_{1,s}(R)>0$ for all four residues and $D^B_{1,s}(R)>0$ for the two even residues: if one vanished, the corresponding counts would grow strictly more slowly than $R^{-j}$. To get positivity also for unbalanced compositions, use the earlier outer-extension operation with starting compositions $(1,3)$ and $(1,5)$. Each gives a single cyclic shift, has no middle cut, and represents one even residue class. Each extension inserts equal lengths outside the old middle, leaving it uncut. The extensions can be decoded uniquely as in §3 of the earlier note. Thus their generating series per seed contains a copy of $1/(1-H(w))$, giving the same exponential lower bound in both even residues. It follows that $D^U_{1,s}(R)>0$.

Consequently the two limiting balanced proportions are

$$p_s=\frac{D^B_{1,s}(R)}{D_{1,s}(R)}\in(0,1),\qquad s=0,2.$$

The estimates give geometric convergence of the normalized counts and proportions. They refine the earlier order-of-growth bounds; they do not rely on fitting the observed proportions. Priority and external mathematical review remain to be established.
