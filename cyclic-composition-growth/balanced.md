# The growth rate and balanced proportion of cyclic reverse-layered permutations

Hrishikesh Huilgolkar

Let $C_n$ be the number of permutations of $[n]$ with a single cycle that avoid both 132 and 213 in one-line notation. Such a permutation splits into increasing consecutive blocks, with each block above all the later blocks. Call the permutation **balanced** if a block ends at position $n/2$, and write $B_n$ for the balanced count when $n$ is even. Brice Huang asked for the exponential growth rate and conjectured that $B_n/C_n$ stays bounded below. [Huang, §5, Problem 5.1 and Conjecture 5.1](https://arxiv.org/pdf/1808.08462)

**Theorem.** There is a computable real number $R$ in $(0,1/3)$ such that

$$
C_n=\Theta(R^{-n/4}),\qquad B_{2m}=\Theta(R^{-m/2}).
$$

In particular, Huang's balanced-proportion conjecture holds. Both parities have the same base-two growth exponent $-\tfrac14\log_2 R$. The following series determines $R$ and gives explicit two-sided error bounds for computing it.

## 1. Two involutions and a finite count

Write $J(i)=n+1-i$. For a composition with specified block lengths let $K$ reverse each block in place. Its reverse-layered permutation is $JK$. The graph whose edges are the transpositions of the two involutions is a disjoint union of alternating paths and alternating even cycles (parallel edges are retained). On each path $JK$ gives one orbit: its two-edge steps run out to the end and return over the intervening vertices. On an alternating cycle those steps give two orbits. Thus cyclicity is equivalent to this graph being one path; an isolated vertex counts as a path. Its endpoints account for two fixed points of the involutions in total, with an isolated vertex counted twice. Since $J$ has $n\bmod2$ fixed points, precisely $2-(n\bmod2)$ blocks have odd length. These are Huang's reverse-layered description and odd-block criterion. [Huang, §§2 and 4](https://doi.org/10.1016/j.disc.2019.02.011)

For $k\ge1$ index $k$ sites by $0,1,\ldots,k-1$. A set $U\subseteq\{1,\ldots,k-1\}$ cuts these sites into consecutive blocks; write $K_U$ for their block reversal. Let $S(j)=j+1\pmod k$ and put

$$
h_k=\#\{(U,V): U\cap V=\varnothing,\ S K_U K_V\text{ is one }k\text{-cycle}\},\qquad
H(w)=\sum_{k\ge1}h_k w^k.
$$

Each internal position can belong to $U$, to $V$, or to neither, so $h_k\le3^{k-1}$. The following finite enumeration is included to make the strict inequality $R<1/3$ reproducible.

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $h_k$ | 1 | 1 | 4 | 7 | 22 | 41 | 113 | 261 | 608 | 1525 | 3601 | 8975 |

For each disjoint pair, the count traces the orbit of zero by $j\mapsto1+K_U(K_V(j))\pmod k$ and tests whether the first return takes $k$ steps. Independently, the verifier counts the same pairs by tracing the undirected path on $2k+1$ sites described below. The table gives

$$
\sum_{k=1}^{12}h_k3^{-k}=537377/531441>1.
$$

By monotonicity $H(R)=1$ has a unique solution in $(0,1/3)$. For $0<w<1/3$ the tail beyond degree $d$ is at most $w(3w)^d/(1-3w)$. These two polynomial inequalities, using the partial sum alone and then adding this tail, give converging rational enclosures for $R$ by bisection.

Write $F(w)=(1-H(w))^{-1}$. On $|w|=R$ equality in $|H(w)|\le H(R)$ together with $H(w)=1$ forces every term toward the positive real axis. The positive linear term forces $w=R$. This pole is simple because $H'(R)>0$. Analyticity inside $|w|<1/3$ and isolation of zeros therefore give

$$
[w^j]F(w)\sim \frac{R^{-j}}{R H'(R)}. \tag{1}
$$

## 2. The path counted by $h_k$

Consider the sites $1,\ldots,2k+1$. On $[2,2k+1]$ put the block reversals of lengths twice the parts determined by $U$. On $[1,2k]$ put the block reversals of lengths twice the parts determined by $V$. The first involution leaves site $1$ unmatched and the second leaves site $2k+1$ unmatched. Every internal vertex has degree two. Consequently this graph consists of one path between the two boundary sites and possibly some disjoint cycles.

To see exactly when it is a single path, start at the odd site $2j+1$ with $0\le j<k$. The $V$ edge takes it to the even site $2(K_V(j)+1)$. The $U$ edge then takes it to the odd site $2(K_U(K_V(j))+1)+1$. Identify the terminal odd site $2k+1$ with the starting site $1$. These paired steps induce precisely $SK_UK_V$ on the $k$ odd-site labels modulo $k$. Every even site occurs in one paired step, so the original path visits all sites if and only if this permutation is one cycle. The additional requirement $U\cap V=\varnothing$ means that the two lists of doubled parts have no equal proper partial sums.

For example, take $k=3$, $U=\varnothing$, $V=\{2\}$. The upper block has length 6 and the lower blocks have lengths 4 and 2. Starting at site 1 traces the path $1,4,5,6,3,2,7$.

## 3. Lower bound, with a middle cut preserved

Start from a cyclic composition $(1,T)$. For a pair $(U,V)$ counted by $h_k$, write $P$ and $Q$ for their lists of doubled parts (each has sum $2k$). Form

$$
(1,P,T,\operatorname{rev}(Q)).
$$

This adds $4k$ sites. The old diagram translates by $2k$, preserving the global reversal and all its block edges. Its old first site moves to $2k+1$. The new left-hand blocks act on $[2,2k+1]$. The far right blocks, folded across the global reversal, act on $[1,2k]$ with doubled parts $Q$. More explicitly, each of their folded edges expands to a global edge, a right block edge, and another global edge. Section 2 shows that these new edges extend the old path from its old first site to the new site $1$. Cyclicity is preserved.

Read the composition starting just after its first part and inward from its last part. The first equal positive cumulative length reached by both readings is exactly $2k$, since $U,V$ have no common internal cut. Thus the outer operation and its two lists can be removed uniquely. Every word of such operations gives a different composition from a fixed seed. The counts by total added size $4j$ have generating function $F(w)$ in $j$.

Use the seeds $(1),(1,1),(1,2),(1,1,2)$ of sizes $1,2,3,4$. They are all cyclic. The two even seeds have a cut at their midpoint. Every old positive cut is shifted by $2k$, including the cut after the initial 1, now after $(1,P)$. Hence a middle cut stays a middle cut. By (1) this proves $C_n=\Omega(R^{-n/4})$ for all residues and $B_n=\Omega(R^{-n/4})$ on both even residues.

## 4. Why arbitrary cyclic compositions have the same growth

A boundary is labelled $x$ when it follows site $x$. Fix the right endpoints of the odd blocks for the moment. Starting at the boundary $0$, the parity of successive cuts changes precisely at those endpoints. Within each open interval between endpoints, an internal cut can only have the parity of the preceding endpoint (or of 0 initially).

Fold the internal boundaries across the middle, so that each coordinate $1\le x<n/2$ contains positions $x$ and $n-x$. Mark the folds of the at most two odd endpoints and remove those coordinates from the intervals we encode. Endpoints at $n$ or at the middle are handled as edge marks. A mark, a possible middle boundary, and the identity of the side on which each endpoint lies require only a bounded number of bits once their locations are known. The open intervals between marks have two types.

* In an **aligned interval** the two rows allow their cuts at the same parity of $x$. They cannot both have a cut at such a coordinate, since $[1,x]\cup[n-x+1,n]$ would be a nonempty proper invariant subset of both involutions. Thus every pair of consecutive folded positions allows at most three choices.
* In a **staggered interval** one row allows cuts at one parity and the other at the opposite parity. Pair successive positions into cells, calling the row of the first position the lower row and that of the next position the upper row. Each cell contains one binary cut choice in each row. One unmatched position can be recorded separately.

There is at most one staggered interval. At an unmarked coordinate $x$, the two allowed parities agree precisely when the number of odd endpoints outside the central interval $(x,n-x)$ is even. Indeed, the parity change between $x$ and $n-x$ counts endpoints inside, reflection shifts parity by $n\bmod2$, and the total number of endpoints is congruent to $n$ modulo 2. As $x$ advances inward, the outside count is nondecreasing with values in $\{0,1,2\}$. An odd endpoint at $n$ already contributes to the first count. If two endpoints have the same fold, both enter at once.

In the staggered interval call a cell **marked on both rows** when both of its cut bits are present. Consider two successive such cells, separated by $k$ cell positions. Translate the lower cut of the first cell to 0; its upper cut is at 1. The corresponding cuts of the next cell are at $2k$ and $2k+1$. The intervening upper and lower blocks therefore have the two forms in §2. They have no common internal cut in cell coordinates because the chosen cells are successive. When the global reversal edges are contracted, the graph on $[1,2k+1]$ joins the rest only at its two ends. Every internal vertex already has both incident edges within this interval. A disjoint cycle there is impossible, since contracting edges of the original path leaves a path. Thus its cut lists give one of the $h_k$ choices.

The bound for an entire staggered interval can now be recorded exactly enough to sum over the unknown endpoints. In $m$ cells containing no cell marked on both rows there are at most $3^m$ possibilities. Otherwise the cells before the first and after the last such cell have three choices each; the first such cell contributes one unit of length, and the intervening gaps form a word counted by $F$. Therefore the cell counts are bounded coefficientwise by

$$
D(w)=\frac1{1-3w}+\frac{wF(w)}{(1-3w)^2}.
$$

There are at most three intervals in the entire fold. Pair the coordinates in each aligned interval as well, recording a possible leftover position separately. Given the ordered lengths in cells and the parities of the interval lengths, the locations of all removed marks are fixed once one specifies whether any endpoints coincide or lie at the outer or middle boundary. There are only a bounded number of these conventions, side choices and leftover bits, independent of $n$. In particular no factor polynomial in $n$ is charged for choosing positions of odd endpoints.

The total number of cells is $n/4+O(1)$, since each uses two folded boundary coordinates and at most two marks and three leftover coordinates were removed. Summing over all possible interval lengths is bounded by a constant times coefficients of

$$
(1-3w)^{-3}D(w)
$$

at the bounded set of integer indices $n/4+O(1)$. This also covers the case without a staggered interval. Because $R<1/3$, all factors besides $F$ are analytic at and on $|w|=R$. By the same simple-pole argument as in (1) these coefficients are $O(R^{-n/4})$. This proves the upper bound. Together with the middle-cut construction it proves $\inf_{m\ge1}B_{2m}/C_{2m}>0$.

## Verification and related work

Run `python renewal.py` to reproduce the table by two independent tests and the finite sum certificate. Run `python verify.py` for direct enumeration against Huang's first 17 tabulated values. The elementary inequalities in [the companion note](README.md) and the explicit finite construction in `collars.py` give additional checks. None of the finite checks assumes the experimentally fitted value of the exponent.

The 15-term check, `python renewal.py --terms 15`, also gives $h_{13}=21769$, $h_{14}=53926$, $h_{15}=133182$. Applying the tail estimate yields $0.400< -\tfrac14\log_2 R <0.444$. In particular, the limiting exponent exceeds $0.4$.

Duflo and Yu identify single-path diagrams with index-zero parabolic and seaweed subalgebras, construct operators preserving index, and prove eventual polynomial formulas with the number of blocks fixed relative to the rank. Their operators include special cases of the endpoint extensions. Lu studies the index of uniformly random pairs of compositions; here one starts with a single global reversal, and consecutive pairs of cuts one boundary apart isolate the path in §2. [Duflo and Yu, §5](https://arxiv.org/pdf/1409.7554) · [Lu](https://arxiv.org/abs/2610.25547)
