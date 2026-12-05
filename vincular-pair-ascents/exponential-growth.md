# Growth of permutations avoiding two separated increasing pairs

Hrishikesh Huilgolkar · Local research note

Let $A_n$ count permutations avoiding the vincular pattern $12$–$34$. This means that there are no two ascents in positional order for which both values of the first ascent are smaller than both values of the second. Set $p_n=A_n/n!$ and $\rho=\log4$. Then

$$
 \lim_{n\to\infty}p_n^{1/n}=\frac1{\log4},\qquad
 \rho^{-n}\exp(c n^{1/3})\le p_n\le \rho^{-n}\exp(C n^{1/3})
$$

for absolute constants $C>c>0$ and all sufficiently large $n$. The same conclusion applies to the count of naturally labelled posets on $[n]$ having neither a three-element chain nor an induced disjoint union of two two-element chains, after division by $n!$. Bevan, Cheon and Kitaev established the bijection and proved the lower bound on the exponential growth constant in Proposition 12. Their Conjecture 13 predicts the exact exponential constant, and their Conjecture 14 predicts a finer correction $A\mu^{n^{1/3}}n^\beta$ with estimated $\mu\approx37.9$. The elementary argument below gives the exponential constant and proves that the logarithm of the correction has order $n^{1/3}$. [Bevan, Cheon and Kitaev, European Journal of Combinatorics 126 (2025), 104117](https://doi.org/10.1016/j.ejc.2024.104117) · [Primary preprint](https://arxiv.org/abs/2311.08023)

## A threshold which can only move down

Let $X_1,\ldots,X_n$ be independent uniform variables on $[0,1]$. Their ranks form a uniform permutation, so avoidance has probability $p_n$. For each position $i$ let $T_i$ be the minimum top value among all ascents wholly contained in positions $1,\ldots,i$, with default value $1$. The sequence $T_i$ decreases weakly. If $X_i<X_{i+1}$, avoidance requires $X_i\le T_i$, since an earlier smaller ascent top would give the forbidden pair. An earlier ascent ending at position $i$ has top exactly $X_i$ and cannot contradict this condition. Conversely, any occurrence gives a strict violation at the start of its second ascent. For every ascent, $T_{i+1}\le X_{i+1}$ by definition.

Partition $[0,1]$ into ordered intervals called bins and group the positions into maximal consecutive blocks throughout which $T_i$ belongs to one bin. Endpoints shared by bins can be assigned to either fixed side, with $1$ always in the last bin. Each bin is visited at most once. Within a block belonging to $[a,b]$, any ascent has bottom at most $b$ and top at least $a$. Thus every consecutive run of values below $a$ is decreasing, as is every consecutive run of values above $b$. Call this the relaxed condition for the bin. At the first position $i$ of any block except the initial one we also have $X_i\in[a,b]$. Indeed a change of bin requires a strict drop in $T_i$, and then $T_i=X_i$ is the top of a new ascent.

## The probability for one bin

Write $l=a$, $h=1-b$, and $\delta=b-a$. For a formal variable $z$, a nonempty decreasing run of low values contributes $L=e^{lz}-1$ to the ordinary generating function for its probabilities, since a run of length $r$ has probability $l^r/r!$. The analogous high-run series is $H=e^{hz}-1$. In a string without middle values the two kinds of runs alternate, so the series, including the empty string, is

$$ F_{a,b}(z)=\frac{(1+L)(1+H)}{1-LH}. $$

A middle value in $[a,b]$ separates two such strings and has weight $\delta z$. Thus the series for the relaxed condition on a whole block is

$$ G_{a,b}(z)=\frac{F_{a,b}(z)}{1-\delta z F_{a,b}(z)}. \tag{1} $$

For the lower bound take $a=b=1/2$. Every ascent now crosses $1/2$, so two successively higher disjoint ascent intervals are impossible. The series enumerating the probabilities of these configurations reduces to

$$ \frac{e^{z/2}}{2-e^{z/2}}. $$

Its unique singularity of smallest modulus is a simple pole at $z=\rho$, with principal part $2/(\rho-z)$. Subtracting that pole leaves a function analytic in a disk of radius greater than $\rho$. Its coefficients therefore give $p_n\ge(2/\rho+o(1))\rho^{-n}$. This also gives a direct independent proof of the published exponential lower bound.

## Summing over possible threshold changes

Index the bins from bottom to top, with the top bin denoted by $B_*$. For $B=[a,b]$ let $G_B=G_{a,b}$ and $\delta_B=b-a$. For a block in any bin below $B_*$, the requirement on its first coordinate bounds its probability series coefficientwise by $\delta_B z G_B(z)$. The first coordinate is independent of its suffix, which must satisfy the relaxed condition. Ignore any relation between the last and the first coordinates of successive blocks. For each fixed set of visited bins and fixed block lengths the coordinate sets are disjoint. Independence and a union bound consequently give

$$
 \sum_{n\ge0}p_nz^n
 \ \preceq\ G_{B_*}(z)\prod_{B\ne B_*}\bigl(1+\delta_BzG_B(z)\bigr). \tag{2}
$$

Here $\preceq$ means coefficientwise upper bound. Skipped bins contribute $1$. Every block decomposition is listed in the unique descending order of its visited bins.

For $z=\rho-\epsilon$, with $0<\epsilon<\rho-1$, and $m=(a+b)/2$, the denominator of $F$ satisfies

$$
 1-LH\ \ge\ 1-(e^{mz}-1)(e^{(1-m)z}-1)
 =e^{z/2}\{2\cosh(z(m-1/2))-e^{z/2}\}
 \ \ge\ c_0\bigl(\epsilon+(m-1/2)^2\bigr)
$$

with an absolute $c_0>0$. The first inequality uses $l\le m$ and $h\le1-m$. The last uses $2-e^{z/2}=2(1-e^{-\epsilon/2})$, $z\ge1$, and $\cosh u\ge1+u^2/2$. The numerator of $F$ is at most $4$. We may therefore choose an absolute $c_1>0$ so small that any bin with

$$\delta_B\le c_1\bigl(\epsilon+(m-1/2)^2\bigr) \tag{3}$$

has $\delta_BzF_B(z)\le1/2$, hence $G_B(z)\le2F_B(z)$ and $1+\delta_B zG_B(z)\le2$.

There exists a partition satisfying (3) with $O(\epsilon^{-1/2})$ bins. To see this, let $d=\sqrt\epsilon$. Subdivide the central band $|m-1/2|\le d$ into intervals of width at most $c_1\epsilon$ using $O(1/d)$ intervals. On each side subdivide the band of distances $[2^j d,2^{j+1}d]$ from $1/2$ into intervals of width at most $c_1(2^jd)^2$, stopping at the boundary of $[0,1]$. This uses at most $1+O(1/(2^jd))$ per nonempty band. Summing proves the estimate. For the initial bin the uniform bound $G_{B_*}(z)=O(1/\epsilon)$ suffices.

Evaluating (2) gives $\sum p_n(\rho-\epsilon)^n\le\exp(C_1/\sqrt\epsilon)$. Nonnegativity then yields

$$ p_n\le (\rho-\epsilon)^{-n}\exp(C_1/\sqrt\epsilon). $$

Taking $\epsilon=n^{-2/3}$ for sufficiently large $n$ proves $p_n\le\rho^{-n}\exp(C n^{1/3})$. Together with the fixed-threshold lower bound this proves the exponential growth limit.

## A matching elementary lower bound on the logarithmic correction

For a threshold $u$ near $1/2$, let $q_m(u)$ be the probability that a word of $m$ uniform variables starts below $u$, ends above $u$, and every monochromatic run decreases, with colors indicating which side of $u$ an entry occupies. For $m\ge2$ and $|u-1/2|\le 1/4$ there are absolute constants $c_2,C_2>0$ such that

$$q_m(u)\ge c_2\rho^{-m}\exp(-C_2m(u-1/2)^2). \tag{4}$$

At $u=1/2$ the generating function is $LH/(1-LH)$ with $L=H=e^{z/2}-1$. It has a positive simple pole at $\rho$ and no other singularity of that modulus, so $q_m(1/2)\ge c_2\rho^{-m}$ for every $m\ge2$, after adjusting $c_2$ over finitely many strictly positive terms. At general $u$, the contribution from words with $r$ low entries is proportional to $u^r(1-u)^{m-r}$. Reversal of the word and reflection of each coordinate about $1/2$ interchange the color counts while preserving the defining run-order conditions. Thus the proportionality coefficients for $r$ and $m-r$ agree. Pairing the terms and applying the arithmetic-geometric mean inequality gives $q_m(u)\ge[4u(1-u)]^{m/2}q_m(1/2)$, which implies (4).

Choose $K\ge2$ ordered thresholds $u_j=1/2+d-j\delta$, $1\le j\le K$, with $\delta=2d/K$ and $0<d\le1/4$. Form a word from $K$ successive fixed-threshold blocks of lengths $m_j\ge2$, each satisfying the event counted by $q_{m_j}(u_j)$. Before block $j$, for $2\le j\le K$, insert two additional entries. The first is below $u_j$, and the second lies in $[u_j,u_{j-1})$. This distinguished ascent has probability $u_j\delta\ge\delta/4$. Both joins to its neighbors are descents. All ascents in the $j$-th part, including its distinguished ascent, cross $u_j$. An ascent in an earlier part has top at least its own threshold, hence at least the threshold of any later part. Thus the entire word avoids $12$–$34$.

Distinct choices of the block lengths give disjoint events. Indeed the distinguished ascent in part $j$ is the first ascent whose top is smaller than $u_{j-1}$, as earlier parts have ascent tops at least $u_{j-1}$. This recovers all boundaries from the word. For large $n$, permit each of $m_1,\ldots,m_{K-1}$ to take any integer from $2$ through $\lfloor n/(2K)\rfloor$, and use $m_K$ to bring the total length, including the $2(K-1)$ extra entries, to $n$. If $K=o(n)$, all the resulting $m_K$ are at least $2$ and there are at least $(n/(3K))^{K-1}$ length vectors for sufficiently large $n$. Independence of disjoint coordinates, (4) and $\sum_jm_j=n-2(K-1)$ give, for an absolute $c_3>0$,

$$p_n\rho^n\ge c_2\exp(-C_2 n d^2)
\left(c_3\frac{nd}{K^2}\right)^{K-1}. $$

Take $d=b n^{-1/3}$ and $K=\lfloor a n^{1/3}\rfloor$. First choose a small fixed $k>0$ such that $\log(c_3/k^2)>1$, then put $a=k\sqrt b$. For a sufficiently small fixed $b>0$ we have $a\log(c_3/k^2)>2C_2b^2$. The displayed bound now yields $p_n\rho^n\ge \exp(c n^{1/3})$ for some $c>0$ and all sufficiently large $n$.
