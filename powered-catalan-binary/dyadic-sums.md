# Binary sums for permutations avoiding \(1\!-\!23\!-\!4\)

Hrishikesh Huilgolkar · Local research note

In 2023, MathOverflow user231922 asked whether summing the first $2^n$ terms of a particular binary recurrence gives the number of permutations of $n+1$ letters avoiding $1$–$23$–$4$. It does, for every $n\ge0$. The pattern consists of four increasing values with the middle two in adjacent positions. [Original question and Martin Rubey’s partial answer](https://mathoverflow.net/questions/445425/sequence-that-sums-up-to-the-number-of-permutations-avoiding-the-pattern-1-23-4)

Define $b(0)=1$ and, for $h,t\ge0$,

$$
 b(2^h(2t+1))=\sum_{i=0}^h(i+1)b(2^it).
$$

To evaluate the dyadic sum without expanding all its terms, keep track of the extra power of two. Set

$$
 F_n(h)=\sum_{t=0}^{2^n-1}b(2^ht).
$$

We have $F_0(h)=1$ for every $h$. In $F_{n+1}(h)$, the even values of $t$ contribute $F_n(h+1)$. The odd values give the sum in the defining recurrence, so

$$
 F_{n+1}(h)=F_n(h+1)+\sum_{i=0}^{h}(i+1)F_n(i).           \tag{1}
$$

Equivalently, $F_n(h)$ counts $n$-step walks starting at height $h$ under the following rule. A walk may rise from $h$ to $h+1$ in one way, or move from $h$ to any $i\le h$ in $i+1$ distinguishable ways. Induction on $n$ proves this interpretation directly from (1).

Now let $C_n(j)$ count those walks starting at zero and ending at height $j$. Count by the final step to obtain

$$
 C_{n+1}(j)=C_n(j-1)+(j+1)\sum_{h=j}^{n}C_n(h),
 \qquad C_0(j)={\bf1}_{j=0},\qquad C_n(-1)=0 .
$$

This is David Callan’s recurrence for his row entry $u(n+1,j+1)$, with the same initial row $u(1,1)=1$. Callan proved that $\sum_{k=1}^{n+1}u(n+1,k)$ counts precisely the desired avoiding permutations of $n+1$ letters. Summing the endpoint counts therefore gives

$$
 \boxed{\displaystyle \sum_{t=0}^{2^n-1}b(t)
 =F_n(0)=\sum_{j=0}^{n}C_n(j)=a(n+1).}
$$

For example, when $n=3$ the first eight terms of $b$ sum to $23$. Of the $24$ permutations of four letters, only $1234$ contains the pattern. The walk rule is the established production rule for the powered Catalan numbers. The deduction here is the parity split relating this rule to the binary recurrence in the question. Rubey’s answer reports computational evidence for a finer statistic on the avoiding permutations. [Callan’s original recurrence and bijection](https://arxiv.org/pdf/1008.2375) · [OEIS A113227, including the production matrix](https://oeis.org/A113227)

## What an individual binary word counts

Fix $N\ge1$. Write $0\le t<2^{N-1}$ as a binary word of exactly $N-1$ bits, including leading zeros. Index the bits from left to right by $1,\ldots,N-1$, and write $I(t)$ for the set of labels whose bit is one. Then $b(t)$ counts the increasing ordered trees on $0,1,\ldots,N$ whose leaves increase from left to right and whose internal vertices other than the root have label set $I(t)$. An increasing ordered tree has an order on the children of each vertex and increasing labels along each path from the root.

To prove this, start with the single edge from $0$ to $1$ and read the bits from right to left. Suppose the current root degree is $h+1$. Increase each existing nonroot label by one and insert a new vertex with label $1$. A zero inserts a new leaf as the leftmost child of the root, taking the height parameter to $h+1$. A one makes the new vertex a child of the root and reparents a nonempty contiguous group of the old root children under it. To finish at root degree $i+1$, it must take $h-i+1$ children, with $i+1$ choices of their starting position for each $0\le i\le h$. Both operations preserve the increasing leaf order. Deleting or contracting the edge to vertex $1$ recovers the old tree, precisely as in Callan’s Section 2. All old nonroot vertices retain their leaf or internal status. After the remaining insertions, the newly created vertex carries the label of its bit.

For completeness, the number of ways to process any prescribed remaining word of integer value $w$, from height $h$, is $b(2^h w)$. For an even $w=2q$, the forced rise leaves the same expression $b(2^{h+1}q)$. For $w=2q+1$, the choices just described give $\sum_{i=0}^h(i+1)b(2^iq)$. The empty word has one completion, and adding zero bits at the left end leaves this count unchanged. This proves the claim for every binary word.

## How many of Rubey’s values are marked

For a permutation $\pi$, let $R(\pi)$ consist of the first values of its maximal consecutive increasing runs which are not right-to-left maxima. Rubey asked empirically about the full distribution of the set of values. The following polynomial identity proves its distribution by cardinality for every $N$.

$$
\sum_{\pi\in\operatorname{Av}_N(1\!-\!23\!-\!4)}z^{|R(\pi)|}
=\sum_{0\le t<2^{N-1}} b(t)\,z^{|I(t)|}.
$$

Indeed, the complement of $R(\pi)$ is the union of the ascent tops and the right-to-left maxima. Reverse the permutation and replace each value $j$ by $N+1-j$. This operation preserves avoidance of the specified pattern. In the resulting permutation $\sigma$, the corresponding set is the union of the ascent initiators and the left-to-right minima. In Section 5.3 of Callan’s bijection, the number of blocks is exactly this union’s cardinality. Each ascent initiator starts one block. Each left-to-right minimum either initiates an ascent or is the sole entry in its left-to-right minimum segment and starts a singleton block. The remaining steps of Sections 5.3 and 6 keep the number of blocks. Under Sections 5.2 and 5.1, each block comes from one plateau of the Stirling permutation and hence one tree leaf. Thus the number of nonroot internal vertices of the corresponding tree is $N-(N-|R(\pi)|)=|R(\pi)|$. The individual-word tree result now gives the identity. [Callan, Sections 5–6](https://arxiv.org/pdf/1008.2375) · [Rubey’s description of the statistic](https://mathoverflow.net/questions/445425/sequence-that-sums-up-to-the-number-of-permutations-avoiding-the-pattern-1-23-4)

The argument above preserves the number of marked labels. A direct insertion and deletion proof establishes Rubey’s equality for each particular set of marked permutation values in the [companion note](run-minima.md).
