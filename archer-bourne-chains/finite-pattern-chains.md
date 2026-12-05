# Counting arbitrary finite chains of patterns in powers of rotation sums

**Hrishikesh Huilgolkar** · Local mathematical manuscript · 5 December 2026

Kassie Archer and Noel Bourne ask in §5 for an enumeration of permutations avoiding \(312\) and \(321\) whose higher powers avoid specified classical patterns, including chains imposing a different pattern at each power. Here is an explicit rational generating function for every fixed finite chain. Its matrix is determined by the forbidden patterns and powers alone. For example, if both the square and cube must avoid \(2143\), the number at size \(n\ge5\) is \((3n^2-15n+26)/2\). [Original question, §5](https://arxiv.org/html/2505.05218v3#S5) · [Published paper](https://doi.org/10.46298/dmtcs.17199)

## The formula

Fix a finite nonempty list of tests \((k_j,\sigma_j)\). Each \(k_j\) is a positive integer, and \(\sigma_j\) is a nonempty permutation of any finite length. The test asks that \(\pi^{k_j}\) have no subsequence with relative order \(\sigma_j\). Let \(a_n\) count the permutations of \(1,\ldots,n\) that avoid \(312\) and \(321\) and pass all tests. Include \(a_0=1\).

By Archer and Bourne's Lemma 3.1, uniquely write \(\pi\) as a direct sum of blocks \(\epsilon_d=23\cdots d1\), with \(\epsilon_1=1\). The block sizes, in order, form a composition of \(n\). In a direct sum all positions and values in one block precede those in every later block. Every power acts separately in each block. If \(r=k\bmod d\), the one-line list of \(\epsilon_d^k\) consists of \(r+1,\ldots,d\) followed by \(1,\ldots,r\). [Archer and Bourne, §3](https://arxiv.org/html/2505.05218v3#S3)

For each test \(j\), split \(\sigma_j=\gamma_{j,1}\oplus\cdots\oplus\gamma_{j,m_j}\) into its indecomposable direct-sum components. To find the cuts, split after each proper prefix of length \(b\) whose values constitute \(1,\ldots,b\). Maintain a state \(p=(p_j)_j\) with \(0\le p_j<m_j\), initially all zero. On reading a block size \(d\), define
\[
       q_j=\max\{q\in[p_j,m_j]:\
         \gamma_{j,p_j+1}\oplus\cdots\oplus\gamma_{j,q}
                       \text{ occurs in }\epsilon_d^{k_j}\}.
\]
The sum with \(q=p_j\) means the empty pattern. Discard the transition whenever any \(q_j=m_j\), and otherwise move to \(q=(q_j)_j\).

This uses only lengths and comparisons inside the target patterns. An increasing pattern of length \(u\) fits a block exactly when \(u\le\max(r,d-r)\). Every other subsequence that can occur consists of a nonempty increasing run of larger entries followed by a nonempty increasing run of smaller entries. For that pattern to fit, its two run lengths must be at most \(d-r\) and \(r\), respectively. These alternatives follow by taking a subsequence of exactly the two displayed runs in the powered block.

Let \(K=\max k_j,\ L=\max|\sigma_j|,\ D=K+L\). Define a zero-one matrix \(M_d\) indexed by the allowed states, putting a one at each allowed transition \(p\to q\) just described. For all \(d\ge D\) we have \(k_j\bmod d=k_j\) and \(d-k_j\ge L\). Thus \(M_d=M_D\) throughout that range. Put
\[
          W(x)=\sum_{d=1}^{D-1}x^dM_d+\frac{x^D}{1-x}M_D.
\]
Then the desired answer at every size is
\[
                 \boxed{\displaystyle \sum_{n\ge0}a_n x^n
                    = e_0^{\mathsf T}(I-W(x))^{-1}{\bf1}.}
\]
Here \(e_0\) selects the initial state and \({\bf1}\) accepts every surviving state. The matrix has at most \(\prod_j m_j\) states and is upper triangular in any linear extension of componentwise order. In particular the formula gives an ordinary constant-coefficient linear recurrence for the counts at sufficiently large \(n\). With no tests, the original composition count gives \(a_n=2^{n-1}\) for \(n\ge1\).

## Why the longest prefix suffices

After reading any number of blocks, \(p_j\) before rejection is exactly the largest number of initial components of \(\sigma_j\) whose direct sum has appeared as a subsequence. Consider a partial occurrence finishing in the next block. Its portion in earlier blocks consists of the smallest values in that occurrence, by the direct-sum order. Therefore its cut must be at a component boundary. Suppose its final component index is \(b>p_j\) and its earlier portion ends at \(c\le p_j\). The new block realizes all components from \(c+1\) through \(b\). Discarding the extra components through \(p_j\) leaves a realization of \(p_j+1,\ldots,b\). Conversely every such realization can follow the previous occurrence of the prefix ending at \(p_j\). This proves the update by induction. Separate tests can use different subsequences of the same blocks, so their updates may be taken simultaneously.

Each surviving path of \(s\) blocks contributes the generating function \(e_0^{\mathsf T}W^s{\bf1}\). The path records successive block sizes through their weights, and every composition gives exactly one deterministic path or is rejected. Summing over \(s\ge0\) proves the formula as a formal power series since \(W(0)=0\).

## Which tests change the answer?

A pattern can ever occur in the \(k\)-th power of an eligible permutation precisely when every indecomposable component is either a singleton or an increasing run of \(u\ge1\) high entries followed by an increasing run of \(v\) low entries with \(1\le v\le k\). For necessity, an indecomposable component that has entries in two source blocks would split at the boundary. Within one block the low run has length \(k\bmod d\le k\). For sufficiency, use one singleton block for each singleton and one block of length \(k+u\) for each nontrivial component. Its \(k\)-th power has high run of length \(u\) and low run of length \(k\). Concatenation supplies the entire pattern.

Thus either every test is vacuous and \(a_n=2^{n-1}\) for \(n\ge1\), or the fraction of eligible permutations passing the tests decreases exponentially in \(n\). To see the second assertion, fix a witness composition of total size \(w\) for any one attainable forbidden pattern. In a uniform composition of \(n\), each of the \(n-1\) internal gaps is independently a cut with probability \(1/2\). A prescribed string of \(w+1\) consecutive gap decisions can require a cut at each end of the witness and its exact cuts in between. It then appears as consecutive whole blocks. Since the powered permutation acts as a direct sum, this forces the forbidden pattern. Disjoint strings of \(w+1\) gap decisions are independent, giving
\[
        \frac{a_n}{2^{n-1}}\le
         (1-2^{-(w+1)})^{\lfloor(n-1)/(w+1)\rfloor}.
\]

## Example with constraints after two and three repetitions

Demand that both \(\pi^2\) and \(\pi^3\) avoid \(2143\). This pattern consists of one inversion followed by another on larger values, \(21\oplus21\). A single powered block can supply one inversion precisely when \(d\nmid k\). Its two-run form precludes supplying both. At each power, at most one block with \(d\nmid k\) is therefore permissible. The single-cube statement was already formalized independently. [Prior \(2143\) result](https://the-omega-institute.github.io/trureturing-mdbook/Library/Dynamics/archer2026pattern.html)

Blocks of size one are unrestricted. A block of size two uses only the allowance for the cube. A block of size three uses only the allowance for the square. Every block of size four or greater uses both. There may thus be no exceptional block, one of any size at least two, or exactly one block of size two and one of size three, in either order. Inserting strings of singletons before, between and after gives
\[
 \frac1{1-x}+\frac{x^2+x^3+x^4/(1-x)}{(1-x)^2}
              +\frac{2x^5}{(1-x)^3}
       =\frac{1-2x+2x^2+2x^5}{(1-x)^3}.
\]
Taking coefficients gives \((3n^2-15n+26)/2\) for \(n\ge5\). For ten cards this is **88** out of the **512** permutations satisfying the two initial restrictions.

In fact there is a direct formula when \(2143\) is forbidden at any two specified powers \(k,l\). Write \(H(x)=\sum_{d\mid\gcd(k,l)}x^d\), \(B(x)=\sum_{d\mid k,\ d\nmid l}x^d\) and \(C(x)=\sum_{d\mid l,\ d\nmid k}x^d\). The unlimited blocks contribute \(H\). One exceptional block may have any length outside \(H\), while two exceptional blocks must have one length from \(B\) and one from \(C\). The resulting generating function is
\[
   \frac1{1-H}+\frac{x/(1-x)-H}{(1-H)^2}+\frac{2BC}{(1-H)^3}.
\]
For a list of powers \(k_j\) and forbidden patterns of \(b_j\) consecutive direct-sum copies of \(21\), the number of components from distinct blocks contributing an inversion at test \(j\) must be below \(b_j\). Accordingly take
\[
     \left(1-\sum_{d\ge1}x^d\prod_{j:\,d\nmid k_j} y_j\right)^{-1}
\]
and sum the coefficients of all monomials in the \(y_j\) with exponents \(0\le a_j<b_j\), leaving the length variable \(x\) free. The sum over \(d>\max k_j\) is a single geometric series. This recovers the two-power formula and allows any finite upper bounds on the numbers of contributing blocks.

## A sharp cutoff for an increasing pattern

The same block argument sharpens the cutoff in Archer and Bourne's Proposition 3.7. Let \(s\ge1\) and forbid an increasing subsequence of length \(s+1\) in \(\pi^k\). Its longest increasing subsequence has exactly \(\sum_d\max(r,d-r)\) entries, summed over its blocks with multiplicity. The choices are independent between blocks and concatenate in order. Since \(\max(r,d-r)\ge d/2\), the deck length is at most \(2s\). Equality at \(2s\) requires that every block be of size \(2a\) with \(a\mid k\) and \(k/a\) odd. Every such block contributes exactly \(a\) to the length of the increasing subsequence. Thus equality is achievable precisely when \(2^{\nu_2(k)}\mid s\), where \(\nu_2(k)\) is the exponent of two in \(k\). Indeed every allowed \(a\) is divisible by \(2^{\nu_2(k)}\) and that smallest value itself is allowed. [Proposition 3.7](https://arxiv.org/html/2505.05218v3#S3)

For the square \(k=2\), the **largest deck** permitting avoidance is \(2s\) when \(s\) is even and \(2s-1\) when \(s\) is odd. For even \(s\) the unique attaining composition consists entirely of fours. For odd \(s\), take a singleton and \((s-1)/2\) fours. There are exactly \(s\) attaining compositions at this length. To see this, the total of the imbalances \(2\max(r,d-r)-d\) must be one, so precisely one block has imbalance one. For \(k=2\) its possible sizes are \(1,3,5\), of increasing-subsequence lengths \(1,2,3\). All other blocks have size four and contribute two each. To make \(s\) odd the exceptional block is a singleton or a five. Their possible positions number \((s+1)/2\) and \((s-1)/2\) respectively, including at \(s=1\).

For any fixed power \(k\), the defect from \(2s\) in the largest deck is eventually periodic, with an explicit onset and a finite formula. Put \(h=2^{\nu_2(k)}\), \(\ell_d=\max(r,d-r)\), \(c_d=2\ell_d-d\). An optimal deck spends exactly \(s\) on the sum of the \(\ell_d\), since otherwise it could add a singleton. Its length is \(2s-\sum c_d\). Filling with blocks of length \(2h\) and then fewer than \(h\) singletons gives total cost at most \(h-1\). Thus only letters with \(c_d\le h-1\) can be necessary. They satisfy \(d\le2k+h-1\) and \(\ell_d\le k+h-1\), by \(r=k\) for \(d>k\).

On the residues modulo \(h\), give every directed step \(u\to u+\ell_d\bmod h\) the cost \(c_d\) for these finitely many \(d\). Let \(C_j\) be the minimum cost from zero to \(j\). This gives a lower bound on the total cost of every optimal deck with \(s\equiv j\bmod h\). Nonnegative costs allow a minimizing path with at most \(h-1\) steps, by deleting cycles. Its total \(\ell\)-length is at most \((h-1)(k+h-1)\). For every \(s\) at least that large it can be completed to exactly \(s\) in the same residue by adding blocks of length \(2h\), each of zero cost. The exact largest size is therefore \(2s-C_{s\bmod h}\) for every \(s\ge(h-1)(k+h-1)\).

Archer and Bourne give the square enumeration for a single arbitrary pattern and explicitly pose the higher-power and finite-chain direction. Archer and Geary previously treated higher powers for particular patterns of length three. The matrix above covers any finite list of classical forbidden patterns at fixed powers in this starting class. Searches for this general finite-chain formula found the special cases cited above. A companion proof covers all fixed bounds on the longest decreasing subsequence and gives an effective construction for those larger classes as well. [Bounded-height enumeration](bounded-height.md) · [Archer and Geary](https://doi.org/10.1016/j.disc.2024.114040) · [Archer and Bourne](https://doi.org/10.46298/dmtcs.17199)
