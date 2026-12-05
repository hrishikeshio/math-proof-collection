# Counting all 312-avoiding shuffles whose square avoids 132

**Hrishikesh Huilgolkar** · Local proof manuscript · 5 December 2026

Number the cards in a deck from smallest to largest and apply the same shuffle twice. After the first shuffle, no three selected cards may read largest, smallest, middle. After the second, no three selected cards may read smallest, largest, middle. The cards picked on either occasion need not be adjacent. **This manuscript gives the exact number for every deck size.** There is no restriction on how many cards can appear in decreasing order.

Archer and Geary gave a decomposition, lower bounds and values through twelve cards. Archer and Bourne later described removing the initial decreasing-pattern bound as a further direction. Their separate numerical prediction for a bounded case was resolved previously by the trureturing project. [Archer and Geary, Table 2, Lemma 4.1 and Remark 4.1](https://arxiv.org/html/2312.14351v1#S4) · [Archer and Bourne, §5](https://arxiv.org/html/2505.05218v3#S5) · [Prior height-four result and its scope](https://github.com/the-omega-institute/trureturing/blob/0324b396bbde1101413cb3438d79e174e69e6a47/docs/develop/theory/ARCHER_BOURNE_SQUARE_PERMUTATION_CLASSIFICATION.md#8-boundaries-and-open-questions)

| Deck size | 10 | 11 | 12 | 13 | 14 | 20 | 52 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Exact count | 849 | 1,704 | 3,420 | 6,863 | 13,742 | 881,825 | 3,788,226,579,895,886 |

## The counting formula

Let \(d_n\) count the admissible permutations that end in \(1\), equivalently those that are indecomposable under direct sum. Let \(C(x),D(x)\) be the ordinary generating functions of all nonempty admissible words and of the indecomposable ones. Define \(A_j=x^j/(1-x^j)\) and \(L=\sum_{j\ge1}A_j\).

One term \(S\) counts the short middle words in the classification. For \(b\ge1,\ 0\le e,r<b\), let \(s(b,e,r)\) count \(312\)-avoiding permutations \(\theta\) of \([b]\) with all of these properties:

* the first \(b-e\) entries avoid \(231\);
* the last \(e\) entries avoid \(231\);
* the first \(r\) entries avoid \(231\) and do not contain \(1\).

Let \(S(x)=\sum_{b,e,r}s(b,e,r)x^{3b+e+r}\). The next section gives an explicit arithmetic recurrence for \(s\). For each size it has polynomially many states. The full answer is
\[
\begin{aligned}
 D(x)={}&\frac{x(1-x^3)}{(1-x)(1-2x^3)}+S(x)\\
 &+\frac{x^4}{(1-x)(1-2x^4)(1-x^5)}
   +\frac{x^5}{(1-x)^2(1-2x^4)}\\
 &+\frac{A_1+A_2-L}{1-x}
   +\frac{A_3+A_4}{(1-x)(1-x^2)},\\
 C(x)={}&\frac{1-x}{1-2x}D(x).
\end{aligned}
\]

**Proof.** Each indecomposable word has a first card \(a\). When \(n\le3a/2\) the middle of length \(n-a\) is layered, meaning a direct sum of decreasing blocks. The count is one at \(n=a\) and \(2^{n-a-1}\) otherwise. All odd \(a\) fall in this range. Summing gives \(2^{\lfloor n/3\rfloor}\) across all such \(a\). Remove the boundary \(a=2b,n=3b\), which contributes \(2^{b-1}\) and will be counted in \(S\). This gives the first term. [Odd and high first values](square-first-entry.md)

The remaining first values are \(2b\) with \(n\ge3b\). Every word reduces uniquely to a shorter word with final cards \(b,\ldots,1\), plus a specified number \(r<b\) of inserted maxima. Its middle has a final direct summand \(\theta\) of length \(b\). The insertion exists exactly when the first \(r\) entries of \(\theta\) avoid \(231\) and omit \(1\). [Reversible ending rule](square-even-endings.md)

The complete classification of these shorter words has four cases. [All even first values, including the proof of exhaustiveness](square-fixed-even-first.md)

1. If the middle has length \(b+e<2b\), the order \(\theta\) uniquely determines it. Its first \(b-e\) and last \(e\) entries must both be layered in relative order, which for a \(312\)-avoider is precisely the additional \(231\) restriction. The resulting length is \(3b+e+r\), giving \(S\).
2. If the middle has length at least \(2b\) and its first indecomposable component has length at most \(b\), the middle is layered with a repeating list of \(b\) descent indicators. At each core length there is one choice per layered \(\theta\). For an extension of size \(r\), its first decreasing block must have length greater than \(r\), giving \(2^{b-r-1}\) choices. These exist for every final length \(n\ge4b+r\). Summing first over \(b=r+1+j\) gives the term with numerator \(x^4\).
3. One type of longer head has an arbitrary layered order of size \(b\) and a tail of \(s\ge1\) decreasing entries. For each such head there is one completion at every \(n\ge4b+s\). The \(2^{b-1}\) orders give the term with numerator \(x^5\).
4. The other longer heads use \(h\ge2\) successive decreasing blocks of equal length \(B>b\), followed by \(B-b\) decreasing small entries. Each head contributes once at every \(n\ge(h+1)B+2b\). Their series is
\[
   \frac1{1-x}\sum_{B\ge2}\frac{x^{3B}}{1-x^B}
                          \sum_{b=1}^{B-1}x^{2b}.
\]
Summing the finite geometric progression and using \(\sum_{B\ge1}x^{qB}/(1-x^B)=L-\sum_{i=1}^{q-1} A_i\) gives the last two terms of \(D\).

To pass from \(D\) to \(C\), append any sequence of decreasing blocks. An inversion in the square of a later block would complete \(132\) with any earlier card. Thus every later component squares to the identity, and a \(312\)-avoiding involution is layered. Conversely any such tail works. Its generating function is \((1-x)/(1-2x)\). This is the decomposition of Archer and Geary.

## Evaluating the generating function

The short-middle sum is itself a rational function. Put \(P=x^3/(1-x^3)\), \(Q=x^4/(1-x^4)\), \(Y=x^4\), and
\[
 U=(1-P-Y)^{-1},\quad V=(1-Q-Y)^{-1},\quad
 U_0=(1-P)^{-1},\quad Y_0=(1-Y)^{-1},\quad T=(1-Q)^{-1}.
\]
Then
\[
\begin{aligned}
 S={}&\frac{(P-Q)U_0+(P-Q)(U-U_0)T}{1-x}
 +\frac{YT}{1-x}\big[(U-Y_0)-x(V-Y_0)\big]\\
 &+YT\,\frac{xY}{1-xY}\big[V(1+Q)-Y_0\big].
\end{aligned}
\]
Reading the terminal card values in increasing order records each decreasing block of the first portion as one symbol. No value from the second portion can lie between the ends of that block. The insertions are then counted according to which block contains the smallest card. The four terms above correspond to the four possibilities in the companion proof. Consequently \(C\) is an explicit rational function minus \(L/(1-2x)\). [Short-middle bijection and evaluation](square-short-middles.md)

## An independent calculation without listing permutations

To evaluate \(s(b,e,r)\), keep the three marked intervals from its definition fixed in the positions \(1,\ldots,b\). In a subinterval of positions \([i,j]\), each marked interval has one of two modes on its intersection: avoid \(231\), or decrease strictly. Start with all three in avoidance mode. Let an empty subinterval contribute one.

Choose the position \(k\in[i,j]\) of the minimum. In a \(312\)-avoider all values before it are smaller than all values after it. Thus the left and right subwords can be chosen independently in relative order. At the top level omit \(k\le r\). For each marked interval containing \(k\):

* If it is in decreasing mode and contains a position to the right of \(k\) in the current subinterval, discard this choice of \(k\).
* Otherwise put the interval into decreasing mode in the left subproblem. Preserve its current mode in the right subproblem.

Preserve every other mode. Multiply the left and right counts and sum over the allowed \(k\). Indeed \(231\) cannot cross a direct-sum boundary. An occurrence involving the minimum must use it last, in which case its two earlier entries form an increasing pair. This proves the recurrence, with at most eight modes for each pair of endpoints. The accompanying program uses these integer counts and the structural families. It can also impose a maximum decreasing-subsequence length. [Counting program](count-square-shuffles.py)

For an optional height bound \(H\), an initial card \(a\) requires \(a\le H\); the short and periodic families have height \(a\). In case 3 retain \(b+s+\operatorname{height}(\rho)\le H\) for the layered order \(\rho\); in case 4 require \(2B\le H\). Tail blocks have length at most \(H\), giving a factor \(1/(1-x-\cdots-x^H)\). This enumerates the single-square-pattern \(132\) case at every height and includes the previously published cases. [Bounded examples at heights five](six-decreasing-cards.md) [and six](seven-decreasing-cards.md)

## Large decks

The count has the form \(c_n\sim K2^n\), with \(K=D(1/2)/2\). In particular the ratio of two successive counts tends to \(2\). The unrestricted first components contribute only exponentially smaller growth: in case 1, the \(312\)-avoiding \(\theta\) gives at most \(4^b\) possibilities per \(b,e,r\), and \(3b\le n\). The periodic and long cases give at most a polynomial factor times \(2^{n/4}\); the short high-first case contributes \(2^{\lfloor n/3\rfloor}\). Thus \(d_n=O(n^3 4^{n/3})\). Substitution into the layered-tail series proves \(c_n=K2^n+O(n^3 4^{n/3})\). [Independent proof by traversing trees](unrestricted-square-growth.md)

Inserting \(x=1/2\) into the rational terms and using \(L(1/2)=\sum_{j\ge1}(2^j-1)^{-1}\) gives
\[
 K=\frac{889249057}{363277530}-\sum_{j\ge1}\frac1{2^j-1}
   =0.84115527477738376448\ldots .
\]
For example, the rational contributions to \(D(1/2)\), in order of the five cases above, are \(7/6,\ 2499757/11718630,\ 32/217,\ 1/7,\ 1016/315\). The remaining term is \(-2L(1/2)\). The sum subtracted in \(K\) is the classical irrational Erdős–Borwein constant, hence \(K\) is irrational. The dominant pole of \(S\) also gives an explicit second term. [Erdős, *On arithmetical properties of Lambert series*](https://users.renyi.hu/~p_erdos/1948-04.pdf#page=1) · [Second-term proof](square-short-middles.md#the-dominant-pole-and-the-unrestricted-secondary-term)

For a hand check beyond the original authors' table, the odd first values on thirteen cards give eleven indecomposables in total. Initial cards \(2,4,6,8,10,12\) contribute \(14,14,12,16,4,1\), giving \(d_{13}=72\). The decomposition now gives \(c_{13}=2c_{12}+d_{13}-d_{12}=2(3420)+72-49=6863\). On fourteen cards the corresponding contributions are five for all odd initial values and \(18,16,15,23,8,2,1\) for the even ones, giving \(d_{14}=88,\ c_{14}=13742\). The counts through twelve agree with the original authors’ table. As a separate arithmetic check, expanding the rational functions and the divisor sum gives the same coefficients as the interval recurrence at every size through 72. None of these computations enumerates permutations.
