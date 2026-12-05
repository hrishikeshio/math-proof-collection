# Ending with a singleton block in a cyclic reverse-layered permutation

**Hrishikesh Huilgolkar** · Local research note, 2 December 2026

Robert P. Laudone asks whether requiring the final increasing block to have length one preserves the exponential growth rate among cyclic permutations avoiding 132 and 213. He also asks whether the restricted permutations form a proportion bounded away from zero. **Both answers are yes**, as a consequence of the [local growth proof](balanced.md). In fact the proportion has a limit strictly between zero and one half on each residue class modulo four.

For a composition $(a_1,\ldots,a_k)$ of $n$, form an increasing block of $a_i$ consecutive entries for each part, with all entries of each block larger than those of later blocks. Such permutations are exactly the permutations avoiding 132 and 213. Let $C_n$ count those having one cycle as permutations of $[n]$. Let $A_n$ count the same objects with $a_k=1$. Laudone's $\mathcal A_n$ is exactly the final-part-one family, and his Question 4.13 asks about its growth and the lower limit of $A_n/C_n$. His paper establishes a lower bound for total growth and gives exact reduction and extension moves. [Laudone, §§3–4, Question 4.13](https://arxiv.org/html/2607.21466v1#S4.SS1) · [Huang's earlier question about growth and midpoint balance](https://doi.org/10.1016/j.disc.2019.02.011)

## Positive lower proportion and equal growth

Use the parameter $R<1/3$ of the local proof. Its upper bound on all cyclic compositions is $C_n=O(R^{-n/4})$. Its lower-bound construction starts with a fixed cyclic composition with initial part one. Each insertion of size $4k$ takes $(1,T)$ to $(1,P,T,\operatorname{rev}(Q))$, where $P$ and $Q$ are nonempty lists of even parts of total size $2k$ each. The number of such insertions is $h_k$. Distinct words of insertions applied to a given seed give distinct cyclic compositions, and the initial part stays one. The generating series in the number of added units of four is $1/(1-\sum_{k\ge1}h_kw^k)$; its coefficient of $w^j$ is asymptotic to a positive constant times $R^{-j}$. The four cyclic seeds $(1),(1,1),(1,2),(1,1,2)$ cover every residue class. Thus for all sufficiently large $n$ the number of initial-part-one objects is at least $cR^{-n/4}$ for a fixed $c>0$. [Growth proof, §§1 and 3–4](balanced.md)

Reversing the **order of the parts** interchanges the two ends and preserves cyclicity. Indeed, if $J$ reverses $[n]$ and $K$ reverses each block separately, the permutation is $JK$ and the reversed composition has block involution $JKJ$. Its permutation is $KJ=(JK)^{-1}$. Hence $A_n$ is exactly the initial-part-one count. We obtain

$$A_n=\Theta(R^{-n/4}),\qquad \lim_{n\to\infty}A_n^{1/n}
=\lim_{n\to\infty}C_n^{1/n}=R^{-1/4},\qquad
\liminf_{n\to\infty}\frac{A_n}{C_n}>0.$$

This proves both clauses of Question 4.13 using only the growth estimates; no assertion about exact residue limits is required for these conclusions.

## The four limiting proportions

The stronger [residue-limit proof](residue-limits.md) gives an exact decomposition by removable pairs of block lists between successive double cells of the folded diagram. Each insertion acts *after* a positive cut on both rows when read inward from the two outer ends. Each outermost block therefore retains its original length. The inverse deletion has the same property. This applies if the first eligible cut is as close as possible to the boundary.

For $s\in\{0,1,2,3\}$ let $D_{1,s}$ count the cyclic bases with exactly one double cell by $w^j$ at size $4j+s$, and $D^A_{1,s}$ those bases with final part one. Define the corresponding zero-double-cell series $D^A_{0,s}$. Since the splice preserves the final part and every resulting composition has a unique base and ordered insertion list, its restriction is exact:

$$\sum_{j\ge0}A_{4j+s}w^j=D^A_{0,s}(w)+\frac{D^A_{1,s}(w)}{1-H(w)},\qquad H(w)=\sum_{k\ge1}h_kw^k.$$

The size-zero count is taken to be zero. The base series are analytic for $|w|<1/3$. The denominator has a simple zero at $R$ and no other zero on $|w|=R$. Comparing the corresponding coefficient asymptotics for $A_n$ and $C_n$ gives

$$\lim_{j\to\infty}\frac{A_{4j+s}}{C_{4j+s}}=a_s=\frac{D^A_{1,s}(R)}{D_{1,s}(R)}>0.$$

Convergence on each residue class is exponential. Positivity was already proved above.

For a strict upper bound, at $n>2$ a cyclic composition cannot have both ends equal to one. Indeed the permutation would send $1$ to $n$ and $n$ to $1$, forming a separate two-cycle. Thus the first-one and last-one counts sum to $2A_n$. We show that a positive proportion of objects has **neither** end equal to one. Start with any member $(1,T)$ of the first-one family at size $n-6$. Apply the size-four insertion $P=Q=(2)$ to get $(1,2,T,2)$. Reversing gives $(2,\operatorname{rev}(T),2,1)$. Laudone's injective move $\Phi_A$ replaces outer parts $p>q$ by $2p-q,p$ and preserves cyclicity; here it changes the ends $2,1$ into $3,2$ and adds two to the size. All steps are injective. Consequently $C_n-2A_n\ge A_{n-6}$ for all sufficiently large $n$. The first part of the proof bounds $A_{n-6}/C_n$ away from zero, giving $a_s<1/2$ in all four classes. [Laudone, Lemma 3.8](https://arxiv.org/html/2607.21466v1#S3)

## Status and scope

The first result depends on the combinatorial construction and finite coefficient certificate in the local growth proof. The residue-limit refinement additionally uses the reversible-splice argument. A search using the question number, its wording, and both authors' names located Laudone's published question and Huang's original work; it did not locate an earlier affirmative answer. These local notes await external mathematical review. This proof leaves Laudone's separate coefficientwise Conjecture 4.12 and equality between the four residue limits open.
