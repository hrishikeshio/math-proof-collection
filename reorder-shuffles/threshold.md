# Can a list of random shuffles undo itself?

Hrishikesh Huilgolkar · Local research draft

Imagine drawing \(k\) shuffle instructions for a deck of \(n\) labeled cards. Each instruction is a uniformly random permutation, chosen independently, and must be used exactly once. Nate River asked for the probability \(p_{n,k}\) that some order of the instructions returns every card to its starting position. An example with three cards is to swap cards 1 and 2, then swap cards 2 and 3. Those two instructions cannot undo each other. With two identical swaps they do. [Original question](https://mathoverflow.net/q/396827)

Kasper Andersen gave the exact answer for \(k\le3\), several small examples, and conjectured \(p_{n,k}\sim(k-1)!/n!\) for fixed \(k\). Brendan McKay observed that the chance never exceeds \(1/2\) for \(n\ge2\), since half the samples have odd total permutation sign. [Andersen’s answer and discussion](https://mathoverflow.net/a/396880)

**Theorem.** As \(n\to\infty\), uniformly over \(2\le k\le n\),
\[
 p_{n,k}\sim\frac{(k-1)!}{n!}.
\]
Uniformly over \(k\ge n+2\), \(p_{n,k}=1/2-O(1/n)\). At the single intervening value,
\[
 \frac13\le\liminf_{n\to\infty}p_{n,n+1}
 \le\limsup_{n\to\infty}p_{n,n+1}\le\frac12.
\]
In particular, \(n\) instructions on \(n\) cards succeed with probability asymptotic to \(1/n\), while \(n+2\) instructions succeed with probability approaching one half. The limit at \(k=n+1\) remains undetermined. A second proof below gives an exact formula for all \(k\) on three cards. There is also an [exact finite-state recurrence for every \(n,k\), and the sharp exponential rate for fixed \(n\)](finite-groups.md).

## An elementary proof for a fixed number of instructions

Put \(m=k-1\), \(M=m!\), \(N=n!\), and let \(X_1,\ldots,X_m\) be the first instructions. A successful ordering may be rotated cyclically until the last instruction of the original list comes last. Its inverse \(Y\) is an independent uniform target. The question is whether \(Y\) equals one of the ordered products \(W_\sigma=X_{\sigma(1)}\cdots X_{\sigma(m)}\). Hence \(p_{n,k}\) is the expected number of distinct products divided by \(N\).

For two distinct orders choose indices \(i,j\) that occur in opposite relative orders. Write their products as \(A X_i B\) and \(C X_i D\), with \(X_j\) in \(B\) and absent from \(D\). Equality forces \(X_iBD^{-1}X_i^{-1}=A^{-1}C\). Conditional on all variables except \(X_i\), the number of admissible \(X_i\) is at most the size of the centralizer of \(BD^{-1}\). This element is uniform since \(X_j\) occurs exactly once in it. The expected centralizer size is the number of conjugacy classes, which in \(S_n\) is the integer-partition count \(b(n)\). Consequently the chance of a collision of two specified orders is at most \(b(n)/N\). Each pair collision reduces the count of distinct products by at most one in the pair-count bound. We obtain
\[
 0\le\frac{M}{N}-p_{n,k}\le \binom M2\frac{b(n)}{N^2}. \tag{1}
\]
This proves Andersen’s fixed-\(k\) prediction. It also proves the claimed asymptotic uniformly for \(m<n/2\). Indeed \(b(n)\le(n+1)^{2\lceil\sqrt n\rceil}=\exp(o(n))\): record the multiplicities of parts at most \(\sqrt n\) and a padded list of the at most \(\sqrt n\) larger parts.

## The second moment near the transition

Let \(Z=\#\{\sigma:W_\sigma=Y\}\), so \(\mathbb EZ=\mu=M/N\). We need the average collision probability for two orders. Pairwise permutation equalities and their dependence on cycles of a permutation are studied by Cherniavsky, Levit, Goldstein and Shwartz. The following contraction gives the normalization used here. [Hultman Numbers and Generalized Commuting Probability in Finite Groups](https://cs.uwaterloo.ca/journals/JIS/VOL20/Levit/levit4.html)

For a comparison of the natural order with \(\sigma\in S_m\), write \(Q=(0,1,\ldots,m)\), \(\rho=(0,\sigma(1),\ldots,\sigma(m))\), and let \(V\) be the number of cycles of \(\rho^{-1}Q\). If \(d_\lambda\) ranges over the dimensions of the complex irreducible representations of \(S_n\), one has
\[
 N\Pr(W_{\rm id}=W_\sigma)=\sum_{\lambda\vdash n}d_\lambda^{\,V-m+1}. \tag{2}
\]
Indeed the regular character gives \(N{\bf1}_{g=1}=\sum_\lambda d_\lambda\chi_\lambda(g)\). Evaluate it at \(g=W_{\rm id}W_\sigma^{-1}\), using unitary representations. Expand the character as the entrywise product sum of the matrix for \(W_{\rm id}\) with the complex conjugate matrix for \(W_\sigma\). Denote the intermediate path indices of the two matrices by \(i_0,\ldots,i_m\) and \(j_0,\ldots,j_m\), with common start and end indices. Schur orthogonality for the variable \(X_{\sigma(s)}\) equates \(i_{\sigma(s)-1}\) to \(j_{s-1}\) and \(i_{\sigma(s)}\) to \(j_s\), supplying a factor \(1/d_\lambda\). After eliminating the \(j\)'s the relations are \(i_{Q^{-1}(a)}=i_{\rho^{-1}(a)}\) for \(0\le a\le m\), where \(a=0\) comes from the common endpoint. Exactly \(V\) indices remain free, giving (2).

For \(\sigma={\rm id}\) the sum is \(N\). Otherwise the product of the two cycles is even and nonidentity, so \(V\le m-1\). The trivial and sign representations supply 2, while each of the other \(b(n)-2\) dimensions is at least 2. To bound the average excess, take \(\sigma\) uniform, making \(\rho\) a uniform full cycle. A uniform permutation \(U\) of \(m+1\) letters is a full cycle with probability \(1/(m+1)\), and \(U^{-1}Q\) is uniform. The cycle-count generating function gives \(\mathbb E2^{\#\mathrm{cycles}(U)}=m+2\), as also follows by inserting the largest letter successively. Markov’s inequality and conditioning give
\[
  \Pr(V>m/2)\le(m+1)(m+2)2^{-m/2}.
\]
For \(V\le m/2\), each nonlinear summand in (2) is at most \(2^{1-m/2}\) when \(m\ge2\). On the remaining event, after removing the diagonal, it is at most 1. Uniformly for \(m\ge n/2\), averaging gives
\[
 \mathbb E_\sigma\!\left[{\bf1}_{\sigma\ne{\rm id}}
      N\Pr(W_{\rm id}=W_\sigma\mid\sigma)\right]
   =2(1-1/M)+O(e^{-cn})
\]
for some absolute \(c>0\), by the subexponential partition bound. Equal products hit the independently uniform \(Y\) with probability \(1/N\). Relabeling the first order to the natural one in each comparison yields
\[
 \mathbb EZ^2=\mu+\mu^2\{2(1-1/M)+O(e^{-cn})\}. \tag{3}
\]
The first moment and parity give \(p_{n,k}\le\min(\mu,1/2)\). Cauchy–Schwarz gives \(p_{n,k}\ge\mu^2/\mathbb EZ^2\). For \(n/2\le m\le n-1\) one has \(\mu\le1/n\), so (3) gives \(p_{n,k}/\mu=1+O(1/n)\). At \(m=n\) one has \(\mu=1\). For \(m\ge n+1\) one has \(\mu\ge n+1\). These three substitutions establish the theorem.

## Three cards, any number of instructions

For \(m=k-1\ge1\), the exact answer is
\[
 \boxed{\displaystyle
 p_{3,k}=\frac12-\frac{1}{3\,2^m}
  -\frac{(m+1)(2^m-1)-m-\binom m2}{6^m}.}
\]
For instance \(p_{3,4}=77/216\), in agreement with Andersen’s direct count.

Identify the three card positions with \(\mathbb F_3\). Each shuffle has the form \(x\mapsto \epsilon x+a\), for an independent uniform sign \(\epsilon\in\{-1,1\}\) and uniform \(a\in\mathbb F_3\). Call a plus sign a rotation and a minus sign a reflection. Condition on the first \(m\) shuffles containing \(r\) reflections and \(q=m-r\) rotations. The sign of their product is fixed. Write \(D=3-\#\{\text{attainable translations}\}\). Then \(p_{3,k}=1/2-\mathbb ED/6\).

When \(r=0\) the rotations commute and \(D=2\). Otherwise the translations of successive reflections enter the product sum with alternating signs. The positive slots therefore form a subset of \(\lceil r/2\rceil\) reflections. Each rotation translation can independently receive either sign by putting its instruction before or just after the first reflection.

The reflections alone attain one translation if all their values agree, of probability \(a_r=3^{1-r}\). For \(r\ge3\) they attain exactly two when precisely one value differs from the other \(r-1\), of probability \(b_r=6r/3^r\). To see exhaustiveness for \(r\ge4\), in every remaining nonconstant list there are two disjoint pairs of unequal values. Indeed if the most common value occurs at least twice, match two of its occurrences with two occurrences of other values. The case where every value occurs at most once would force \(r\le3\). Place one member of each pair in a positive slot and its partner in a negative slot. Swapping within either pair changes the translation, and two two-element subsets of \(\mathbb F_3\) sum to the full field. For \(r=3\), all three distinct values give three results by choosing the negative slot. For \(r=2\) one has \(b_2=6/9\), and \(b_1=0\).

The \(q\) rotations have zero nonzero translations with probability \(3^{-q}\), and exactly one with probability \(2q\,3^{-q}\). Two nonzero rotations already give all three possible sums. Hence each \(r\ge1\) gives
\[
   \mathbb E[D\mid r]=3^{-q}\{2a_r+b_r+2q a_r\}.
\]
This is \(6(m+1)/3^m\) for \(r\ge3\) and \(6m/3^m\) for \(r=1,2\). Averaging over \(r\sim\operatorname{Bin}(m,1/2)\), including \(r=0\), gives the displayed formula.
