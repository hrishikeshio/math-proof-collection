# Every limiting derangement proportion is attainable

Hrishikesh Huilgolkar · Local proof · 3 December 2026

Take a family of seating orders closed under removing people and renumbering those who remain. At each length, choose an allowed order uniformly. What fraction of the time does everyone move away from their original seat? **Every real number from zero through one can be the limiting probability.** The construction can use the same exponential growth rate for every chosen probability.

This answers the attainable-values question immediately following Question 4.3 in Vincent Vatter's November 2026 paper. The construction does not classify convergence for all individual permutation classes. The paper credits Wenlin Zhang and Haobo Ma with producing the fractions \(k/(k+1)\). The rational case admits a much smaller separate construction. Priority for the general theorem has not been independently established. [Vatter, §4 and updates](https://dmtcs.episciences.org/en/articles/17543/download) · [Elementary rational construction](rational-limits.md) · [Polynomial-growth classes](polynomial-classes.md)

## A fixed class for the long part of an order

A *direct sum* \(\alpha\oplus\beta\) puts \(\alpha\) first and below \(\beta\) in value. A *skew sum* \(\alpha\ominus\beta\) puts \(\alpha\) first and above \(\beta\). Each permutation decomposes uniquely into a direct sum of sum-indecomposable permutations, by cutting at all initial segments whose values form an initial segment. The corresponding fact for skew sums uses final segments of the values.

Let \(T\) consist of all direct sums of indecomposable permutations of size at most 12, including the empty sum. It is closed under deletion: a subpattern of a component splits into components no larger than the original one. Write \(B(z)\) for the polynomial counting the nonempty allowed components by length and \(t_n=|T_n|\). Then
\[
 \sum_{n\ge0}t_n z^n=\frac{1}{1-B(z)},\qquad t_n\sim c\lambda^n,\quad c>0.
\]
Indeed \(R=1/\lambda\) is the unique positive root of \(B(R)=1\). It is simple, and no other zero of \(1-B(z)\) lies on its circle, by equality in the triangle inequality and the positive coefficient at degree one. Partial fractions give the estimate. Every order on 12 starting with 12 is indecomposable, and \(11!>4^{12}\), hence \(\lambda>4\). Every position in \(T\) moves by at most \(D=11\), giving at most \(23^n\) possibilities and \(\lambda\le23\).

For \(0\le a\le D\), almost every large member of \(T\) has some position \(i\) with displacement \(\pi(i)-i=a\). Indeed the decreasing component of length \(a+1\) has this displacement at its first position, including the one-point component for \(a=0\). Removing that component from the alphabet changes the denominator to \(1-B(z)+z^{a+1}\), whose positive dominant radius is strictly larger than \(R\). Thus the proportion avoiding this component tends to zero exponentially. Displacements of absolute size greater than \(D\) are impossible.

## A continuously variable supply of short initial parts

We need an antichain of permutations with at least \(J=23\) choices at each sufficiently large size, all with no decreasing subsequence of length three. Here *antichain* means that no one member can be obtained by deleting entries from another. Use the split-end path construction of Albert, Brignall and Vatter, with variable numbers of leaves at the two ends. [Original construction, §2](https://arxiv.org/abs/1212.3346)

For even \(m=2k\ge4\), standardize the word \(4,1,6,3,\ldots,2k+2,2k-1\). For odd \(m=2k+1\), append \(2k+1\) to this same word before standardization. Join positions by an edge when the pair is inverted. With \(H_i=2i+2,\ L_i=2i-1\), the only inversions join \(H_i\) to \(L_i\) and to \(L_{i+1}\) when present. This is a path. Replace its two endpoint entries by increasing runs of lengths \(s,t\ge2\), where \(s\le t\) and \(s+t=2J+2\). Replacing an endpoint duplicates its leaf in the inversion graph. There are \(J\) possible unordered pairs \(\{s,t\}\) at each size \(n=m+2J\).

The resulting trees have two vertices of degree at least three, at distance \(m-3\) from one another. Pattern containment induces an embedding as an induced subgraph. To realize one of these trees inside another, both branching vertices and the entire path between them must survive. Thus \(m\) agrees; the equal total sizes then force equality of the permutations for containment, and different unordered leaf counts give different trees. These permutations form the required antichain \(U\). Triangle-free inversion graphs exclude decreasing triples.

Let \(A^0\) consist of all proper patterns of members of \(U\), and set \(N=4+2J\). It contains no element of \(U\). For each \(n\ge N\), independently choose any \(d_n\in\{0,1,\ldots,J\}\) of the \(J\) members at that length and add them to \(A^0\). Call the resulting class \(A\), with counts \(a_n\). It is closed under deletion. Every member is a union of two increasing subsequences, obtained by coloring each entry by the longest decreasing length ending there. The positions and values assigned to the first color determine both increasing subsequences, so \(a_n\le4^n\). Its generating series evaluated at \(R<1/4\) is finite:
\[
        A(R)=A^0(R)+\sum_{n\ge N}d_nR^n.
\]
The last sum ranges over the whole interval \([0,JR^N/(1-R)]\). To see this, write \(M=J/(1-R)\). The intervals \(j+[0,RM]\), \(j=0,\ldots,J\), cover \([0,M]\), since \(RM=J/(\lambda-1)\ge1\). Choose a digit, rescale the remaining target by \(R^{-1}\), and repeat. The residual after \(h\) digits is at most \(R^h M\).

## An interval of limiting probabilities at one growth rate

Let \(C=A\ominus T\) be all such skew sums with either side allowed to be empty. A member of \(T\) of length \(t>2D\) is skew-indecomposable. In a skew split after \(i\) positions, the first part has average displacement \(t-i\) and the second part has average displacement \(-i\), both of which would have to be at most \(D\) in magnitude. Thus whenever the last \(T\)-part has length greater than \(2D\), it is the unique final skew component and uniquely determines the decomposition. Representations with a last part of length at most \(2D\) have total count \(O(4^n)\). Therefore
\[
       |C_n|\sim c\lambda^n A(R).
\]
For the asymptotic one may divide the convolution by \(\lambda^n\) and use the summable bound \(\mathrm{const}\cdot4^a R^a\) on the term with initial length \(a\). In particular the initial length is tight. Its limiting probability of equaling \(j\) is \(a_jR^j/A(R)\), where \(a_j=|A_j|\).

For fixed initial length \(a\), all cards in the initial part move once the tail length exceeds \(a\). A tail card stays fixed precisely when its displacement inside the \(T\)-permutation is \(a\). The displacement result above gives
\[
    L(C)=\lim_{n\to\infty}\frac{|C_n^\circ|}{|C_n|}
       = 1-\frac{\sum_{j=0}^{D}a_j R^j}{A(R)}.
\]
The numerator in the fraction is fixed as the digits vary, because \(D<N\). It is positive and strictly smaller than \(A^0(R)\), since \(A^0\) contains arbitrarily long patterns. The attainable \(L(C)\) thus fill a nondegenerate interval \([u,v]\) strictly inside \((0,1)\). All the classes \(C\) have the same exponential growth rate \(\lambda\).

## Combining families with equal asymptotic weights

An inflation of a permutation \(\tau\) replaces each of its entries by a consecutive block of positions carrying a consecutive interval of values in the order prescribed by \(\tau\). A permutation is *simple* if it has no proper interval of two or more consecutive positions with consecutive values. For a simple \(\tau\) of length at least four, an inflation with all slots nonempty determines \(\tau\) and all its slots uniquely and is sum-indecomposable. The number of simple permutations at length \(k\) is asymptotic to \(k!/e^2\), so there are arbitrarily many to choose from at both \(k\) and \(k-1\) for sufficiently large \(k\). [Albert, Atkinson and Klazar, decomposition and enumeration](https://arxiv.org/abs/math/0304213)

For integers \(p,s,q\) with \(p,s\ge0,\ p+s\le q,\ q\ge1\), choose \(K\ge5\) large enough for the following families. In each family there are in total \(K\) slots, one from \(C\) and the rest from \(T\). Every slot can be empty so that each family is closed under deletion.

* For \(p\) families, inflate distinct simple permutations of length \(K\).
* For \(s\) families, take the direct sum of a \(C\)-slot and an inflation of a simple permutation of length \(K-1\) by \(T\)-slots.
* For \(q-p-s\) families, take the direct sum of a \(T\)-slot and an inflation of a simple permutation of length \(K-1\), with one \(C\)-slot inside the inflation. Use different length-\((K-1)\) simple permutations across all families in the last two groups.

The union is a permutation class. Objects coming from all-nonempty slots within these families are distinct across the families. In the first group the simple quotient identifies the family and its slots. In the other groups the last sum component identifies the entire simple inflation, whose quotient identifies the family, and all earlier entries make up the leading slot. These latter permutations are sum-decomposable.

In each family the number of representations at size \(n\) is asymptotic to the same positive constant times \(n^{K-1}\lambda^n\), by convolution of the \(K\) counts. Explicitly the constant is \(c^K A(R)/(K-1)!\). Empty slots contribute only \(O(n^{K-2}\lambda^n)\), so they do not affect proportions even if they duplicate objects. The \(K\) block lengths divided by \(n\) converge jointly to uniform volume on the unit simplex. Indeed, for each vector of lengths summing to \(n\) with minimum tending to infinity, its multiplicity divided by \(\lambda^n\) tends uniformly to \(c^K A(R)\). Bounded coordinates have vanishing relative weight; Riemann sums on the simplex give the assertion.

Almost surely in the limit, no slot in a simple inflation contributes a fixed card. To prove this, for slot \(i\) let \(P_i\) be the sum of lengths before it in position order, \(Q_i\) the sum before it in value order, and \(\ell_i\) its length. The linear form \(Q_i-P_i\) is nonzero as a form on the vector of lengths. Equality of its two index sets would force \(\tau(i)=i\) and an interval formed by the entries before or after \(i\), contradicting simplicity for length at least four. The form \(Q_i+\ell_i-P_i\) is also nonzero since the coefficient of \(\ell_i\) is one. The simplex limit implies that the probability of either unscaled form lying in any fixed bounded interval tends to zero. This remains true in the direct-sum families by applying the forms within the simple body; the common prefix adds the same offset to positions and values.

Inside a \(T\)-slot every displacement is bounded by \(D\). Inside a \(C\)-slot a prefix of tight length \(a\) occupies its top-left corner; each such displacement differs from \(\ell_i\) by at most \(2a\). All remaining displacements are bounded by \(D+a\) in magnitude. These assertions hold with probability tending to one after an arbitrarily large fixed bound on \(a\), since the slot length tends to infinity and the uniform law within each slot is unchanged on conditioning on the length vector. Applying the two preceding linear-form bounds rules out a fixed point throughout each simple body with probability tending to one.

It follows that the first group's derangement proportion tends to one. The second group's limit is \(L(C)\), the limit for its leading slot. The third group's limit is zero, since a long leading \(T\)-slot contains a fixed card with probability tending to one. Combining the equal weights gives
\[
                             \frac{p+sL(C)}{q}.
\]
Choose \(s\) with \(s(v-u)\ge1\). For fixed \(q\ge s\), let \(p\) range from 0 to \(q-s\). The closed intervals \([(p+su)/q,(p+sv)/q]\) overlap and cover \([su/q,1-s(1-v)/q]\). Taking \(q\) sufficiently large includes any prescribed point of \((0,1)\). The class \(T\) itself realizes zero at the same growth rate. An all-simple inflation from the first group realizes one at that rate. This proves the theorem.

Only countably many permutation classes have a finite list of forbidden patterns. The proof allows an infinite list, as does Vatter's question. Determining the full set of limits under a finite-list requirement is a separate problem.

Every probability can occur even if no three people may appear in reverse order. In that construction all families have growth rate \((3+\sqrt5)/2\). A different construction writes every seating order as a skew sum of two pieces avoiding decreasing triples. With a finite forbidden list, every real algebraic probability is attainable. [No reversed triple](width-two-limits.md) · [Two restricted pieces](single-skew-limits.md) · [Finite rules](all-algebraic-finite-basis.md) · [Even and odd limits in bounded classes](bounded-parity-pairs.md)
