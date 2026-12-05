# Rotation of the classical cyclic descent sets of a conjugacy class

**Hrishikesh Huilgolkar** · Local mathematical manuscript · 5 December 2026

Let \(C\) be a conjugacy class in \(S_n\), \(n>1\). For \(\pi\in C\), Cellini's map assigns the set
\[
  \operatorname{CDes}(\pi)=\{i\in[n]:\pi(i)>\pi(i+1)\},\qquad
  \pi(n+1)=\pi(1).
\]
The family \(\{\operatorname{CDes}(\pi):\pi\in C\}\) is closed under cyclic rotation of its subsets **if and only if \(C\) is the transposition class in \(S_3\) or the three-cycle class in \(S_4\)**.

This proves Conjecture 7.12 of Adin, Hegedüs and Roichman. They established failure of rotation invariance for rectangular cycle types and for permutations having a single nontrivial cycle outside the two exceptional classes. Their separate existence theorem concerns the choice of a cyclic descent extension. Here the map is prescribed, and the assertion concerns its set of values, without multiplicities. [Conjecture 7.12 and Propositions 7.10–7.11](https://www.numdam.org/item/10.5802/alco.323.pdf#page=31) · [Published article](https://doi.org/10.5802/alco.323)

**Literature check, 5 December 2026.** The authors' published 2023 article states the complete classification as a conjecture. Searches by the conjecture number, author names and the classical cyclic descent condition located the published partial results above. We did not locate an earlier proof of the full support classification in the sources searched. [Authors' preprint and journal reference](https://arxiv.org/abs/1909.04460)

## An increasing prefix with prescribed cycles

Suppose the type has \(f\) fixed points and \(q\ge1\) moving cycles, of lengths \(d_1,\ldots,d_q\ge2\). Set \(L=n-q\). Every ordinary increasing subsequence has at most \(L\) entries. Indeed, if all positions of a moving cycle belonged to that subsequence, its restriction to their ordered set would be an increasing bijection of that set to itself, hence the identity. At least one position from each moving cycle must therefore be omitted.

The upper bound is attained by a prefix for any chosen order of the cycles. Mark one vertex of each moving cycle. Its other vertices have distances \(d_i-1,d_i-2,\ldots,1\) to their mark in the direction of the permutation. Label all \(n\) vertices successively as follows.

1. Place the \(f\) fixed vertices first.
2. Place the unmarked moving vertices in decreasing order of their distance, resolving equal distances by the chosen order of the cycles.
3. Place the \(q\) marks last in that same cycle order.

The images of the first \(L\) labels are strictly increasing. On the moving part the map reduces the distance by one, preserves the order of cycles at equal distance and sends the distance-one vertices to the ordered marks. Every fixed label precedes every moving label. Each mark, in turn, maps to the distance-\((d_i-1)\) vertex of its own cycle.

## No fixed points

Suppose \(f=0\). Choose the order so that the last mark, at position \(n\), belongs to a cycle of maximum length \(d\). Its image has distance \(d-1\). Position \(1\) also has distance \(d-1\), so its image has distance \(d-2\), with distance zero denoting a mark. Consequently \(\pi(n)<\pi(1)\), and the cyclically consecutive positions
\[
                           n,1,2,\ldots,L
\]
have strictly increasing values. Rotate the cyclic descent set so that these \(L\) comparisons begin at position \(1\). A representative of the rotated set would have an ordinary increasing subsequence of length \(L+1\), contrary to the upper bound. This works also for \(q=1\) and attains the general obstruction without any restriction on the cycle lengths. A refinement gives the exact maximum cyclic rise when lengths repeat. [Longest cyclic rise by cycle type](cellini-longest-cyclic-rise.md)

## At least one fixed point and at least two moving cycles

Now suppose \(f\ge1\) and \(q\ge2\). Choose the order of the marked cycles by weakly decreasing length. In addition to the increasing prefix of length \(L\), the marked suffix of length \(q\) now has strictly increasing images: the image distances \(d_i-1\) decrease, with the same order used for ties.

Choose an edge strictly inside this suffix, including its unique internal edge if \(q=2\). Rotate the position circle so that this edge becomes \(n\to1\). In the rotated set this edge is an ascent, while the old prefix becomes an ordinary increasing run of \(L\) positions **strictly between \(1\) and \(n\)**. We show why these two properties are incompatible with this cycle type.

Suppose a representative exists and denote its increasing run by \(R\). It omits exactly \(q\) positions. Since it must omit at least one position per moving cycle, it omits exactly one from each and contains every fixed point. Pick one such fixed point \(j\); then \(1<j<n\). On \(R\), any \(i<j\) has \(\pi(i)<j\) and any \(i>j\) has \(\pi(i)>j\). A cycle that visits both sides of \(j\) must cross in both directions, and each crossing must start outside \(R\). This would require two distinct omitted positions from that cycle. It follows that every cycle stays on one side of \(j\), apart from the fixed point \(j\) itself. In particular
\[
                            \pi(1)<j<\pi(n).
\]
The edge \(n\to1\) is a descent, contradicting the specified ascent. The same argument works with each of the \(q-1\) internal edges of the marked suffix. These yield \(q-1\) distinct missing rotations: the witness has descent set precisely \(\{L,n\}\) (its prefix ends with the largest mark and \(\pi(1)=1\)), and \(L\ge q+1\) makes its two cyclic spacings unequal.

For example, take type \((3,2,1)\) in \(S_6\). The word \(135624\) fixes \(1\) and has moving cycles \((2\,3\,5)\) and \((4\,6)\). Its cyclic descents are \(\{4,6\}\). A permutation with the rotated set \(\{1,5\}\) would increase at positions \(2,3,4,5\) and have \(\pi(6)<\pi(1)\). Its fixed point would lie in that four-position run, and the two moving cycles would each omit just one position. Neither could cross the fixed point, forcing the opposite inequality \(\pi(1)<\pi(6)\).

## The remaining classes

The identity has cyclic descent set \(\{n\}\), whose rotations cannot all occur in its singleton class. For \(q=1\) and \(f\ge1\), the needed exclusions are those of AHR Proposition 7.11. We include their short arguments to complete the proof. [Proof of Proposition 7.11](https://www.numdam.org/item/10.5802/alco.323.pdf#page=31)

If \(f\ge2\), the increasing-prefix construction gives \(\{n-1,n\}\). Its rotation \(\{1,2\}\) would force \(\pi(1)=n\), and positions \(3,\ldots,n\) would increase with final value at most \(n-1\). Thus \(\pi(i)<i\) throughout that suffix; only position 2 could be fixed.

It remains to take one fixed point and one \((n-1)\)-cycle with \(n\ge5\). On the first \(n-1\) positions use the cycle \((1,\ n-1,\ n-2,\ldots,4,\ 2,\ 3)\), and fix \(n\). The one-line word begins \(n-1,3,1,2\), and its remaining entries increase. Its cyclic descents are \(\{n,1,2\}\). In the rotation \(\{n-1,n,1\}\), the increasing segment in positions \(2,\ldots,n-1\) must start at 1 and end at \(n\). If \(\pi(1)=k\) and \(\pi(n)=l\), the three descending edges through the seam give \(1<k<l<n\). The increasing segment therefore starts \(1,2,\ldots,k-1\). It follows that \(1,k,k-1,\ldots,2\) form a cycle of length \(k\), where \(2\le k\le n-2\), impossible in the specified class.

For completeness the exceptions give invariant supports. In \(S_3\) all three transpositions are reflections of the circular order with all but one edge descending, and their ascent positions are distinct. In \(S_4\) a circular word with exactly one ascent or one descent is a rotation of the decreasing or increasing list, respectively. Such a permutation is a dihedral reflection or a cyclic shift and cannot have order three. Thus a three-cycle has exactly two cyclic descents. Every pair occurs; in one-line notation witnesses for the cyclically adjacent pairs \(\{1,2\},\{2,3\},\{3,4\},\{4,1\}\) are \(4213,2431,1342,3124\), and witnesses for the two opposite pairs \(\{1,3\},\{2,4\}\) are \(4132,2314\). This exhausts the possible subsets and proves the classification.
