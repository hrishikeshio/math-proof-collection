# The longest cyclic rise in a permutation conjugacy class

**Hrishikesh Huilgolkar** · 5 December 2026

Suppose a cycle type of size \(n\) has \(m_d\) cycles of length \(d\), including \(f=m_1\) fixed points. Write \(s=\sum_d m_d\) and \(a=\max_d m_d\). A cyclic rise of length \(L\) means \(L\) consecutive positions on the circle of positions at which the values, read from the specified starting position, form a strictly increasing sequence in the ordinary order \(1<\cdots<n\). Thus it comprises \(L-1\) consecutive edges outside Cellini's cyclic descent set.

**The maximum length of a cyclic rise over the entire conjugacy class is \(n-s+a\).** On the other hand every ordinary increasing subsequence has length at most \(n-s+f\). In particular, whenever some moving cycle length occurs more often than the number of fixed points, the support of Cellini's cyclic descent map on this class fails to be invariant under rotation. This includes every derangement class in positive degree and every class with one fixed point and a repeated moving cycle length.

Adin, Hegedüs and Roichman ask for rotational invariance of this *support* in Conjecture 7.12. Their Proposition 7.10 proves its failure for rectangular types by exhibiting a full cyclic rise. Proposition 7.11 treats a single moving cycle with any number of fixed points, with two small exceptions. Their cyclic descent map compares each value with its neighbor, including the comparison from the last position to the first. [Original definitions, propositions and conjecture, §7.2](https://alco.centre-mersenne.org/item/10.5802/alco.323.pdf#page=36)

## Upper bound

Regard the labels as a circularly ordered set, in their usual increasing order around the circle. A rise in a permutation \(\pi\) omits \(n-L\) positions, so at least \(s-(n-L)\) of its cycles lie entirely among the retained positions. On the union \(X\) of those whole cycles, the restriction of \(\pi\) is a bijection of \(X\) onto itself preserving the cyclic order: its input order is the order inherited from the rising run, and its outputs are increasing. Every order-preserving bijection of a finite circularly ordered set is a rotation of its list of elements. All cycles of such a rotation have the same length. Hence \(s-(n-L)\le a\), including the case \(X=\varnothing\). For an ordinary increasing subsequence the analogous bijection preserves the linear order, so every complete cycle in it is a fixed point. This gives the ordinary bound.

## A circular layout attaining the bound

Choose a length \(d\) occurring \(a\) times, and retain all vertices of its \(a\) cycles. Place them at consecutive sites \(b_0,\ldots,b_{ad-1}\) around a circle and define \(\pi(b_j)=b_{j+a}\), with subscripts modulo \(ad\). These are exactly \(a\) cycles of length \(d\). Number the open sectors between the sites by \(G_j=(b_j,b_{j+1})\), and choose the distinguished sector \(G_0\).

In every remaining cycle choose one marked vertex \(v_0\). Denote the other vertices by \(v_h\), where \(h\in\{1,\ldots,\ell-1\}\) is the number of forward steps to the mark in that cycle of length \(\ell\). Thus \(\pi(v_h)=v_{h-1}\) for \(h>0\), and \(\pi(v_0)=v_{\ell-1}\). Place \(v_h\) in \(G_{-ah}\), including \(v_0\in G_0\). Order the new vertices in each sector by decreasing \(h\), using the same arbitrary total order of cycles to break ties in every sector. This rule also accommodates a remaining fixed point, which has only its mark.

The \(s-a\) marks are consecutive: they are the final part of \(G_0\). Keep their complement \(R\). The map from \(R\) to \(\pi(R)\) preserves circular order. Indeed a retained boundary site \(b_j\) goes to \(b_{j+a}\); each retained vertex in an intervening sector \(G_j\) goes to \(G_{j+a}\). Within one sector all retained distances \(h\) are positive, so their ordering by \((-h,\text{cycle})\) is preserved on replacing \(h\) by \(h-1\). This argument allows arbitrarily long cycles to visit a sector repeatedly. When \(ad=1\), all new vertices lie in the one open sector, and the same within-sector comparison proves the claim.

Start the domain list \(x_1,\ldots,x_L\) just after the marks and read \(R\) contiguously. If there are no marks choose any start. Give **all** vertices their numerical labels \(1,\ldots,n\) by cutting the same circle immediately before \(\pi(x_1)\). Using the same labels for position and value preserves the prescribed cycle type. Circular preservation and this choice of cut ensure
\[
                 \pi(x_1)<\pi(x_2)<\cdots<\pi(x_L).
\]
The domain list remains cyclically consecutive regardless of where this common cut falls. Its length is \(n-(s-a)\), proving equality.

## The missing rotation

If \(a>f\), rotate the attained cyclic descent set so that the \(L-1\) rising edges begin at position \(1\). A representative of this rotated set would have \(\pi(1)<\cdots<\pi(L)\), contradicting \(L=n-s+a>n-s+f\). With exactly one fixed point and \(q\) moving cycles, the formula also shows that a cyclic rise longer than \(n-q\) exists **if and only if** some moving length repeats. When all moving lengths are distinct, \(n-q\) is the exact maximum and this length comparison alone gives no obstruction.
