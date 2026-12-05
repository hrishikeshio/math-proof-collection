# An exact formula for every odd first entry in the square-avoidance problem

**Hrishikesh Huilgolkar** · Local mathematical manuscript · 5 December 2026

Let \(\pi\) avoid the classical pattern \(312\), and let \(\pi^2\) avoid \(132\). There is no height restriction. For every odd first entry \(a\), the indecomposable solutions have the following explicit description. Here and below, indecomposable means indecomposable under direct sum. Archer and Geary showed that an arbitrary nonempty solution consists of an indecomposable solution ending in \(1\), followed by a direct sum of decreasing blocks. Thus the first-component classification gives the full generating function for the odd-first subfamily. [Archer and Geary, Lemma 4.1](https://arxiv.org/html/2312.14351v1#S4)

## Which first entries occur

Write \(a=\pi(1)\), \(n=a+m\), and first assume \(\pi(n)=1\). If \(a\) is odd then \(0\le m\le\lfloor a/2\rfloor\). Throughout that range, for **every** \(a\), even or odd, the complete list is
\[
 (a,a-1,\ldots,m+1),\qquad
 (a+\sigma_1,\ldots,a+\sigma_m),\qquad
 (m,m-1,\ldots,1),                                      \tag{1}
\]
where \(\sigma\) is any direct sum of decreasing blocks on \([m]\). For \(m=0\) take the empty middle and last lists. There is one solution at \(m=0\) and \(2^{m-1}\) at every positive \(m\) in this range. Every permutation in (1) has longest decreasing subsequence of length exactly \(a\).

To prove necessity, call the entries \(1,\ldots,a\) small and let \(S\) be their positions. These entries occur in decreasing order since an ascending pair after the initial \(a\) would make \(312\). The square ends in \(a\). Each entry greater than \(a\) in the square must precede every entry less than \(a\), since otherwise these entries and the last \(a\) would make \(132\). Its last \(a\) values therefore form \([a]\). For the terminal interval \(T=[n-a+1,n]\) of positions this gives \(\pi(T)=S\). The small entries lying in those terminal positions form an initial value interval \([t]\), so
\[
 S\cap[1,a]=[t],\qquad |S\cap T|=t.                        \tag{2}
\]

Consider a position \(p>a\) occupied by a small value \(j\). Before \(j\), every large entry must be smaller than every large entry after \(j\), again by \(312\) avoidance. Counting the \(a-j+1\) small entries through position \(p\) shows that the large values seen there form \([a+1,p+j-1]\). The value \(p\) occurs strictly earlier than position \(p\). Its position must belong to \(T\), since \(p\in S=\pi(T)\). Hence \(p\) itself lies in \(T\). This accounts for all \(a-t\) members of \(S\) above \(a\); by (2) the others occupy precisely the first \(t\) positions. Counting the overlap gives
\[
                t=a-t+\max(0,t+a-n).                          \tag{3}
\]

In particular \(t\ge a/2\). Equality requires \(m\ge t\), while strict inequality implies \(t=a-m\) and \(m<a/2\). For odd \(a\) only strict inequality is possible. For every \(a\) with \(m\le a/2\) the formula gives \(t=a-m\), including equality. The \(m\) positions from \(t+1\) through \(a\) contain no small value. They consume every large entry, establishing the three intervals in (1).

Set \(t=a-m\). The square of (1) is the concatenation
\[
 (a+\sigma_m,\ldots,a+\sigma_1),\quad (m+1,\ldots,t),\quad
 (m+1-\sigma_1,\ldots,m+1-\sigma_m),\quad (t+1,\ldots,a).
\]
The first interval contains the largest values. The middle increasing interval lies above the third interval and below the final increasing interval. A \(132\) occurrence must therefore lie within the first or third interval. This excludes respectively \(231\) and \(312\) in \(\sigma\). Likewise a \(312\) in (1) would have to lie inside its middle interval. A permutation avoiding both \(231\) and \(312\) is exactly a direct sum of decreasing blocks: the entries preceding \(1\) are the next smallest values by \(312\) avoidance and must decrease by \(231\) avoidance; apply induction after that first block. The decreasing small values in (1) have length \(a\). A decreasing subsequence using a large value has length at most \(2m\le a\).

The interval of possible lengths is sharp for even first entries as well. For \(a=2b\ge2\) and \(n\ge3b\), one example begins with \(2b,2b-1,\ldots,b+1\), continues with the increasing list \(2b+1,\ldots,n\), and ends with \(b,b-1,\ldots,1\). Its square consists successively of the decreasing interval \([2b+1,3b]\), the increasing interval \([3b+1,n]\), the decreasing interval \([1,b]\), and the increasing interval \([b+1,2b]\). These four intervals avoid \(132\), and the starting permutation avoids \(312\). Thus every even first entry occurs at every length \(n\ge a\).

## Counts for the unrestricted class and at bounded height

At fixed \(n\), the number of indecomposable solutions with \(a\ge 2n/3\) is exactly \(2^{\lfloor n/3\rfloor}\). Indeed \(m=n-a\) ranges from zero through \(\lfloor n/3\rfloor\), and the counts in (1) sum to this value.

For all odd \(a\) together the ordinary generating function for indecomposable solutions is
\[
 B_{\rm odd}(x)
   =\frac{x}{1-x^2}\left(1+\sum_{m\ge1}2^{m-1}x^{3m}\right)
   =\frac{x(1-x^3)}{(1-x^2)(1-2x^3)}.
\]
For each \(m\), the least possible odd first value is \(2m+1\). Appending an arbitrary sequence of decreasing layers gives the generating function for **all nonempty solutions with odd first value**,
\[
              C_{\rm odd}(x)=\frac{1-x}{1-2x}\,B_{\rm odd}(x).
\]
If a maximum decreasing-subsequence length \(H\) is prescribed, retain just odd \(a\le H\) in (1), and use the tail factor \((1-x-x^2-\cdots-x^H)^{-1}\). In particular a first value of five gives one possible first component of each length five and six, two of length seven, and none of any other length.

Archer and Bourne treat height three and pose the longer-decreasing-pattern question. The trureturing record supplies the exact height-four classification. The formulas here concern all odd first entries at arbitrary height and the stated portion of every even-first slice. [Archer and Bourne, §§4–5](https://arxiv.org/html/2505.05218v3#S5) · [Height-four enumeration](https://www.trureturing.org/knowledge/node/d782d3fc8aba6e322ffba9a7fffe855b74cea38161f51209741eeed69c48e35a/)
