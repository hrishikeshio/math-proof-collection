# A rational generating function for all short middles

**Hrishikesh Huilgolkar** · Local mathematical manuscript · 5 December 2026

Consider an indecomposable permutation that avoids \(312\) and whose square avoids \(132\). For first entry \(2b\), write its consecutive-ending core as \((2b,\ldots,b+1,\ 2b+\eta,\ b,\ldots,1)\). This note counts all the cores with \(b\le|\eta|<2b\), including every permitted insertion into their ends. The series is summed over **all** \(b\ge1\). It supplies the dominant pole of the unrestricted indecomposable series. The original unrestricted enumeration question appears in Archer and Bourne. [Ending reduction](square-even-endings.md) · [Fixed-even classification](square-fixed-even-first.md) · [Archer and Bourne, §5](https://arxiv.org/html/2505.05218v3#S5)

## The words being counted

Put \(|\eta|=b+e\) and \(p=b-e\), so \(p\ge1\) and \(0\le e<b\). Write \(\eta=\gamma\oplus\theta\), with \(|\theta|=b\), and split \(\theta=P Q\) into consecutive subwords of lengths \(p,e\). The short-middle criterion says exactly that \(\theta\) avoids \(312\) and that both \(P,Q\) are layered in relative order. A layered permutation is a direct sum of decreasing blocks. The relative order of \(Q\) determines \(\gamma\). One may insert \(j\) new maxima if \(0\le j<\operatorname{pos}_\theta(1)\) and \(\theta_1,\ldots,\theta_j\) avoid \(231\). Each permitted triple \((P Q,e,j)\) gives a distinct permutation. Its length is \(3p+4e+j\). In particular, the series here includes the boundary \(e=j=0\), also represented in the high-first classification at \(n=3b\). [Short-middle criterion](square-fixed-even-first.md#short-middles-and-periodic-layered-middles) · [Insertion test](square-even-endings.md#how-to-extend-a-consecutive-ending)

Suppose first that \(e>0\). Read the values \(1,\ldots,b\) in increasing order. Every decreasing block of \(P\) occupies an interval of consecutive values. A \(Q\) value between its extremes would give \(312\) with two entries of that block. Moreover every value from the second or a later block of \(Q\) exceeds all of \(P\). Otherwise a larger \(P\) entry, followed by a smaller member of the first \(Q\) block and the indicated member of a later block, would give \(312\).

Consequently the portion through the end of \(P\) and the first block of \(Q\), in increasing value order, has a unique description as a word of two types of symbols. One symbol stands for an entire \(P\) block of any prescribed positive length. The other stands for one member of the first \(Q\) block. Both types must occur. Append a possibly empty sequence of further \(Q\) blocks. Conversely such a specification tells which consecutive values to use and in which block to put them. A \(312\) within either subword is impossible. One crossing the split would need a \(Q\) value between two entries of a descending \(P\) block, or an increasing pair of \(Q\) values below a \(P\) value. The construction excludes both. This proves the bijection.

Let \(S(x)\) count the completed words, with the ordinary length weight \(x\). A \(P\) block weighs \(A=x^3/(1-x^3)\), and a single member of the first \(Q\) block weighs \(Y=x^4\). A later \(Q\) block weighs \(B=x^4/(1-x^4)\). The same \(B\) is the weight of a \(P\) block when we charge one extra \(x\) per \(P\) letter. Define
\[
 U=\frac1{1-A-Y},\quad V=\frac1{1-B-Y},\quad
 U_0=\frac1{1-A},\quad Y_0=\frac1{1-Y},\quad T=\frac1{1-B}.
\]
Here \(U\) counts arbitrary words on the two symbols, \(V\) counts those words after the extra charge on \(P\), and \(T\) counts the tail of further \(Q\) blocks. The resulting rational function is
\[
\boxed{\displaystyle
\begin{aligned}
 S(x)={}&\frac{(A-B)U_0}{1-x}
        +\frac{(A-B)(U-U_0)T}{1-x}\\
       &+\frac{YT}{1-x}\big[(U-Y_0)-x(V-Y_0)\big]
        +YT\,\frac{xY}{1-xY}\big[V(1+B)-Y_0\big].
\end{aligned}}
\]

**Empty \(Q\).** The first \(P\) block has some length \(l\ge1\), and the value \(1\) ends it. Its allowed insertion lengths are \(0,\ldots,l-1\). Summing \(x^{3l}(1-x^l)/(1-x)\) gives \((A-B)/(1-x)\). The remaining \(P\) blocks supply \(U_0\), giving the first term.

**A \(P\) block contains \(1\), with nonempty \(Q\).** Again the first block and its insertions give \((A-B)/(1-x)\). The remaining symbols must contain at least one \(Y\), giving \(U-U_0\), then the tail contributes \(T\). This gives the second term.

**The first \(Q\) block contains \(1\) and \(j\le p\).** Reserve the initial \(Y\) of the symbol word. Every \(j\) from zero through \(p\) is allowed since the chosen prefix stays in \(P\). Summing its weights gives \((1-x^{p+1})/(1-x)\). The term with \(x^p\) changes every \(P\) weight from \(A\) to \(B\), and at least one \(P\) block must occur. This gives the third term.

**The first \(Q\) block contains \(1\) and \(j=p+h>p\).** The selected \(h\ge1\) entries are the largest \(h\) members of the first \(Q\) block, read in decreasing order, and exclude \(1\). No \(P\) value may lie strictly between two selected entries, since it and those entries would give \(231\). Also at most one \(P\) block may lie above the smallest selected entry, since an increasing pair from two such \(P\) blocks followed by that entry would give \(231\). Conversely these are the only ways for \(231\) to cross the split; the selected entries decrease and \(P\) is layered. As the \(P\) blocks consist of consecutive values, this gives a precise condition on the end of the symbol word. Its last \(h\) occurrences of \(Y\) are consecutive, and are followed by at most one \(P\) block. Reserve the initial \(Y\) for the distinct value \(1\), take any word, append the \(h\) required \(Y\)'s and then the optional \(P\) block. For each fixed \(h\) the decomposition is unique, even when the required string continues a longer run of \(Y\)'s. The factor \(x^j\) charges every \(P\) letter and each of the selected \(Y\)'s. Summing over \(h\) gives \(xY/(1-xY)\). Excluding words with no \(P\) block leaves \(V(1+B)-Y_0\) for the middle and optional last block. This gives the fourth term.

At \(x=1/2\) the four contributions, in order, are
\[
 \frac8{45},\quad \frac4{267},\quad \frac{376}{18601},\quad \frac1{2926},
 \qquad S(1/2)=\frac{2499757}{11718630}.
\]

## The dominant pole and the unrestricted secondary term

Let \(\rho\in(0.74,0.75)\) be the unique solution of \(A(\rho)+Y(\rho)=1\). Equivalently \(2\rho^3+\rho^4-\rho^7=1\). The series \(A+Y\) has positive coefficients at exponents three and four, so the only solution of \(A(x)+Y(x)=1\) on \(|x|=\rho\) is \(x=\rho\). Its derivative there is positive. Since \(B(\rho)<A(\rho)\), all other displayed denominators are nonzero throughout the closed disk. The coefficient of \(U\) in the formula for \(S\) is \(T(A-B+Y)/(1-x)>0\) there at \(x=\rho\). Thus \(S\) has a unique simple dominant pole, with coefficient asymptotic \(D\rho^{-n}\), where
\[
 D=\frac{A(\rho)-B(\rho)+Y(\rho)}
 {(1-\rho)(1-B(\rho))\,\rho\,(A'(\rho)+Y'(\rho))}
 =\frac{1}{(1-\rho)\rho\,(A'(\rho)+Y'(\rho))}.
\]

The unrestricted indecomposables outside this series have exponentially smaller counts. All high first values together contribute at most \(2^{\lfloor n/3\rfloor}\). For even first value \(2b\) and cores with \(m\ge2b\), necessarily \(n\ge4b\). There are at most \(2^b\) periodic short heads for any fixed \(b,n\), since each allowed period contributes at most once at a given length. The first long-head family contributes at most \(n2^{b-1}\), and the repeated-block family at most \(n^2\) per \(b\). These estimates hold below the eventual cutoff as well, since each fixed head contributes at most one extension of a given length. After summation over \(b\) these classes are bounded by \(O(n^3 2^{n/4})\). The high-first boundary counted in \(S\) is assigned to \(S\) here. [Even head classification](square-fixed-even-first.md#exactly-two-kinds-of-head) · [High-first count](square-first-entry.md#counts-for-the-unrestricted-class-and-at-bounded-height)

It follows that the unrestricted indecomposable sequence satisfies \(d_n=D\rho^{-n}+O(R^{-n})\) for some \(R>\rho\) with \(R<1\). The full nonempty series is obtained by multiplying the indecomposable series by \((1-x)/(1-2x)\). Its coefficient therefore satisfies
\[
              c_n=K\,2^n-D\,\frac{1-\rho}{2\rho-1}\rho^{-n}
                         +O(R^{-n})
\]
after decreasing \(R>\rho\) if necessary, where \(K=\frac12\sum_{j\ge1}d_j/2^j>0\). This gives the exponential rate and sign of the first correction to the leading term. [Archer and Geary, Lemma 4.1](https://arxiv.org/pdf/2312.14351#page=10)
