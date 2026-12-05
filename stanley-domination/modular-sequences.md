# A smaller modular Stanley sequence

**Hrishikesh Huilgolkar** · Local research note, 2 December 2026

Richard Moy and David Rolnick asked whether some modular Stanley sequence eventually has a strictly smaller term at every index than the classical sequence \(S(0)\). A Stanley sequence starts with a finite set containing no three distinct terms in arithmetic progression and repeatedly appends the least larger integer that preserves this property. The modular class has an exact block description. [Moy and Rolnick, *Novel structures in Stanley sequences*, Conjecture 7.1](https://arxiv.org/html/1502.06013#S7)

**Theorem.** Write \(s_0,s_1,\ldots\) for \(S(0)\). For every \(\varepsilon>0\) there is a modular Stanley sequence \(a_0,a_1,\ldots\) such that \(a_n<\varepsilon s_n\) at every sufficiently large index \(n\). In particular Conjecture 7.1 has an affirmative answer.

## A modular block

A modular set \(B\) modulo \(N\) contains \(0\), is contained in \(\{0,\ldots,N-1\}\), and contains no nonconstant progression modulo \(N\). Every omitted residue must have the form \(2y-x\bmod N\) with \(x,y\in B\) and \(x<y\).

Use the last row of Table 1 of the authors' arXiv version with the additional entry \(367\). That row records modulus \(673\) and cardinality \(63\), although the displayed list contains only 62 entries. Including \(367\) gives the following modular set of cardinality \(63\). Moy and Rolnick credit some of their table examples to adaptations of sequences on Jarosław Wróblewski's website. [Moy and Rolnick, Table 1](https://arxiv.org/html/1502.06013#S3.T1)

~~~text
0 11 12 23 45 56 57 68 84 95 110 116 121 127 142 153
194 207 213 218 224 226 237 265 271 276 282 297 303 308
314 355 356 366 367 374 375 385 386 427 433 438 444 459
465 470 476 504 515 517 523 528 534 536 547 588 599 614
620 625 631 646 657
~~~

The finite certificate is included here for reproducibility. Put the displayed integers in the list \(B\) in increasing order. These tests check both possible orientations of each pair for progression freeness, and the required increasing orientation for coverage. The 1,953 unordered pairs give 610 distinct forward residues, precisely the omitted residues.

~~~python
from itertools import combinations

assert B == sorted(set(B)) and len(B) == 63 and B[0] == 0 and B[-1] < 673
forward = {(2*y - x) % 673 for x, y in combinations(B, 2)}
backward = {(2*x - y) % 673 for x, y in combinations(B, 2)}
assert forward == set(range(673)) - set(B)
assert backward.isdisjoint(B)
~~~

Moy and Rolnick's Proposition 2.7 states that if \(B_1,B_2\) are modular sets modulo \(N_1,N_2\), then \(B_1+N_1 B_2\) is modular modulo \(N_1N_2\). The cardinalities multiply by uniqueness of quotient and remainder. Their Theorem 2.4 states that the increasing enumeration of \(B+NS(0)\) is exactly the modular Stanley sequence \(S(B)\). Both facts apply to the corrected block verified above. [Moy and Rolnick, Section 2](https://arxiv.org/html/1502.06013#S2)

## The index comparison

Form the product of 32 copies of \(B\), obtaining a modular set of cardinality \(M=63^{32}\) and modulus \(N=673^{32}\). The useful inequalities are

$$
M>2^{191},\qquad 2N<3^{191}.
$$

Indeed, strict Bernoulli inequality gives \((63/64)^{32}>1-32/64=1/2\). Also \(729/673>1+1/13\), so the binomial theorem gives \((729/673)^{32}>1+32/13+496/169>6\). Rearranging gives the two claimed inequalities.

For any positive integer \(h\), take the product of \(h\) of these enlarged blocks. It has \(M^h\) elements between \(0\) and \(N^h-1\). By the block formula, its Stanley sequence passes through these elements in increasing order after translating them by each successive \(N^h s_q\). At index \(n\ge M^h\), set \(q=\lfloor n/M^h\rfloor\ge1\). Then

$$
a_n < N^h(s_q+1) \le 2 N^h s_q .
$$

The \(n\)-th term \(s_n\) is the integer obtained by reading the binary digits of \(n\) as ternary digits, starting at index zero. In particular \(s_{2^t q}=3^t s_q\). Since \(n\ge M^h q\ge 2^{191h}q\), monotonicity gives \(s_n\ge3^{191h}s_q\). Therefore

$$
\frac{a_n}{s_n}<2\left(\frac{N}{3^{191}}\right)^h
\qquad(n\ge M^h).
$$

The ratio in parentheses is less than \(1/2\). Taking \(h=1\) gives a single explicit modular sequence satisfying \(a_n<s_n\) for every \(n\ge63^{32}\). Choosing \(h\) larger proves the full theorem.

## Scope and priority

Adam Rubinson asks the corresponding question for an arbitrary infinite progression-free sequence in the positive integers. The theorem above covers any sequence \(u_n\) with \(\liminf u_n/s_n>0\), by selecting a smaller factor \(\varepsilon\) and shifting the constructed sequence up by one if required. The case of a general \(u_n\) remains open here. [Rubinson's MathOverflow question](https://mathoverflow.net/questions/518352/does-every-infinite-3-ap-free-sequence-admit-an-eventually-term-wise-smaller-3-a)

The conjecture, original finite block, product operation and decomposition of a modular sequence are due to Moy and Rolnick. The proof uses the corrected block and compares the capacity and modulus of its powers with matching binary and ternary place values. Searches for the conjecture, the modulus-673 example, and subsequent work located no earlier proof of this termwise comparison. Publication priority and independent review remain unconfirmed. [Moy and Rolnick's published paper](https://doi.org/10.1016/j.disc.2015.10.017)
