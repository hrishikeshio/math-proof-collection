# Counting barred-pattern avoiders from their highest inverted letter

Hrishikesh Huilgolkar, 5 December 2026. AI assistance was used in preparing and checking this formalization. Lara Pudwell gave an earlier enumeration scheme for the underlying barred-pattern class, and David Callan proposed an inversion-sequence interpretation. The theorem here concerns the later proposed diagonal recurrence. [Pudwell](https://doi.org/10.37236/301) · [OEIS history](https://oeis.org/A137550)

Let \(a_n\) count the permutations of \(0,\ldots,n-1\) in which every occurrence of \(312\) extends to \(31542\) by placing the two largest letters between the second and third letters. Set \(a_0=1\). We prove the proposed identity \(T(n,n)=a_n\) using the triangle in the [original question](https://mathoverflow.net/questions/516096/recurrent-coefficients-with-a137550-on-a-main-diagonal). The counting class is [A137550](https://oeis.org/A137550).

In a nonidentity permutation \(\pi\), let \(s\) be the largest letter that appears after a larger letter. The letters above \(s\) increase from left to right, and \(s+1\) appears before \(s\). Split the permutation just before \(s+1\). All letters of the prefix are less than \(s\).

We claim that \(\pi\) is valid precisely when its standardized prefix is valid and the letters at most \(s\) in the suffix form a decreasing sequence. Necessity of the second condition follows because an ascent \(y<z\) of low suffix letters gives \(s+1,y,z\) in order. The two required witnesses would be a decreasing pair above \(s+1\), which is impossible. Any witnesses for a triple entirely in the prefix must also belong to the prefix. Conversely, consider a \(312\) with letters \(x,y,z\) in position order and \(z\) in the suffix. Since the high letters increase, \(z\le s\). Since the low suffix letters decrease, \(y\) lies in the prefix. Thus \(x<s\) too, and \(s+1,s\) occur in that order strictly between \(y\) and \(z\). They provide the witnesses.

Write \(N+1\) for the permutation size, \(k\) for the prefix length and \(l+1\) for the number of low letters in the suffix. Then \(s=k+l\). Choose the prefix letters from \(0,\ldots,s-1\), a valid relative permutation on those letters, and the \(l+1\) low slots among the \(N-k\) positions strictly after \(s+1\). Put the low letters in those slots in decreasing order and the other letters in increasing order. The distinguished \(s\) is uniquely recovered from the resulting permutation. Including the identity gives
\[
a_{N+1}
=1+\sum_{k=0}^N a_k\sum_{l=0}^{N-k-1}\binom{k+l}{k}\binom{N-k}{l+1}.
\]

Write \(W=1+(1-z)^{-1}\) and \(R_n=\sum_{k=0}^n a_k(zW)^{n-k}\). The binomial expansion gives
\[
[z^k]W^r=\mathbf 1_{k=0}+
\sum_{l=0}^{r-1}\binom{k+l}{k}\binom r{l+1}.
\]
Consequently \([z^n]R_n=a_{n+1}\). The identity \(R_{n+1}=a_{n+1}+zWR_n\) gives the first two source columns. Multiplication by \(1-z\) yields
\[
(1-z)R_{n+1}=a_{n+1}(1-z)+(2z-z^2)R_n,
\]
whose coefficients of degrees \(2\) and above give the remaining source recurrence. Induction on the rows and then on the columns identifies \(T(n+1,j+1)=[z^j]R_n\) for \(0\le j\le n\). Taking \(j=n\) proves the assertion for every positive size.

The formal proof states the cardinality result directly for permutations in ordinary one-line notation. It also constructs the triangle independently from its row differences. From a mathlib checkout at [revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run `lake env lean /path/to/BarredPermutationDiagonal.lean`. The four printed axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. [Lean proof](BarredPermutationDiagonal.lean)
