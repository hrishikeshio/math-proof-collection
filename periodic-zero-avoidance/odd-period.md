# A random walk that must avoid zero during part of every period

Hrishikesh Huilgolkar · Local research draft

Start a simple symmetric random walk at zero. Examine it after each pair of steps. In each period of \(2k+1\) observations allow visits to zero in the first \(k\) observations and forbid them in the remaining \(k+1\). Then the probability of obeying the rule through \(n\) complete periods is
\[
                      \frac{\binom{2n}{n}}{4^n},
\]
independently of \(k\). In particular the chance of surviving one period is always \(1/2\). This proves both parts of Gábor V. Nagy's Conjecture 2.20 in the English summary of his 2014 dissertation. [Nagy, p. 5 (PDF page 6)](https://doktori.bibl.u-szeged.hu/id/eprint/2254/8/tezisfuzet_eng.pdf#page=6)

The proof extends the circulant argument Sergey Tarasov used in 2025 for the earlier even-period conjecture of Péter Hajnal and Gábor V. Nagy. In the odd-period problem phase zero is forbidden at every positive period boundary. The start at zero is an exception, which changes the sizes of the two minors. Tarasov gives a general periodic generating-function method and explicitly evaluates the even-period case. The odd-period evaluation follows below from a complementary-minor identity. The sources checked did not identify a separate earlier evaluation for Nagy's odd-period conjecture. [Tarasov, equations (25)–(29)](https://arxiv.org/html/2510.11367v1#S3.SS1.SSS2) · [Hajnal and Nagy, Conjecture 9](https://doi.org/10.37236/3909)

## Returns and the final part of the walk

Count time in pairs of steps. The probability of being back at zero at time \(j\) is \(u_j=4^{-j}\binom{2j}{j}\). Write \(f_j\) for the probability of the first return at \(j\ge1\), and \(t_j\) for the probability of no return through time \(j\), with \(t_0=u_0=1\). Their ordinary generating functions satisfy
\[
U(z)=(1-z)^{-1/2},\qquad F(z)=1-U(z)^{-1},\qquad
T(z)=\frac{1-F(z)}{1-z}=U(z).
\]
The second identity follows by decomposing a return according to the time of its first return; the third sums the tail probabilities.

We prove a slightly broader result. Take period \(p\ge1\) and any run length \(0\le r<p\). The allowed phases of a positive-time return are \(A=\{1,\ldots,r\}\) modulo \(p\). Write \(h_{p,r}(n)\) for the probability of survival to the end of period \(n\), and set \(H_{p,r}(z)=\sum_{n\ge0}h_{p,r}(n)z^{pn}\). Then
\[
            H_{p,r}(z)\,H_{p,p-1-r}(z)=\frac1{1-z^p}.                 \tag{1}
\]
For \(p=2k+1,\ r=k\), both factors are the same and their constant term is one. The desired probability follows by extracting coefficients of \((1-z^p)^{-1/2}\).

## Complementary minors

Let \(S\) be the \(p\)-by-\(p\) cyclic shift with \(S_{i,j}=1\) when \(j=i+1\bmod p\), taking \(S=(1)\) for \(p=1\). An entry \(G(zS)_{i,j}\) collects the terms of any generating function \(G\) whose durations take phase \(i\) to phase \(j\). Put
\[
 C=I-F(zS)=(I-zS)^{1/2},\qquad B=T(zS)=C^{-1}.
\]
All operations are valid on formal series in \(z\), and every principal submatrix of \(C\) has identity constant term. Matrix subscripts denote restrictions to the indicated row and column sets.

A surviving path either has no positive return or has one or more returns, all in \(A\), before its final no-return segment. The first return starts at phase zero, while the overall path ends at phase zero. Summing the possible intermediate returns gives
\[
 H_{p,r}= B_{0,0}+F(zS)_{0,A}\bigl(I-F(zS)_{A,A}\bigr)^{-1}B_{A,0}
        = B_{0,0}-C_{0,A} C_{A,A}^{-1} B_{A,0}.
\]
For \(r=0\) the second term is empty. Let \(I_0=\{0,1,\ldots,r\}\). By the Schur complement, this expression is a determinant divided by \(\det C_{A,A}\). The numerator uses rows \(I_0\), column 0 of \(B\), and columns \(1,\ldots,r\) of \(C\).

Since \(C=B(I-zS)\), its \(j\)-th column is the \(j\)-th column of \(B\) minus \(z\) times the previous column of \(B\). Beginning at \(j=1\), add \(z\) times the preceding, already converted column to column \(j\). The determinant is unchanged and becomes \(\det B_{I_0,I_0}\). Jacobi's identity for complementary principal minors of inverse matrices gives
\[
 H_{p,r}=\frac{\det C_{I_0^c,I_0^c}}{\det C\,\det C_{A,A}}.
\]
Equivalently, Jacobi's identity here follows by taking the determinant of the Schur complement of \(C_{I_0^c,I_0^c}\) in \(C\) and then inverting it. Use determinant one for an empty submatrix.

The two smaller determinants are those for contiguous blocks of lengths \(p-r-1\) and \(r\), respectively. Simultaneously translating the row and column indices of a circulant leaves its entries unchanged. Therefore replacing \(r\) by \(p-1-r\) exchanges the two determinants, so their product cancels. Finally \((\det C)^2=\det(I-zS)=1-z^p\). This gives (1).

## The count when the first violation is in the last period

With \(p=2k+1,\ r=k\), the chance that the first violation is in period \(n\) equals the difference of consecutive survival probabilities,
\[
 \frac{\binom{2n-2}{n-1}}{4^{n-1}}-\frac{\binom{2n}{n}}{4^n}
 =\frac{2C_{n-1}}{4^n},
 \qquad C_j=\frac1{j+1}\binom{2j}{j}.
\]
There are \(4^{pn}\) equiprobable walks with \(pn\) step pairs. Thus the numbers surviving \(n\) periods and first violating the rule in period \(n\) are respectively \(4^{2kn}\binom{2n}{n}\) and \(4^{2kn}2C_{n-1}\), precisely Conjecture 2.20(b) and (a).
