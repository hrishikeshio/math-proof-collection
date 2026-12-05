# An exact test for eventual domination of the classical Stanley sequence

**Hrishikesh Huilgolkar** · Local research note, 2 December 2026

Let \(A\) be a modular three-progression-free set of cardinality \(m\), modulo \(N\), containing zero. Write \(S(A)=(a_n)_{n\ge0}\) and \(S(0)=(s_n)_{n\ge0}\). The following test determines from \(m,N\) alone whether \(a_n<s_n\) at every sufficiently large index. It also gives a three-block witness to Moy and Rolnick's Conjecture 7.1. [Original conjecture and modular block theorem](https://arxiv.org/html/1502.06013#S7)

**Theorem.** Read the binary digits of \(m\) as an integer in base three to obtain \(s_m\). Then

$$
\limsup_{n\to\infty}\frac{a_n}{s_n}=\frac{N}{s_m},\qquad
a_n<s_n\text{ eventually}\quad\Longleftrightarrow\quad N<s_m .
$$

**Proof.** Every \(s_j\) is obtained by reading \(j\)'s binary expansion in base three. Start with the formal binary-digit sum or product of two integers \(u,v\). While some coefficient in position \(i\) is at least two, replace two digits there by one digit in position \(i+1\). This preserves the base-two value, decreases the total count of digits, and raises the base-three value by \(3^i\). When all digits are zero or one, they give the desired standard expansion. Hence

$$
s_{u+v}\ge s_u+s_v,\qquad s_{uv}\ge s_u s_v.
$$

Write \(A=\{0=A_0<\cdots<A_{m-1}<N\}\). At \(n=mj+r\), \(0\le r<m\), Moy and Rolnick's block theorem gives \(a_n=Ns_j+A_r\). Meanwhile \(s_n\ge s_m s_j+s_r\), so the upper limit of the ratios is at most \(N/s_m\). At the infinitely many indices \(n=m2^k\) there is exact equality in the ratio since \(a_n=N3^k\) and \(s_n=3^k s_m\). This proves the limit formula. When the ratio on this subsequence equals one, the terms themselves are equal there, giving the strict comparison criterion including its boundary case.

More generally, a positive power of a block under Moy and Rolnick's product gives eventual strict domination exactly when \(N<m^{\log_2 3}\). For every integer \(j\ge1\), putting \(\alpha=\log_2 3\) gives \(j^\alpha/3<s_j\le j^\alpha\). The lower bound uses the leading binary digit. The upper bound follows from \(\sum (2^i)^\alpha\le(\sum 2^i)^\alpha\) over the nonzero binary digits. Apply these bounds and the test above to \(m^h,N^h\) and let \(h\) grow.

## The other extreme

There is also an exact lower limit. Read the binary digits of the rational number \(1/m\) in base three, keeping the radix point in place. Use a terminating expansion whenever there is one. Call the result \(c_m\). Then

$$
\liminf_{n\to\infty}\frac{a_n}{s_n}=N c_m .
$$

To prove this, extend the digit-reading function to real \(x\ge0\) by \(\Phi(x)=\lim_{t\to\infty}3^{-t}s_{\lfloor2^t x\rfloor}\). The limit keeps progressively more binary digits and reads them in base three. Thus \(\Phi(j)=s_j\) at an integer, \(c_m=\Phi(1/m)\), and \(\Phi(2^k x)=3^k\Phi(x)\). From \(\lfloor 2^t(x+y)\rfloor\ge\lfloor2^t x\rfloor+\lfloor2^t y\rfloor\), monotonicity and integer superadditivity give \(\Phi(x+y)\ge\Phi(x)+\Phi(y)\). Writing \(n=\sum_{k\in D}2^k=mj+r\) now gives

$$
s_j+\Phi(r/m)=\Phi(n/m)\ \ge\ \sum_{k\in D}\Phi(2^k/m)=c_m s_n .
$$

This bounds \(a_n=Ns_j+A_r\) below by \(Nc_m s_n\) minus a constant depending only on the block. On the subsequence \(n=2^t\), the quotient \(s_{\lfloor2^t/m\rfloor}/3^t\) tends to \(c_m\) by definition, and the bounded block remainder disappears. This proves sharpness.

The binary expansion of \(1/m\) is eventually periodic, so this lower limit is rational. As an example, the original authors observed that the 15-element block modulo 79 beats the classical sequence at infinitely many indices. Here \(s_{15}=40\), while \(1/15=0.\overline{0001}_2\) gives \(c_{15}=1/80\). Its exact lower and upper limiting ratios are therefore \(79/80\) and \(79/40\). The 63-element block itself gives \(673/728\) and \(673/364\). [Original observation about modulus 79, §7](https://arxiv.org/html/1502.06013#S7)

In particular, \(a_n/s_n\) converges exactly when the block size \(m\) is a power of two. For \(m=2^h\) both limits are \(N/3^h\). Otherwise \(m\lfloor 2^t/m\rfloor\le2^t-1\), since \(m\) never divides a power of two. Supermultiplicativity and monotonicity give

$$
s_m s_{\lfloor2^t/m\rfloor}\le s_{2^t-1}=(3^t-1)/2 .
$$

Dividing by \(3^t\) and taking the limit gives \(s_m c_m\le1/2\). Thus for *every* block of nondyadic size the upper limiting ratio is at least twice the lower one. The modulus-79 example attains the factor two exactly.

## An explicit three-block witness

Use the 17-element block modulo 93 from Moy and Rolnick's Table 1 and two copies of their corrected 63-element block modulo 673. The latter is recorded and checked in the [companion note](modular-sequences.md). The first block is

~~~text
0 7 12 16 18 23 35 41 42 53 57 62 69 74 78 80 92
~~~

Its 136 increasing pairs \((x,y)\) give \(\{2y-x\bmod93\}\) equal to the complement of the block, and \(\{2x-y\bmod93\}\) disjoint from the block, as checked by the same two set comparisons used for modulus 673. The product is a modular block with

$$
m=17\cdot63^2=67{,}473,\qquad N=93\cdot673^2=42{,}122{,}397.
$$

The binary expansion of \(m\) is \(10000011110010001\). Reading it in base three gives \(s_m=43{,}134{,}283>N\). In fact **every index \(n\ge1{,}079{,}568\) satisfies \(a_n<s_n\)**. At these indices \(j=\lfloor n/m\rfloor\ge16\), hence \(s_j\ge81\). The lower bound

$$
s_n-a_n\ge (s_m-N)s_j+s_r-A_r
$$

is positive since \(s_m-N=1{,}011{,}886\) and \(A_r<N\). The stated threshold is a convenient sufficient bound. The construction only uses the paper's finite blocks and product theorem, plus the one repaired entry in the modulus-673 block. [Moy and Rolnick, Proposition 2.7 and Table 1](https://arxiv.org/html/1502.06013#S3.T1)
