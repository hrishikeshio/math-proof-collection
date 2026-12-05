# An endpoint generating function for Nagy’s odd periods

**Hrishikesh Huilgolkar · 5 December 2026.** AI assistance was used to prepare and check this formalization. The [Lean file](NagyOddPeriod.lean) proves both counts for every period size and every number of periods. To reproduce it, run `lake env lean /path/to/NagyOddPeriod.lean` from a mathlib checkout at [revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) with its cache installed. The axiom reports for the source equalities list only `propext`, `Classical.choice` and `Quot.sound`.

Let \(m=2k+1\). Divide the original simple walk into half-periods of \(m\) unit steps. Number the half-periods starting at 1. A walk survives if it avoids the origin throughout the even-numbered half-periods. Every junction at the start of one of these half-periods has odd height. Write \(X_j\) for the walk's displacement during half-period \(j\), \(S_j=X_1+\cdots+X_j\), and take \(\operatorname{sgn}(0)=0\). These definitions implement both parts of [Nagy's Conjecture 2.20](https://doktori.bibl.u-szeged.hu/id/eprint/2254/8/tezisfuzet_eng.pdf#page=6).

For an even endpoint payoff \(f\), the expected payoff of an \(m\)-step walk started at \(a\), killed if it hits zero including either endpoint, equals
\[
 \operatorname{sgn}(a)\,\mathbb E[\operatorname{sgn}(a+X_1)f(a+X_1)].
\]
The expression on the right vanishes at zero by reflection symmetry. At a positive starting site it satisfies the two-neighbor recursion for the killed walk, including at site 1. At a negative starting site reflect all increments. The formula at duration zero follows immediately, proving the identity by induction on the duration. Both a free half-period and a killed half-period take even continuation payoffs to even functions. Iterating backwards from the payoff 1 gives the survival probability as \(\mathbb E\prod_{j=1}^{2n}\operatorname{sgn}(S_j)\).

Let \(P(w)=\mathbb E w^{X_1}\) and introduce the time series with Laurent-polynomial coefficients
\[
 C(z,w)=1+\sum_{j\ge1} z^j \mathbb E\!\left[w^{S_j}\prod_{i=1}^j\operatorname{sgn}(S_i)\right].
\]
Before multiplying by the last sign, the endpoint weights form \(zPC\). Their coefficient at endpoint zero vanishes in every time degree. At odd time zero is impossible. At positive even time negate all increments. This preserves endpoint zero and negates the product of the odd number of preceding signs. Consequently \(D_+=(1+zP)C\) has only positive spatial exponents in every positive time degree, while \(D_-=(1-zP)C\) has only negative ones. Both have time-zero coefficient 1.

Commutativity gives
\[
 D_+(z,w)D_+(-z,w) = D_-(z,w)D_-(-z,w).
\]
In every positive time degree the two products have disjoint spatial supports. Thus both products are identically 1. Set \(w=1\). Then \(P(1)=1\), and reflecting all increments shows \(C(-z,1)=C(z,1)\). It follows that
\[
 (1-z^2) C(z,1)^2=1.
\]
The constant term of \(C\) is 1. Hence its coefficient of \(z^{2n}\) is \(\binom{2n}{n}/4^n\), proving the survival enumeration. Subtracting consecutive survival probabilities proves the first-failure enumeration. The simple nearest-neighbor law was used for the killed half-period identity. The generating-function calculation itself applies to every finitely supported symmetric distribution of odd integer increments.

The signed statistic is also related to the finite occupation law of [Sparre Andersen (1949)](https://doi.org/10.1080/03461238.1949.10419756). That result with continuous increments has no ties. Here the odd-increment parity accounts directly for ties in the discrete walk. [Tarasov's periodic renewal argument](https://arxiv.org/html/2510.11367v1#S3) is a different route to the related even-period theorem.
