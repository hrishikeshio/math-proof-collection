# Periodic integers with jointly equidistributed ratios

**Hrishikesh Huilgolkar.** AI assistance was used to develop and check this Lean formalization.

John C asked whether joint equidistribution of two ratios forces a positive integer sequence to be nonperiodic modulo every modulus coprime to some integer $d$. There exists a strictly increasing positive integer sequence periodic modulo **every** positive integer for which both ratios satisfy the joint equidistribution condition. [Original conjecture, second blockquote](https://mathoverflow.net/questions/509100/conjecture-on-bounded-multiplicative-increments-and-equidistribution-modulo-1)

## The two quantifiers

One sequence works simultaneously for every modulus and every rectangle. Its successive ratios are at most 9. For any real endpoints $0\le a\le b\le1$ and $0\le c\le d\le1$, the proportion of indices $0\le j<N$ satisfying

$$
\left\{x_{j+1}/x_j\right\}\in[a,b),\qquad
\left\{x_{j+2}/x_j\right\}\in[c,d)
$$

tends to $(b-a)(d-c)$. For every integer $k\ge1$ and every $j\ge0$, the same sequence satisfies $x_{j+k!}\equiv x_j\pmod k$. Thus the periodicity holds from the first term. The literal conjecture includes $k=1$, whose residues are constant for any sequence. Even if the modulus is required to exceed one, each proposed $d\ge1$ admits the coprime modulus $k=d+1\ge2$. [Formal theorem and finite rectangle counts](JointIntegerRatios.lean)

| Lean declaration in `JointRatios` | Verified result |
| --- | --- |
| `integer_counterexample` | One strictly increasing integer sequence satisfies all the hypotheses and has period $k!$ modulo every $k\ge1$. |
| `rectangle_frequency_limit` | The all-real anchored rectangle criterion in the hypotheses gives the limiting finite-cardinality proportion for every real half-open rectangle. |
| `coprime_modular_conjecture_false` | For each proposed divisor a nontrivial coprime modulus has a positive period. |

## Proof

A transition from a real ratio $r\in[2,4]$ uses a candidate next ratio $s=2+U+V/r$. For independent uniform unit-interval coordinates $U,V$, integrating in $U$ gives uniform fractional part for $s$, and integrating in $V$ gives uniform fractional part for $rs$ conditionally on $r$. A deterministic selection lemma uses these two exact integral identities to keep the sum of squared discrepancies for countably many rational rectangle tests small. The resulting single path has all the required rational rectangle frequencies. This Lean construction uses classical choice for the transitions. [Integral identities](UniformStep.lean) · [Deterministic selection](Greedy.lean) · [Joint rational rectangles](RatioLimits.lean)

At the new index $n\ge1$ choose the largest factorial $P\le n$ and round the desired next integer upward in the residue class assigned at index $n\bmod P$. Since $x_j\ge2^j$, the one-step ratio error is at most $(2j+3)/2^j$. Both one- and two-step errors tend to zero. Rectangles can gain points at a wrap across fractional part one, and the limiting frequency of that boundary strip tends to zero with its width. [Integer lift and modular periods](IntegerLift.lean) · [Boundary-strip estimate](BoxStability.lean)

## Prior work and scope

The same MathOverflow post first asked for real numbers whose two ratio sequences are each equidistributed. The accepted catalogue proof by max-otc answers that marginal question. The present package treats the post's subsequent integer conjecture, which asks for a single joint distribution and makes a claim about modular periodicity. An earlier public manuscript by Hrishikesh Huilgolkar gives a Fourier construction with the alternative period $2^k$ modulo $k$. The formalized construction above supplies the period $k!$ and uses rectangle counts directly. [Accepted catalogue contribution](https://github.com/lefttosolve2/open-math-agents/pull/90511) · [Earlier mathematical manuscript](https://github.com/hrishikeshio/math-proof-collection/blob/main/bounded-ratio-equidistribution/periodic-integers.md)

## Reproduction

The package pins Lean and Mathlib v4.33.1. From this directory run

```powershell
lake exe cache get
lake --wfail build
```

In the shared Windows research workspace, apply the repository CPU-affinity script before launching Lake. The three printed axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.


A [single-file version](IntegerRatioCounterexample.lean) is also available for the project proof checker. Run `lake env lean -DwarningAsError=true /path/to/IntegerRatioCounterexample.lean` in the pinned mathlib environment.
