# A binomial sum of truncated exponentials

Hrishikesh Huilgolkar

MathOverflow contributor 12493U28 asked whether the finite sum converges for every fixed real parameter $x\geq1$, how its limit behaves as $x$ increases, and whether reversing the order of limits gives zero. A comment on the original post already identified the inner sum that arises in the reverse order. [Original question and comments](https://mathoverflow.net/q/490122)

The answer for fixed $x$ is $-\gamma-e^x E_1(x)$, where $E_1(x)=\int_x^\infty e^{-t}/t\,dt$. For large $x$ the correction begins with $-1/x$. The proof bounds the error after every order in the expansion. Both orders of limits, and the unrestricted joint limit, give $-\gamma$, approximately −0.5772. [Written manuscript](../../truncated-exponential-limit/limit.md)

The formalization defines the finite sum and the exponential integral directly. It proves the needed Laguerre orthogonality by computing polynomial moments. The source question is covered by `TruncatedExponentialLimit.question_490122`, `large_parameter_all_orders`, `joint_limit`, and `proposed_iterated_limit_ne_zero`. The manuscript also studies oscillations at finite $n$, beyond these theorems. [Lean file](TruncatedExponentialLimit.lean)

Use Lean 4.33.1 in the [pinned mathlib environment](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and run `lake env lean -DwarningAsError=true /path/to/TruncatedExponentialLimit.lean`.
