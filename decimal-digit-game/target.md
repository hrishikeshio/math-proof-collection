# Bob wins every decimal target above 36

Hrishikesh Huilgolkar · Local research draft

Alice writes 1. Each subsequent player adds one of the nonzero decimal digits of the number just written. Whoever first reaches or passes the agreed target \(N\) wins. Bob wins every \(N>36\), and in every such game he can make the same first choice. When Alice writes 16, Bob writes 22.

The complete set of targets won by Alice is
\[
\{1,3,4,9,10,11,12,13,14,15,16,23,24,29,30,31,32,36\}.
\]
This proves the conjecture in Bernardo Recamán Santos's November 2018 question. The preceding discussion records the exceptions through 999 from saulspatz and the extension through 2500 from Mark S. The two threads contain no proof for arbitrary targets. [MathOverflow question](https://mathoverflow.net/questions/315018/a-combinatorial-number-game) · [Original discussion and computations](https://math.stackexchange.com/questions/2985890/a-number-game-for-two)

## The proof for every target from 45 onward

Fix \(N\). Call a number *losing* if the player facing it loses with best play. Count numbers at or above \(N\) as losing for the next player, since the player who just wrote one has won. A number below \(N\) is losing precisely when all its legal successors are winning.

Suppose \(N\ge45\), so every number at which we apply this rule is below the target.

1. **37 is winning.** Its successors are 40 and 44, and 40 has the single move to 44. Exactly one of them is losing. Hence 34, whose successors are 37 and 38, is winning exactly when 38 is losing. In particular, if 32 is losing, its successor 34 is winning, so 38 is losing.
2. **28 and 36 have opposite outcomes.** The forced chain \(30\to33\to36\) gives 30 the same outcome as 36. They are the two successors of 28.
3. **32 and 36 cannot both be losing.** Suppose they were. Step 1 makes 38 losing, so its successor 46 is winning. Since 36 is losing, both 39 and 42 are winning. From 42 the choices are 46 and 44, so 44 must be losing. Its sole successor 48 is then winning. Now 39 has only the winning successors 42 and 48, contradicting its winning status.

Bob can therefore win facing 24. If 28 is losing he moves there. Otherwise 36 is losing by step 2, so 32 is winning by step 3. Then both successors of 26, namely 28 and 32, are winning. This makes 26 losing, so Bob moves there from 24. Thus the player facing 22 loses, being forced to move to 24. The opening \(1,2,4,8,16\) is forced, and 22 is one of Bob's two choices at 16. This proves the assertion for infinitely many targets with a fixed set of moves below 45.

## The small targets

The opening settles \(N\le16\) directly. For \(17\le N\le44\), the following table gives all winning choices for Bob at 16. An entry at or above the target is an immediate win. Each row follows by the same backward rule, beginning with all \(j\ge N\) losing.

| Winning choices at 16 | Targets |
|---|---|
| 17 and 22 | 17, 25–26, 33–35, 43–44 |
| 22 alone | 18–22, 27–28, 37–42 |
| Neither | 23–24, 29–32, 36 |

For a reproducible finite check, initialize \(L(j)=1\) for \(N\le j\le N+8\). In descending order \(j=N-1,\ldots,16\), set \(L(j)=\prod_{d}(1-L(j+d))\), with \(d\) ranging over the distinct nonzero digits of \(j\). When a choice \(17\) or \(22\) exceeds the largest initialized entry, its outcome is losing by the terminal rule. The winning choices are those with \(L(j)=1\).
