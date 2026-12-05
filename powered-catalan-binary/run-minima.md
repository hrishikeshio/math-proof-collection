# The individual binary words count marked run minima

Hrishikesh Huilgolkar · Local research note

Martin Rubey observed computationally that a binary recurrence from a 2023 MathOverflow question appears to count permutations avoiding $1$–$23$–$4$ according to the exact set of their marked run minima. The following deletion and insertion argument proves his observation for every size. [Original question and Rubey’s partial answer](https://mathoverflow.net/questions/445425/sequence-that-sums-up-to-the-number-of-permutations-avoiding-the-pattern-1-23-4)

For a permutation $\pi$ of $[N]$, mark a value if it starts a maximal consecutive increasing run and has a larger value somewhere to its right. Denote the marked set by $R(\pi)$. The largest value $N$ cannot be marked. Encode a set $S\subseteq[N-1]$ by

$$t_N(S)=\sum_{s\in S}2^{N-1-s}.$$

**Theorem.** The number of $1$–$23$–$4$ avoiding permutations of $[N]$ whose marked set is precisely $S$ equals $b(t_N(S))$, where $b(0)=1$ and

$$ b(2^h(2q+1))=\sum_{i=0}^h(i+1)b(2^i q). $$

An ascent is an adjacent increasing pair. A permutation avoids $1$–$23$–$4$ exactly when every ascent starts at a left-to-right minimum or ends at a right-to-left maximum. Indeed, an earlier smaller value and a later larger value would complete the forbidden pattern. [Callan, Section 5.3](https://arxiv.org/pdf/1008.2375)

## Removing the largest mark

Fix $v\ge1$ and $S\subseteq[v-1]$. Let $A_H$ count avoiders on $[v+H]$ with marked set $S\cup\{v\}$. Let $D_H$ count avoiders on the ordered alphabet $[v+H]\setminus\{v\}$ with marked set $S$. Call a value above $v$ high. All high values are unmarked in both classes. We shall show

$$ A_0=0,\qquad A_H=A_{H-1}+H D_H\qquad(H\ge1). \tag{1} $$

We use two observations. If the first value is unmarked, it is the largest value, since it starts a run. Also, when all high values are unmarked, the second of two adjacent high values is a right-to-left maximum. For a descent this follows because the second value starts a run. For an ascent, the first value has a larger value to its right, so it must have a smaller immediate predecessor. Avoidance then forces the ascent to end at a right-to-left maximum. In particular, every ascent starting at a high value ends at such a maximum.

We have $A_0=0$ because a largest value cannot be marked. Write $M=v+H$. Permutations counted by $A_H$ that start with $M$ correspond, on dropping this first value, to the $A_{H-1}$ permutations. Removing or prepending an initial largest value preserves every remaining mark and preserves avoidance.

It remains to count those that start below $M$. We construct exactly $H$ of them per permutation $\sigma$ counted by $D_H$. Its first value is either below $v$ or is $M$, by the first observation.

**When $\sigma$ starts below $v$.** Place $v$ at the front, or place it immediately after any high value except the last high value in positional order. These are $1+(H-1)=H$ choices. In each case $v$ starts a run and has a high value to its right. If placed at the front, its old first neighbor is below $v$ and remains a run start. If placed inside, the old next neighbor either is below $v$ and remains a run start, or was the second of two adjacent high values and hence is a right-to-left maximum. No old mark changes. In particular the new $v$, itself followed by a larger value, cannot cause any old right-to-left maximum to lose its status.

The new adjacency entering $v$, when present, is a descent. An ascent leaving $v$ can only end at the high right-to-left maximum just described. Among old ascents, only one starting above $v$ could acquire a new smaller witness to its left. Every such ascent already ends at a right-to-left maximum. Any ascent that acquires $v$ as a larger witness to its right already had the later high value as a witness. Therefore insertion preserves avoidance.

Conversely, if a permutation counted by $A_H$ starts below $v$, its marked $v$ immediately follows a high value and has a high later than it. If its next neighbor is high, that neighbor is a right-to-left maximum because the ascent out of $v$ has the initial smaller value as a witness. Deleting $v$ therefore preserves the marks and makes no forbidden ascent at the new adjacency. If instead the permutation starts with $v$ followed by a value below $v$, deleting the initial $v$ likewise gives precisely the front-insertion case above.

**When $\sigma$ starts with $M$.** Write it as $M W$ and choose any of the $H$ high values $j$. Replace the first $M$ by $j$ and relabel the high values in $W$ by the unique increasing bijection from the remaining old high values to the high values other than $j$. Lower values stay fixed. Prepend $v$ to the result, obtaining $v\,j\,W'$. The mark on $v$ is forced, while $j$ follows a smaller value and is unmarked. The suffix keeps its relative order. If its first value is low, it still follows a larger value. If it is high, then it was a right-to-left maximum by the adjacent-high observation and remains so. Thus all other marks agree.

The ascent $v,j$ starts at the first value. An ascent out of $j$ ends at the first value of $W'$, which in that case is a high right-to-left maximum. Inside $W'$, an ascent starting below $v$ gains no smaller left witness from $v$ or $j$. An ascent starting above $v$ already ended at a right-to-left maximum in $W$. This proves avoidance. The inverse is unique for every permutation beginning $v\,j$ with $j$ high. Delete $v$, promote $j$ to $M$ and standardize the other highs in order. The suffix still avoids the pattern, and an initial largest value cannot participate in it. Its first suffix neighbor, when high, was a right-to-left maximum by the adjacent-high observation, and when low it still follows a larger value. The remaining marks are exactly $S$.

Every avoider counted by $A_H$ that starts below $M$ starts with a value below $v$ or with $v$, since no other high can start. The two constructions and their inverses exhaust these cases. This proves (1).

## Recovering the binary recurrence

For the empty marked set there is exactly one permutation, the decreasing one. Indeed its first value must be the largest, and deleting it repeats the argument. Otherwise let $v$ be the largest marked value, $S$ the smaller marks and $H=N-v\ge1$. Put $q=\sum_{s\in S}2^{v-1-s}$. The desired binary word has integer value $2^{H-1}(2q+1)$. For $1\le J\le H$, order-standardizing the alphabet for $D_J$ leaves each smaller marked label unchanged and yields a permutation of $[v+J-1]$ with code $2^{J-1}q$. The length is strictly smaller than $N$. Thus, by induction on $N$ and telescoping (1),

$$
 A_H=\sum_{J=1}^H J D_J
 =\sum_{i=0}^{H-1}(i+1)b(2^i q)
 =b\bigl(2^{H-1}(2q+1)\bigr).
$$

This gives the exact coefficient for every marked set. Summing over all sets recovers the original dyadic-sum conjecture. A shorter proof of the sum and its connection with Callan’s ordered trees appears in the [companion note](dyadic-sums.md).

Callan’s 2010 paper derived the total counts from a recurrence for ordered trees. In 2018, Enrica Duchi, Veronica Guerrini and Simone Rinaldi gave a two-parameter generating tree for the inverse class and a bijection with valley-marked Dyck paths. The result proved here concerns the exact set of run minima identified by Rubey in 2023. [Callan’s paper](https://arxiv.org/abs/1008.2375) · [Duchi, Guerrini and Rinaldi’s paper](https://journals.sagepub.com/doi/10.3233/FI-2018-1730)
