# Reducing every even-first ending to consecutive low cards

**Hrishikesh Huilgolkar** · Local proof manuscript · 5 December 2026

Let an indecomposable permutation \(\pi\) avoid \(312\) and let \(\pi^2\) avoid \(132\). When the first value is \(2b\), the longer words are all obtained by inserting fewer than \(b\) new maxima into one canonical shorter word. The shorter word ends with \(b,b-1,\ldots,1\). The operation applies at every height and preserves the height exactly. This reduces the unrestricted classification to the consecutive-ending case at each even first value. [Unrestricted question, Archer and Bourne, §5](https://arxiv.org/html/2505.05218v3#S5)

## How to extend a consecutive ending

Take any such valid shorter word with first entry \(2b\), length \(n'\ge3b\), and last \(b\) entries \(b,\ldots,1\). Set \(h=n'-b\). The \(b\) entries just before this ending consist of \(h+1,\ldots,h+b\) in some order; write that order \(h+\theta_1,\ldots,h+\theta_b\). Indeed the square ends in \(2b\), hence its last \(2b\) slots must contain exactly the values \(1,\ldots,2b\). For a consecutive ending this forces the stated \(b\) values immediately before it, since the high inputs in those positions must index the terminal \(b\) slots.

Choose \(0\le r<\operatorname{pos}_{\theta}(1)\) such that the first \(r\) entries of \(\theta\) avoid \(231\). Keep the shorter word through position \(h\). Replace its ending of length \(b\) by an ending of length \(b+r\). In that ending, counting slots from one, place
\[
            n'+i\quad\hbox{in slot }\theta_i\qquad (1\le i\le r).
\]
Fill the other slots left to right with \(b,b-1,\ldots,1\). This makes one admissible permutation. Every indecomposable admissible word of first value \(2b\) and length greater than \(3b\) is obtained in exactly one way, allowing \(r=0\). For the shorter range \(n=2b+j\le3b\), the first-entry lemma gives a layered middle on \(j\) cards and a decreasing ending on the \(j\) smallest cards, with full reversal at \(j=0\). [First-entry lemma](square-first-entry.md)

## Recovering the shorter word

Assume \(n>3b\). The first-entry lemma shows that the first \(b\) entries are \(2b,\ldots,b+1\). All remaining small entries \(b,\ldots,1\) occupy positions greater than \(2b\) in the last \(2b\) slots; the \(b\) positions immediately after the initial \(b\) entries contain only larger values. Let \(h+1\) be the position of \(b\), the earliest of the remaining low entries. Let \(r\) be the number of high entries after it. By the earlier \(312\) restriction these \(r\) high entries exceed every high before \(b\); otherwise \(b\) is the middle position of a forbidden triple. Thus they are the \(r\) largest values. Deleting them produces a word of length \(n'=h+b\) ending in \(b,\ldots,1\). The first \(2b\) positions persist, so \(h\ge2b\) and \(n'\ge3b\).

The last \(2b\) positions of \(\pi\) have as their values precisely the positions of the small entries. This follows by applying \(\pi^{-1}\) to the last \(2b\) values of its square. Consequently the \(r\) largest values, which all follow \(b\), are themselves positions of small entries. The last \(r\) slots are therefore low and the new maxima occur in the first \(b\) slots of the ending of length \(b+r\). Its first slot contains \(b\), hence \(r<b\).

The last \(b\) positions of the retained prefix \(P=\pi(1),\ldots,\pi(h)\) contain exactly \(h+1,\ldots,n'\). To see this, the last \(b-r\) positions of \(P\) are its part in the original terminal \(2b\) slots. They contain the values of the low positions through \(n'\), including \(h+1\), each greater than \(h\). The remaining \(r\) labels in \([h+1,n']\) occur earlier in \(P\). Between any such earlier label and \(h+1\) no entry at most \(h\) can occur, by \(312\)-avoidance. Thus these \(r\) labels immediately precede the final \(b-r\). This proves the assertion and defines \(\theta\).

The square at positions \(1,\ldots,h-b\) now agrees with the square of the shorter word: their input values lie at most \(h\) and the words agree on all such positions. Those square values are exactly \(2b+1,\ldots,n'\). Indeed after deletion the final \(2b\) square values of the shorter word are the complement of \(\theta\) on \([b]\), followed by \(b+1,\ldots,2b\), and the shorter word is a permutation. These two low lists avoid \(132\) because \(\theta\) avoids \(312\). Their separation from the earlier large square entries preserves avoidance. The shorter word itself avoids \(312\) by deletion. This proves it is an admissible consecutive-ending word.

Write \(Y\) for the slots carrying new maxima in the ending. Applying the longer permutation at \(h+\theta_j\) yields a new maximum exactly when \(\theta_j\in Y\). The high part of the longer square ends after \(h-b+r\) positions, hence \(Y=\{\theta_1,\ldots,\theta_r\}\). The newly appended \(r\) square values must increase, since any inversion completes \(132\) with an earlier square value. The earlier part is nonempty since \(h\ge2b\). This forces the stated placement of \(n'+i\); it also proves that the construction is unique.

## The choice of \(r\) and sufficiency

The first slot of the ending must stay low, equivalently \(r<\operatorname{pos}_\theta(1)\). A triple in the longer input that uses a new maximum can cause a \(312\) precisely when the new maxima fail to increase between consecutive runs of slots in \(Y\), or their relative order within a run contains \(312\). Entries in the retained prefix are smaller than the new maxima. Between different runs there is an original low card, smaller than every new maximum. Within a single run the order of the new values is the inverse order to that of the corresponding entries of the prefix of \(\theta\).

Across distinct runs, the required increase follows already from avoidance of \(312\) by \(\theta\). Otherwise a larger selected slot would precede a smaller one in \(\theta\), followed later by a missing slot value lying strictly between them. Thus the prefix on \(Y\) lists its different runs in increasing order of their value ranges. Its inverse avoids \(312\) exactly when that prefix avoids \(231\). Equivalently the prefix avoids both \(231\) and \(312\), so its relative pattern is a direct sum of decreasing blocks.

After the unchanged high part and the increasing new maxima in the square, its low suffix first lists the values \(r+1,\ldots,b\) in the reversed value order of \(\theta_{r+1},\ldots,\theta_b\). This list avoids \(132\) since \(\theta\) avoids \(312\). The remaining slots of the ending give the values \(b+1,\ldots,2b\) in increasing order at the old low cards, and \(r+1-i\) at each new maximum \(n'+i\). These latter entries are the value complements of the new maximum ranks. They decrease across separated runs and avoid \(132\) within a run, precisely by the two input conditions just proved. Those facts exclude every \(132\) across or within the lists. This proves sufficiency.

The height cannot decrease upon insertion. Any decreasing subsequence containing a new maximum starts among the new maxima and uses at most \(r+b<2b\) entries, since the retained prefix precedes them and is smaller. The original \(2b\) small values already decrease. Thus the height is unchanged.

For example, when \(b=3\) there is exactly one one-card extension for each terminal order \(213,231,321\), and one two-card extension for \(231,321\). The order condition for a two-letter prefix holds automatically. At \(b=2\) the only nonempty extension uses \(21\) and inserts a single new maximum immediately before the final \(1\).
