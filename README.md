# A collection of 33 mathematical proofs

**Hrishikesh Huilgolkar · 5 December 2026**

This collection contains 33 manuscripts addressing questions in combinatorics, geometry, probability, and related fields. Each index entry names the specific claim and links to its proof and an external source. The numbers retain the author's inventory identifiers 6 through 38. Supplementary arguments, figures, and verification programs are included where used by these proofs.

The manuscripts present proofs for mathematical review. Some results are counterexamples, and some use earlier results credited in the manuscripts. Several questions originated in research papers or public discussions. The links identify their authors and the original formulations. Publication of the collection does not establish priority, peer review, or endorsement by the people who posed the questions.

## Review status and prior work

The [Lean formalization index](formalizations/README.md) records the statements checked so far and identifies external theorems used in their interpretation.

- **7 · Stanley sequences.** On December 2, siddsg7 published a proof of Moy and Rolnick's Conjecture 7.1, before this collection's public release. The collection also studies asymptotic ratios for other blocks. [Earlier public proof](https://gist.github.com/siddsg7/033b322edab566ad1112cf0831534d47)
- **19 · Reordering random permutations.** The fixed-number-of-factors conclusion follows from Nica's 1994 theorem on fixed points of nontrivial words in independent random permutations. This also credits the prior work underlying Andersen's suggested asymptotic. The manuscript separately studies a growing number of factors. [Nica](https://doi.org/10.1002/rsa.3240050506) · [Andersen's answer](https://mathoverflow.net/a/396880)
- **23 · Hypercombs.** An earlier preprint gives strict log-concavity for sufficiently long combs at each fixed uniformity. The manuscript's stronger claim covers all lengths. [September 2026 preprint](https://aixiv.science/abs/aixiv.260910.000002) · [Galvin and Sharpe, Question 1.10](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p093.pdf#page=7)
- **28 · Quadratic matrix.** Felix Graeber publicly proved the general odd-size result and even-size extension on December 1, using the same change of basis as this manuscript. The earlier finite cases at sizes 3, 5 and 7 are due to zarnab222-dev. [Graeber's proof](https://github.com/lefttosolve2/open-math-agents/pull/105889#issuecomment-7322236336) · [Finite cases](https://github.com/lefttosolve2/open-math-agents/pull/105941)

The [catalogue and submission notes](CATALOGUE-NOTES.md) record where the scope of the original question or earlier public proofs affects a claim. The [full review index](REVIEW-MAP.md) lists the 33 source questions and the five catalogue cards identified.

- **30 · Von Mises transformations.** This manuscript classifies a single measurable map that preserves membership in the von Mises family for **every** input law. The catalogue entry for a specified input law uses a different quantifier. For a single law, whuber had already given a quantile construction. [Original question](https://mathoverflow.net/q/173099) · [whuber's answer](https://stats.stackexchange.com/questions/105905/what-transformations-preserve-the-von-mises-distribution)
- **31 · Recamán's digit game.** An earlier proof by marcusbuffett resolves the same question. The manuscript here is an independent proof and makes no priority claim. [Earlier proof, item mo-315018](https://github.com/lefttosolve2/open-math-agents/pull/57393)
- **34 · Delayed Pólya urn.** This release determines the limiting law for reinforcement delayed by two draws. The original question allows general delays. [Krnc's question](https://mathoverflow.net/q/347210)
- **35 · Bounded ratios and equidistribution.** The accepted contribution by max-otc treats bounded real ratios and two separate marginal distributions. The present paper studies the integer residue-periodicity prediction and joint distributions. [Earlier accepted contribution, item mo-509100](https://github.com/lefttosolve2/open-math-agents/pull/90511) · [Original question](https://mathoverflow.net/q/509100)

## Manuscripts

| No. | Claim and proof | External source |
|---:|---|---|
| 6 | [Laudone’s Question 4.13 on the proportion and growth rate of cyclic shuffles ending in a singleton block](cyclic-composition-growth/laudone-question-4-13.md) | [Laudone, §§3–4, Question 4.13](https://arxiv.org/html/2607.21466v1#S4.SS1) |
| 7 | [Moy and Rolnick’s Conjecture 7.1 on eventual domination of the classical Stanley sequence](stanley-domination/digit-criterion.md) | [Original conjecture and modular block theorem](https://arxiv.org/html/1502.06013#S7) |
| 8 | [Ismailescu’s rectangle Conjecture 3, disproved by equal-area constructions](ismailescu-rectangle/equal-areas.md) | [Ismailescu, *Slicing the Pie*, §5, Conjecture 3, pp. 271–272](https://link.springer.com/content/pdf/10.1007/s00454-003-0008-5.pdf#page=9) |
| 9 | [Counting finite chains of pattern restrictions on powers of permutations initially avoiding 312 and 321](archer-bourne-chains/finite-pattern-chains.md) | [Original question, §5](https://arxiv.org/html/2505.05218v3#S5) |
| 10 | [Unrestricted enumeration with initial avoidance of 312 and square avoidance of 132](archer-bourne-chains/unrestricted-square-enumeration.md) | [Archer and Geary, Table 2, Lemma 4.1 and Remark 4.1](https://arxiv.org/html/2312.14351v1#S4) |
| 11 | [Unrestricted enumeration with initial avoidance of 312 and square avoidance of 231](archer-bourne-chains/square-avoids-231.md) | [Archer and Geary, Theorem 3.4, Lemma 4.3, Theorem 4.5 and Table 2](https://arxiv.org/html/2312.14351v1#S4) |
| 12 | [Unrestricted enumeration with initial avoidance of 312 and square avoidance of 321](archer-bourne-chains/square-avoids-321.md) | [Archer and Geary, Table 2, Lemma 4.4, Theorem 4.6](https://arxiv.org/html/2312.14351v1#S4) |
| 13 | [Du Preez and coauthors’ Problem 6.8, counting admissible tableaux for every shape](archer-bourne-chains/admissible-tableaux.md) | [Problem 6.8](https://arxiv.org/html/2412.18058v1#S6) |
| 14 | [Du Preez and coauthors’ Problem 6.9, counting colorings of any admissible tableau at a given cycle type](archer-bourne-chains/admissible-tableau-coloring-transfer.md) | [Problem 6.9](https://arxiv.org/html/2412.18058v1#S6) |
| 15 | [Adin–Hegedüs–Roichman Conjecture 7.12 on rotations of circular descent sets](archer-bourne-chains/cellini-cyclic-descent-classification.md) | [Conjecture 7.12 and Propositions 7.10–7.11](https://www.numdam.org/item/10.5802/alco.323.pdf#page=31) |
| 16 | [The peak-count question in §5 of Adin–Elizalde–Gessel–Roichman for two copies of the same cycle](archer-bourne-chains/cycle-shuffle-peaks.md) | [Original question, §5](https://arxiv.org/html/2611.15723v1#S5) |
| 17 | [Jandhyala’s Conjecture 4 on the range of the smallest-enclosing-triangle probability](enclosing-polygons/triangle-range.md) | [Jandhyala, *Does the smallest enclosing copy fit?*, version 4, Corollary 2 and Conjecture 4](https://doi.org/10.5281/zenodo.24406642) |
| 18 | [The March 2025 binomial-sum question on the limit of a truncated exponential](truncated-exponential-limit/limit.md) | [Original question and comments](https://mathoverflow.net/questions/490122/does-lim-limits-n-to-infty-sn-x-exist-for-x-geqslant-1-what-is-its-asy) |
| 19 | [Andersen’s fixed-number-of-shuffles conjecture on returning a growing deck to its original order](reorder-shuffles/threshold.md) | [Original question](https://mathoverflow.net/q/396827) |
| 20 | [The 2023 conjecture identifying dyadic block sums with powered Catalan numbers](powered-catalan-binary/dyadic-sums.md) | [Original question and Martin Rubey’s partial answer](https://mathoverflow.net/questions/445425/sequence-that-sums-up-to-the-number-of-permutations-avoiding-the-pattern-1-23-4) |
| 21 | [The leading-denominator conjecture for integer tetrahedra of fixed perimeter, disproved as stated](integer-tetrahedra/perimeter-constant.md) | [Original conjectures, §§4.1–4.2](https://arxiv.org/pdf/2112.00899#page=12) |
| 22 | [Nagy’s odd-period conjecture for zero avoidance by a simple random walk](periodic-zero-avoidance/odd-period.md) | [Nagy, p. 5 (PDF page 6)](https://doktori.bibl.u-szeged.hu/id/eprint/2254/8/tezisfuzet_eng.pdf#page=6) |
| 23 | [Galvin and Sharpe’s Question 1.10(4) for uniform linear hypercombs of all lengths](hypercomb-independence/log-concavity.md) | [Galvin and Sharpe, Theorem 1.7, Corollary 1.8, Note 1.9 and Question 1.10](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p093.pdf#page=7) |
| 24 | [A137550 as the main diagonal of the array proposed in 2026](barred-permutation-diagonal/diagonal.md) | [sequence entry](https://oeis.org/A137550) |
| 25 | [The sharp area ratio between a polygonal chain and a circular arc with the same endpoints and length](polygonal-arc-area/proof.md) | [Dan's question and partial answer](https://math.stackexchange.com/questions/4453332/conjecture-about-areas-of-circular-segment-and-polygon-with-equal-perimeter-shar) |
| 26 | [Elizalde’s question on the precise growth of the number of permutations avoiding the pattern \(1\!-\!23\!-\!4\)](powered-catalan-binary/full-asymptotic.md) | [Elizalde, Sections 6–7](https://arxiv.org/pdf/math/0505254) |
| 27 | [Bevan, Cheon and Kitaev’s asymptotic predictions for permutations avoiding \(12\!-\!34\), counted together](vincular-pair-ascents/exact-asymptotics.md) | [Published paper, §3.2](https://doi.org/10.1016/j.ejc.2024.104117) |
| 28 | [The periodicity and rotation assertions in MathOverflow question 511647 about a quadratic matrix rule](cyclic-quadratic-matrix/rotation.md) | [Original description of the matrix and both questions](https://mathoverflow.net/q/511647) |
| 29 | [Gro-Tsen’s monotonicity question for the mean distance determined by weighted chords](weighted-chords/rectangle.md) | [Gro-Tsen's question](https://mathoverflow.net/posts/comments/1328260) |
| 30 | [Which deterministic transformations preserve every von Mises distribution on a circle](von-mises-transformations/circle.md) | [Original question](https://mathoverflow.net/questions/173099/what-transformations-preserve-the-von-mises-distribution) |
| 31 | [The winning player for each decimal target in Bernardo Recamán’s digit game](decimal-digit-game/target.md) | [MathOverflow question](https://mathoverflow.net/questions/315018/a-combinatorial-number-game) |
| 32 | [The coin-toss cutoff proposed by Addona, Wagon and Wilf, including its exceptions](binomial-comparison/eventual-cutoff.md) | [Authors' question, p. 38](https://arxiv.org/pdf/1002.1763#page=38) |
| 33 | [Bender and Canfield’s degree criterion for Poisson overlap with a random labeled tree](cayley-tree-overlap/degree-criterion.md) | [Bender and Canfield, *Intersections of Randomly Embedded Sparse Graphs are Poisson*, Theorem 2 and the question following it](https://mathweb.ucsd.edu/~ebender/reprints/104.pdf#page=2) |
| 34 | [The limiting law for the two-step delay in Matjaž Krnc’s Pólya urn question](delayed-polya-urn/two-step-density.md) | [Original question and numerical results](https://mathoverflow.net/questions/347210/) |
| 35 | [A counterexample to the modular-periodicity prediction in MathOverflow question 509100](bounded-ratio-equidistribution/periodic-integers.md) | [Original question and comments, March 2026](https://mathoverflow.net/q/509100) |
| 36 | [Nonidentifiability for two-component mixtures in Nguyen and Gupta’s proposed models](nested-dirichlet/mixture-identifiability.md) | [Nguyen and Gupta, Remark 25](https://arxiv.org/html/2603.21914v1#S5) |
| 37 | [Vatter’s question on attainable limiting derangement proportions in permutation classes](derangement-proportions/all-real-limits.md) | [Vatter, §4 and updates](https://dmtcs.episciences.org/en/articles/17543/download) |
| 38 | [The rate of decay of the derangement probability for separable permutations, answering Cowan’s prediction](derangement-proportions/separable-derangement-constant.md) | [Cowan, Conjectures 11–12](https://doi.org/10.5281/zenodo.22044502) |

## Authorship and verification

Hrishikesh Huilgolkar is the named author of the collection. OpenAI Codex assisted with the research, developing and drafting arguments, checking proofs, writing verification programs, and preparing this release. AI-assisted checks are part of the research process. Each manuscript gives its own assumptions and evidence. Source authors retain credit for their questions, theorems, and any earlier solutions.

The [scope and supporting files](RELEASE-NOTES.md) distinguish included materials from references to other working papers. The [file checksums](MANIFEST.sha256) identify this edition; the [citation metadata](CITATION.cff) give its author, title, date, and version.
