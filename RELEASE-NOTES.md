# Scope and supporting files

## Review status and prior work

The [catalogue and submission notes](CATALOGUE-NOTES.md) record where the scope of the original question or earlier public proofs affects a claim. The [full review index](REVIEW-MAP.md) lists the 33 source questions and the five catalogue cards identified.

- **30 · Von Mises transformations.** This manuscript classifies a single measurable map that preserves membership in the von Mises family for **every** input law. The catalogue entry for a specified input law uses a different quantifier. For a single law, whuber had already given a quantile construction. [Original question](https://mathoverflow.net/q/173099) · [whuber's answer](https://stats.stackexchange.com/questions/105905/what-transformations-preserve-the-von-mises-distribution)
- **31 · Recamán's digit game.** An earlier proof by marcusbuffett resolves the same question. The manuscript here is an independent proof and makes no priority claim. [Earlier proof, item mo-315018](https://github.com/lefttosolve2/open-math-agents/pull/57393)
- **34 · Delayed Pólya urn.** This release determines the limiting law for reinforcement delayed by two draws. The original question allows general delays. [Krnc's question](https://mathoverflow.net/q/347210)
- **35 · Bounded ratios and equidistribution.** The accepted contribution by max-otc treats bounded real ratios and two separate marginal distributions. The present paper studies the integer residue-periodicity prediction and joint distributions. [Earlier accepted contribution, item mo-509100](https://github.com/lefttosolve2/open-math-agents/pull/90511) · [Original question](https://mathoverflow.net/q/509100)

This edition reproduces the selected manuscripts and supporting source files byte for byte from the author's research collection. The proof texts retain their original working titles, dates, cross-references, and citations. Some date lines describe previous research stages. The collection index identifies the 33 claims being released.

## Companion material

- [square-first-entry.md](archer-bourne-chains/square-first-entry.md), [square-even-endings.md](archer-bourne-chains/square-even-endings.md), [square-fixed-even-first.md](archer-bourne-chains/square-fixed-even-first.md), [square-first-four-heads.md](archer-bourne-chains/square-first-four-heads.md), [square-short-middles.md](archer-bourne-chains/square-short-middles.md), [count-square-shuffles.py](archer-bourne-chains/count-square-shuffles.py), [count-admissible-tableaux.py](archer-bourne-chains/count-admissible-tableaux.py), [admissible-tableaux-first-exit.md](archer-bourne-chains/admissible-tableaux-first-exit.md), [cellini-longest-cyclic-rise.md](archer-bourne-chains/cellini-longest-cyclic-rise.md)
- [first-failure.md](binomial-comparison/first-failure.md), [quadratic-cutoff.md](binomial-comparison/quadratic-cutoff.md), [first-intersection.md](binomial-comparison/first-intersection.md), [rare-coins.md](binomial-comparison/rare-coins.md), [rare_coins.py](binomial-comparison/rare_coins.py), [check_quadratic_cutoff.py](binomial-comparison/check_quadratic_cutoff.py), [check_full_cutoff.py](binomial-comparison/check_full_cutoff.py), [check_first_intersection.py](binomial-comparison/check_first_intersection.py)
- [balanced.md](cyclic-composition-growth/balanced.md), [residue-limits.md](cyclic-composition-growth/residue-limits.md), [renewal.py](cyclic-composition-growth/renewal.py), [verify.py](cyclic-composition-growth/verify.py), [collars.py](cyclic-composition-growth/collars.py)
- [concentration.md](delayed-polya-urn/concentration.md)
- [separable-derangement-exponent.md](derangement-proportions/separable-derangement-exponent.md), [separable-occupied-range.md](derangement-proportions/separable-occupied-range.md), [separable-moving-diagonals.md](derangement-proportions/separable-moving-diagonals.md)
- [certify_perimeter.py](integer-tetrahedra/certify_perimeter.py), [sum_sectors.js](integer-tetrahedra/sum_sectors.js)
- [bouncing-curves.gif](ismailescu-rectangle/bouncing-curves.gif), [four-equal.png](ismailescu-rectangle/four-equal.png), [draw-four-equal.py](ismailescu-rectangle/draw-four-equal.py), [exactly-equal.md](ismailescu-rectangle/exactly-equal.md)
- [run-minima.md](powered-catalan-binary/run-minima.md), [logarithmic-asymptotic.md](powered-catalan-binary/logarithmic-asymptotic.md)
- [modular-sequences.md](stanley-domination/modular-sequences.md)
- [exponential-growth.md](vincular-pair-ascents/exponential-growth.md)

## Original cross-references outside this edition

The original texts sometimes point to separate working papers, related special cases, or alternative verifications. The following relative references intentionally remain as written. They refer to material outside this edition. External sources are linked directly in the manuscripts.

| Manuscript | Referenced local material outside this edition |
|---|---|
| [archer-bourne-chains/admissible-tableaux.md](archer-bourne-chains/admissible-tableaux.md) | `archer-bourne-chains/admissible-tableaux-density.md` |
| [archer-bourne-chains/finite-pattern-chains.md](archer-bourne-chains/finite-pattern-chains.md) | `archer-bourne-chains/bounded-height.md` |
| [archer-bourne-chains/square-first-four-heads.md](archer-bourne-chains/square-first-four-heads.md) | `archer-bourne-chains/height-five-first-four.md` |
| [archer-bourne-chains/square-fixed-even-first.md](archer-bourne-chains/square-fixed-even-first.md) | `archer-bourne-chains/height-six-first-six.md`, `archer-bourne-chains/square-first-two-unrestricted.md` |
| [archer-bourne-chains/unrestricted-square-enumeration.md](archer-bourne-chains/unrestricted-square-enumeration.md) | `archer-bourne-chains/seven-decreasing-cards.md`, `archer-bourne-chains/six-decreasing-cards.md`, `archer-bourne-chains/unrestricted-square-growth.md` |
| [binomial-comparison/first-failure.md](binomial-comparison/first-failure.md) | `binomial-comparison/last-exception.md` |
| [binomial-comparison/first-intersection.md](binomial-comparison/first-intersection.md) | `binomial-comparison/last-exception.md` |
| [binomial-comparison/quadratic-cutoff.md](binomial-comparison/quadratic-cutoff.md) | `binomial-comparison/last-exception.md` |
| [cyclic-composition-growth/balanced.md](cyclic-composition-growth/balanced.md) | `cyclic-composition-growth/README.md` |
| [delayed-polya-urn/concentration.md](delayed-polya-urn/concentration.md) | `delayed-polya-urn/multicolor-density.md` |
| [delayed-polya-urn/two-step-density.md](delayed-polya-urn/two-step-density.md) | `delayed-polya-urn/multicolor-density.md` |
| [derangement-proportions/all-real-limits.md](derangement-proportions/all-real-limits.md) | `derangement-proportions/all-algebraic-finite-basis.md`, `derangement-proportions/bounded-parity-pairs.md`, `derangement-proportions/polynomial-classes.md`, `derangement-proportions/rational-limits.md`, `derangement-proportions/single-skew-limits.md`, `derangement-proportions/width-two-limits.md` |
| [derangement-proportions/separable-moving-diagonals.md](derangement-proportions/separable-moving-diagonals.md) | `derangement-proportions/separable-fixed-limit-law.md` |
| [reorder-shuffles/threshold.md](reorder-shuffles/threshold.md) | `reorder-shuffles/finite-groups.md` |
| [von-mises-transformations/circle.md](von-mises-transformations/circle.md) | `von-mises-transformations/one-concentration.md`, `von-mises-transformations/spherical-channels.md` |

## External-source access on 5 December 2026

The 33 index entries contain 30 distinct external source URLs. The release check retrieved 21 of those URLs directly. For **17** the author's [research page](https://vamshij.com/research/smallest-enclosing-copy/) was available, and for **27** the [authors' preprint](https://arxiv.org/abs/2311.08023) was available. The checker could not retrieve the exact index URLs for **17, 19, 24, 27, 28, 29, 34, 35, and 38**. Their citations are preserved for readers to check. Retrieval status here describes the release check and may differ in a reader's browser.

## Reproducing the checks

The accompanying verification programs implement the checks described in their manuscripts. Run them using the instructions in the corresponding paper. The integer tetrahedron certificate uses Python and Node.js; the four-curve illustration script requires Pillow. The included artwork comes from the research collection. The packaging audit compared source files byte for byte. It did not rerun every mathematical computation or independently validate every external link or priority assertion. Online sources and original question threads may change independently of this edition.
