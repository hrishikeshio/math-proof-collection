# Which measurable transformations preserve all von Mises laws?

**Hrishikesh Huilgolkar.** AI assistance was used to develop and check this Lean proof.

A single Borel measurable map of the circle carries each positive-concentration von Mises law to another such law if and only if it agrees almost everywhere with a rotation or a reflection. Every such map preserves concentration. The exceptional null set is measured in arclength and works for every input law. [Full standalone Lean proof](VonMisesPreservers.lean) · [Mathematical manuscript](../../von-mises-transformations/circle.md)

Igor asked the family-wide question and a separate question about a transformation between two specified laws. The latter permits the map to depend on the concentration. In 2014 whuber proved that pairwise transport exists via quantiles and reported numerical evidence for the family-wide answer. The checked classification concerns a single map acting on all laws. [Original question](https://mathoverflow.net/questions/173099/what-transformations-preserve-the-von-mises-distribution) · [whuber’s answer](https://stats.stackexchange.com/questions/105905/what-transformations-preserve-the-von-mises-distribution)

## Verified statements

The Lean type `Circle` is the unit circle in the complex plane. The probability measure `VonMises.law p` is the normalized exponential tilt of circle Haar measure with log weight `p.1*x.re + p.2*x.im`. The natural parameter `p=κ(cos μ,sin μ)` gives the density proportional to `exp(κ cos(x−μ))`. Normalization cancels the choice of scale for Haar measure.

| Declaration in `VonMises` | Statement |
| --- | --- |
| `common_map_iff` | The family-wide equivalence for every Borel measurable map, expressed in actual probability-measure pushforwards. |
| `common_map_rigid` | Necessity even allowing the uniform law among the outputs. |
| `concentration_preserved` | Whenever an input of parameter `p` has output parameter `q`, their squared Euclidean lengths are equal. |
| `countable_tests_rigid` | The countable set of input parameters `(π,0)+ℚ²` already forces rigidity. Every parameter in that set has positive concentration. |
| `three_laws` | For an injective Borel map, three input parameters with affinely independent locations in the natural parameter plane suffice. |

## How the proof recovers the input

Fix a reference von Mises variable `X`, write `Y=T(X)`, and let `K_y` be the conditional law of `X` given `Y=y`. Changing the input natural parameter by `t` and comparing the resulting output laws shows that the conditional exponential moment at `y` has the form `c(t) exp(B(t)·y)`. Multiplying the moments at `y` and `−y` gives the same number for almost every `y`. Countably many tests and continuity give this identity for every real `t` on a common full-measure set. Hence the sum of independent draws from `K_y` and `K_{−y}` has a law independent of `y`. [Conditional exponential moments](VonMisesConditional.lean) · [Uniqueness of the sum law](VonMisesChord.lean)

A nonzero sum of two unit complex numbers determines their unordered pair. Its endpoints would therefore determine the unordered output labels `{y,−y}`. Choosing two distinct antipodal pairs shows that their common sum law is concentrated at zero. Independent draws can be opposite almost surely only if both conditional laws are point masses. The coordinate likelihood ratios now express the input as an affine function of the output. Full support on the unit circle forces its linear part to be orthogonal and its translation to vanish. [Measurable-map proof](VonMisesGeneral.lean) · [Affine rigidity and the converse](VonMises.lean)

## Prior work and catalogue scope

The accepted catalogue declaration `mo-173099` says `∀ κ>0, ∃ T` satisfying the displayed differential equation. YevhenDiachenko0’s statement PR was merged. The official API returned `solution: null` on 5 December 2026. SulkBash's PR 125666 and faddat's PR 190350 were open proposals on that declaration. The common-map theorem above answers the broader question in Igor’s opening paragraph. [Catalogue entry](https://lefttosolve.com/api/problems/mo-173099) · [Accepted statement](https://github.com/lefttosolve2/open-math-agents/pull/123513) · [PR 125666](https://github.com/lefttosolve2/open-math-agents/pull/125666) · [PR 190350](https://github.com/lefttosolve2/open-math-agents/pull/190350)

Picard treats affine natural-parameter maps under two-way Markov equivalence of regular exponential experiments. Kato and Jones analyze a specified Möbius family of transformations, which generally enlarges the family of laws. The present proof assumes only forward preservation by one deterministic Borel map. The literature check identified no earlier proof under those hypotheses. [Picard, 1992, §3](https://www.ism.ac.jp/editsec/aism/pdf/044_1_0045.pdf#page=6) · [Kato and Jones, 2010](https://doi.org/10.1198/jasa.2009.tm08313)

## Reproduction

The package pins Lean 4.33.1 and Mathlib v4.33.1. Run the following commands in this folder.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true VonMisesPreservers.lean
```

On the shared Windows research computer, dot-source the repository’s CPU-affinity script before launching Lake. The six printed axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.
