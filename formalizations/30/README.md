# A common map preserving von Mises laws on the circle

**Hrishikesh Huilgolkar.** AI assistance was used to develop and check this formalization.

The Lean proof classifies injective Borel transformations of the unit circle that carry every positive-concentration von Mises law to another such law. Exactly the rotations and reflections, up to arclength-almost-everywhere equality, have this property. Three input laws with affinely independent natural parameters already force that conclusion. The formalization allows the output parameters of those three tests to include zero. [Checked Lean source](VonMises.lean)

The law in Lean is a probability measure on the actual complex unit circle. For natural parameter `p=(u,v)` it is the normalized exponential tilt of circle Haar measure with log weight `u*x.re+v*x.im`. Taking `p=κ(cos μ,sin μ)` gives the density in Igor's question. The scale chosen for Haar measure cancels on normalization. `VonMises.three_laws` states the three-test result. `VonMises.common_injective_iff` gives both directions with positive input and output concentrations, using equality of measure pushforwards. [Mathematical manuscript](../../von-mises-transformations/circle.md)

## Source and prior work

Igor asked about a common map preserving the family and also displayed a one-input transport equation. In 2014 whuber gave the quantile transport for a specified pair and reported numerical evidence for the rotation/reflection classification across the entire family. The accepted catalogue statement `mo-173099` allows the map to depend on the input concentration. The public catalogue API returned `solution: null` on 5 December 2026. Existing submissions include PRs 125666 and 190350 on that transport statement. [Original question](https://mathoverflow.net/questions/173099/what-transformations-preserve-the-von-mises-distribution) · [whuber’s answer](https://stats.stackexchange.com/questions/105905/what-transformations-preserve-the-von-mises-distribution) · [Official catalogue declaration](https://lefttosolve.com/api/problems/mo-173099) · [PR 125666](https://github.com/lefttosolve2/open-math-agents/pull/125666) · [PR 190350](https://github.com/lefttosolve2/open-math-agents/pull/190350)

Log likelihood ratios are a classical tool for natural exponential families. Picard treats affine natural-parameter maps arising under two-way Markov equivalence of regular exponential experiments. Kato and Jones analyze a particular Möbius family of transformations, which in general produces a larger family of laws. Neither cited result gives the general one-way measurable-map argument in the mathematical manuscript. The checked result here assumes a Borel injection. [Picard, 1992, §3](https://www.ism.ac.jp/editsec/aism/pdf/044_1_0045.pdf#page=6) · [Kato and Jones, 2010](https://doi.org/10.1198/jasa.2009.tm08313)

## Reproduction

In the pinned Lean 4.33.1 / Mathlib environment run

```sh
lake env lean -DwarningAsError=true VonMises.lean
```

The shared research workspace uses `formal-submissions/Check-Manuscript.ps1` and its CPU-affinity script. Both printed axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
