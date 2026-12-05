# Interior peaks in two shuffles of the same specified cycle

**Hrishikesh Huilgolkar. Partial formalization of item 16.**

For each positive length and each specified cycle σ, the theorem in item 16 says that the number of shuffles-by-cycle with a prescribed interior peak set equals half the corresponding number of ordinary shifted shuffles. Section 5 asks for analogues of Theorem 1.12 for descent statistics and specifically names the number of peaks. The exact half-count is the manuscript's answer. [Adin, Elizalde, Gessel and Roichman, §5](https://arxiv.org/html/2611.15723v1#S5)

## Prior formulas

* Gessel and Zhuang's Theorems 4.7 and 4.8 establish shuffle compatibility of the peak set and peak number and identify the respective shuffle algebras. They apply to ordinary word interleavings, giving the ordinary-shuffle side of the formula. [*Shuffle-compatible permutation statistics*, §§4.3–4.4](https://arxiv.org/abs/1706.00750)
* Gessel and Zhuang's Theorem 7.1(a,b) gives the joint peak/descent enumerator and the peak enumerator aggregated by cycle lengths. Part (b) credits Diaconis, Fulman and Holmes, Corollary 3.8. At type (3,3), the class contains the equal-input families from 231 and 312 as well as mixed pairs. Already in two variables, the fundamental function for 231 is x²y, so its identical-cycle shuffle enumerator from AEGR Lemma 4.1 is x⁴y². This illustrates why a theorem requiring a symmetric generating function for the family cannot be applied to this fixed input. [*Plethystic formulas for permutation enumeration*, §7.1](https://arxiv.org/pdf/2001.00654#page=42)
* AEGR Remark 1.5 explicitly distinguishes their shuffle-by-cycle from cyclic word interleaving. Their Lemma 4.1 gives a descent identity for precisely the fixed-input objects. It supplies the source theorem for the deduction below. [Definitions and Remark 1.5](https://arxiv.org/html/2611.15723v1#S1.SS1) · [Lemma 4.1](https://arxiv.org/html/2611.15723v1#S4.Lemmatheorem1)

## Finite deduction from the published descent identity

Write E for the even positions between 1 and 2n−1 and A for the set obtained by doubling every descent position of σ. Let v(T) be twice the exact descent-set count for the shuffle-by-cycle minus the corresponding ordinary count. The coefficient of the monomial quasisymmetric function indexed by cuts S in AEGR Lemma 4.1 is

$$\sum_{T\subseteq S}v(T)=\mathbf 1_{A\subseteq S\subseteq E}.$$

Indeed the composition indexed by S has all parts even precisely when every cut is even. Its halved composition refines the descent composition precisely when S contains A. Inverting the subset sums now gives

$$v(T)=\mathbf 1_{T\cap E=A}(-1)^{|T\setminus E|}.$$

Let j be one more than the largest element of A, using j=1 if A is empty. Toggling j reverses the sign. At j there is a preceding descent or the word boundary. At j+1 the even position is an ascent or the word boundary. Hence toggling j preserves every interior peak. Each peak-set fiber sums to zero.

The Lean file formalizes the finite inversion and cancellation. Its permutation application takes the finite coefficient form of AEGR Lemma 4.1 as an explicit hypothesis. A proof of that published ingredient inside Lean is required for an unconditional kernel proof on permutations.

From a Mathlib project with the repository's pinned toolchain, run
`lake env lean /path/to/CycleShufflePeaks.lean`. In the research workspace,
run from the workspace root in PowerShell.

```powershell
. ./Limit-ResearchCpu.ps1
./formal-submissions/Check-Manuscript.ps1 formal-submissions/item-16/CycleShufflePeaks.lean
```
