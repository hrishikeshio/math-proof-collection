import SchroederDirectSource

/-! Exact second, third, and fourth direct-root split coefficients. -/

noncomputable section
open scoped ENNReal

namespace SeparableSource.SchroederChildren

/-- Summed Boltzmann weight for selecting a fixed number of children. -/
def momentArityWeight (m : ℕ) : ℝ :=
  SchroederAtoms.criticalMass ^ (m - 1) / (1 - SchroederAtoms.criticalMass) ^ (m + 1)

theorem momentArityWeight_pos (m : ℕ) : 0 < momentArityWeight m := by
  have hM : 0 < SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hGap : 0 < 1 - SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  unfold momentArityWeight
  positivity

private abbrev childMoment (r : ℕ) (x : ℤ) : ℝ≥0∞ :=
  meanToll (pointPowerToll r) false x

private def splitEvaluation (r : ℕ) (x : ℤ) : ℝ≥0∞ :=
  evalTerms (directTerms r) (fun rs =>
    ENNReal.ofReal (momentArityWeight rs.length) * (rs.map (fun j => childMoment j x)).prod)

private theorem pick_order_moments (r : ℕ) (x : ℤ) :
    evalTerms (directTerms r) (fun rs =>
      ENNReal.ofReal (SchroederAtoms.criticalMass ^ (rs.length - 1) /
        (1 - SchroederAtoms.criticalMass) ^ (rs.length + 1)) *
      orderMoments actualChildWeight (actualChildHits x) rs) = splitEvaluation r x := rfl

private theorem splitEvaluation_two (x : ℤ) :
    splitEvaluation 2 x =
      ENNReal.ofReal (2 * momentArityWeight 2) * childMoment 1 x ^ 2 := by
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [splitEvaluation, directTerms, evalTerms]
  ring

private theorem splitEvaluation_three (x : ℤ) :
    splitEvaluation 3 x =
      ENNReal.ofReal (6 * momentArityWeight 2) * childMoment 1 x * childMoment 2 x +
      ENNReal.ofReal (6 * momentArityWeight 3) * childMoment 1 x ^ 3 := by
  simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num [splitEvaluation, directTerms, evalTerms]
  ring

private theorem splitEvaluation_four (x : ℤ) :
    splitEvaluation 4 x =
      ENNReal.ofReal (8 * momentArityWeight 2) * childMoment 1 x * childMoment 3 x +
      ENNReal.ofReal (6 * momentArityWeight 2) * childMoment 2 x ^ 2 +
      ENNReal.ofReal (36 * momentArityWeight 3) * childMoment 1 x ^ 2 * childMoment 2 x +
      ENNReal.ofReal (24 * momentArityWeight 4) * childMoment 1 x ^ 4 := by
  simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 24)]
  norm_num [splitEvaluation, directTerms, evalTerms]
  ring

private theorem directPointSplitMean_eq_evaluation
    {r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 4) (x : ℤ) :
    directPointSplitMean r x = splitEvaluation r x :=
  (directPointSplitMean_eq_terms hr hr' x).trans (pick_order_moments r x)

theorem directPointSplitMean_two (x : ℤ) :
    directPointSplitMean 2 x = ENNReal.ofReal (2 * momentArityWeight 2) * childMoment 1 x ^ 2 :=
  (directPointSplitMean_eq_evaluation (r := 2) (by decide) (by decide) x).trans (splitEvaluation_two x)

theorem directPointSplitMean_three (x : ℤ) :
    directPointSplitMean 3 x =
      ENNReal.ofReal (6 * momentArityWeight 2) * childMoment 1 x * childMoment 2 x +
      ENNReal.ofReal (6 * momentArityWeight 3) * childMoment 1 x ^ 3 :=
  (directPointSplitMean_eq_evaluation (r := 3) (by decide) (by decide) x).trans (splitEvaluation_three x)

theorem directPointSplitMean_four (x : ℤ) :
    directPointSplitMean 4 x =
      ENNReal.ofReal (8 * momentArityWeight 2) * childMoment 1 x * childMoment 3 x +
      ENNReal.ofReal (6 * momentArityWeight 2) * childMoment 2 x ^ 2 +
      ENNReal.ofReal (36 * momentArityWeight 3) * childMoment 1 x ^ 2 * childMoment 2 x +
      ENNReal.ofReal (24 * momentArityWeight 4) * childMoment 1 x ^ 4 :=
  (directPointSplitMean_eq_evaluation (r := 4) (by decide) (by decide) x).trans (splitEvaluation_four x)

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.directPointSplitMean_two
#print axioms SeparableSource.SchroederChildren.directPointSplitMean_three
#print axioms SeparableSource.SchroederChildren.directPointSplitMean_four
