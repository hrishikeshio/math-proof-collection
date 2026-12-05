import SchroederFourMomentConvolution
import SchroederGreenSharp
import SchroederSplitConstants

/-! Match the sharp Green and skew-tail constants in the actual
four-moment criterion. -/

noncomputable section
open Filter
open scoped ENNReal Topology

namespace SeparableSource.SchroederChildren

def actualGreenMomentConstant : ℝ :=
  1 / (SchroederWalk.greenDenominatorSlope * Real.sqrt (2 * Real.pi))

theorem actualGreenMomentConstant_pos : 0 < actualGreenMomentConstant := by
  unfold actualGreenMomentConstant
  positivity [SchroederWalk.greenDenominatorSlope_pos]

theorem actualGreenMoment_normalization :
    2 * momentArityWeight 2 * actualGreenMomentConstant * occupationMomentConstant = 1 := by
  have hArity : 2 * momentArityWeight 2 = killingSlope := by
    unfold momentArityWeight killingSlope
    norm_num [mul_div_assoc]
  have hK : 0 < killingSlope := by
    rw [← hArity]
    exact mul_pos (by norm_num) (momentArityWeight_pos 2)
  have hSqrt : Real.sqrt (2 / Real.pi) * Real.pi = Real.sqrt (2 * Real.pi) := by
    calc
      _ = Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi ^ 2) := by rw [Real.sqrt_sq Real.pi_pos.le]
      _ = Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) / Real.pi)]
        rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  have hTail : 4 * Real.pi * SchroederSkewTail.skewTailCoefficient =
      SchroederWalk.greenDenominatorSlope * Real.sqrt (2 * Real.pi) := by
    unfold SchroederSkewTail.skewTailCoefficient SeparableSize.singularCoefficient
    change 4 * Real.pi * (Real.sqrt (2 / Real.pi) * (SchroederWalk.greenDenominatorSlope / 4)) = _
    rw [← hSqrt]
    ring
  rw [hArity]
  unfold occupationMomentConstant actualGreenMomentConstant
  rw [hTail]
  have hDen : 0 < SchroederWalk.greenDenominatorSlope * Real.sqrt (2 * Real.pi) := by
    positivity [SchroederWalk.greenDenominatorSlope_pos]
  set Z := SchroederWalk.greenDenominatorSlope * Real.sqrt (2 * Real.pi)
  calc
    _ = (killingSlope / killingSlope) * (Z / Z) := by ring
    _ = 1 := by rw [div_self hK.ne', div_self hDen.ne', one_mul]

/-- The concrete disproof from the three exact direct-root split formulas. -/
private theorem excludes_cowan_of_actual_split_identities
    (hD₂ : ∀ x, directPointSplitMean 2 x =
      ENNReal.ofReal (2 * momentArityWeight 2) * rawMean 1 x ^ 2)
    (hD₃ : ∀ x, directPointSplitMean 3 x =
      ENNReal.ofReal (6 * momentArityWeight 2) * rawMean 1 x * rawMean 2 x +
      ENNReal.ofReal (6 * momentArityWeight 3) * rawMean 1 x ^ 3)
    (hD₄ : ∀ x, directPointSplitMean 4 x =
      ENNReal.ofReal (8 * momentArityWeight 2) * rawMean 1 x * rawMean 3 x +
      ENNReal.ofReal (6 * momentArityWeight 2) * rawMean 2 x ^ 2 +
      ENNReal.ofReal (36 * momentArityWeight 3) * rawMean 1 x ^ 2 * rawMean 2 x +
      ENNReal.ofReal (24 * momentArityWeight 4) * rawMean 1 x ^ 4) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧ ¬PositiveLogLaw ∧ ¬ExactLogLaw :=
  excludes_cowan_of_split_moment_identities (momentArityWeight 2) (momentArityWeight 3)
    (momentArityWeight 4) actualGreenMomentConstant (momentArityWeight_pos 2)
    (momentArityWeight_pos 3).le (momentArityWeight_pos 4).le actualGreenMomentConstant_pos
    actualSkewGreen_neg actualSkewGreen_scale_tendsto actualGreenMoment_normalization hD₂ hD₃ hD₄

/-- For the actual uniform separable permutation, the log-scaled
fixed-point avoidance probability tends to zero. Both of Cowan's
positive logarithmic laws fail. -/
theorem cowan_diagonal_log_laws_disproved :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧ ¬PositiveLogLaw ∧ ¬ExactLogLaw :=
  excludes_cowan_of_actual_split_identities directPointSplitMean_two
    directPointSplitMean_three directPointSplitMean_four

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.cowan_diagonal_log_laws_disproved
