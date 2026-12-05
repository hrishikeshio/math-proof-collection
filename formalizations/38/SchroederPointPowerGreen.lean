import SchroederMarkedGreen
import SchroederChildMoment

/-!
# Exact raw point-power expansions on fitting trees

All positive raw orders have the same outer Green kernel. The only
order-dependent term is the direct-root split contribution.
-/

noncomputable section
open scoped ENNReal

namespace SeparableSource.SchroederChildren

/-- Mean contribution of tuples split across two or more children of a
genuine direct root under the fitting-tree Boltzmann law. -/
def directPointSplitMean (r : ℕ) (x : ℤ) : ℝ≥0∞ :=
  ∑' t : CanonicalRoot true, ENNReal.ofReal (boltzmannTreeWeight (asFitting t)) *
    localPointSplitToll r true (asFitting t) x

/-- The time-zero term of the Green convolution is precisely the value of
the source at the target. -/
theorem positiveTime_add_same_site_convolution (D : ℤ → ℝ≥0∞) (x : ℤ) :
    D x + (∑' y : ℤ, positiveTimeGreenMass (y - x) * D y) =
      ∑' y : ℤ, ENNReal.ofReal (actualSkewGreen (y - x)) * D y := by
  simp_rw [← zeroStep_add_positiveTimeGreen, add_mul, ENNReal.tsum_add]
  congr 1
  rw [tsum_eq_single x]
  · simp [offsetWeight]
  · intro y hy
    simp [offsetWeight, Ne.symm (sub_ne_zero.mpr hy)]

/-- Exact nonnegative expansion of every positive raw point moment on
actual permutations. In particular it applies at orders one through four. -/
theorem meanPointPower_eq_firstMoment_add_green (r : ℕ) (hr : 0 < r) (s : Bool) (x : ℤ) :
    meanToll (pointPowerToll r) s x = boltzmannPointMass s x +
      ∑' y : ℤ, (if s then ENNReal.ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * directPointSplitMean r y := by
  apply meanToll_eq_firstMoment_add_green (pointPowerToll r) (localPointSplitToll r)
    (directPointSplitMean r) (pointPowerToll_local_identity r hr)
  intro a d
  cases a with
  | false =>
    rw [meanLocalPointSplitToll_skew r hr]
    simp
  | true =>
    rw [meanLocalPointSplitToll_eq_leaf_add_roots r hr]
    rfl

theorem summable_weightedPointPower_of_green_finite (r : ℕ) (hr : 0 < r)
    (s : Bool) (x : ℤ)
    (h : (∑' y : ℤ, (if s then ENNReal.ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * directPointSplitMean r y) ≠ ∞) :
    Summable (weightedPointPower (s := s) x 1 r) := by
  apply summable_weightedPointPower_of_mean_ne_top
  rw [meanPointPower_eq_firstMoment_add_green r hr]
  exact ENNReal.add_ne_top.mpr ⟨boltzmannPointMass_ne_top s x, h⟩

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.meanPointPower_eq_firstMoment_add_green
#print axioms SeparableSource.SchroederChildren.summable_weightedPointPower_of_green_finite
