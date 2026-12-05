import SchroederMarkedAncestor

/-!
# The direct-ancestor Green expansion

Only depths with a direct terminal sign contribute a split-tuple toll.
Counting the parity of the actual marked path identifies the sum through
those depths with the Green kernel, or with its positive-time part.
-/

noncomputable section
open scoped Classical ENNReal

namespace SeparableSource.SchroederChildren

private theorem SpineRecord.bottomSign_of_depth {s : Bool} (r : SpineRecord s) :
    r.bottomSign = if r.depth % 2 = 0 then s else !s := by
  induction r with
  | stop s => simp [SpineRecord.bottomSign, SpineRecord.depth]
  | @step s root tail ih =>
    change tail.bottomSign = if (tail.depth + 1) % 2 = 0 then s else !s
    rw [ih]
    by_cases h : tail.depth % 2 = 0
    · have h' : (tail.depth + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (tail.depth + 1) % 2 = 0 := by omega
      simp [h, h']

private theorem terminal_even (s : Bool) (h : ℕ) (r : Layer s (2 * h)) :
    r.1.bottomSign = s := by
  rw [SpineRecord.bottomSign_of_depth, r.2, if_pos (by omega)]

private theorem terminal_odd (s : Bool) (h : ℕ) (r : Layer s (2 * h + 1)) :
    r.1.bottomSign = !s := by
  rw [SpineRecord.bottomSign_of_depth, r.2, if_neg (by omega)]

private theorem rawOffset_eq_indicator (s : Bool) (h : ℕ) (x y : ℤ) :
    rawPrefixOffset s h x y =
      ∑' r : Layer s h, criticalWeight r.1.sideSize * offsetWeight y (r.1.bottomTarget x) := by
  unfold rawPrefixOffset prefixMoment
  simp only [Bool.false_eq_true, false_implies, if_true]

private theorem layer_endpoint_weight (s : Bool) (h : ℕ) (x : ℤ) (w : ℤ → ℝ≥0∞) :
    (∑' r : Layer s h, criticalWeight r.1.sideSize * w (r.1.bottomTarget x)) =
      ∑' y : ℤ, rawPrefixOffset s h x y * w y := by
  let f := fun (r : Layer s h) (y : ℤ) =>
    (criticalWeight r.1.sideSize * offsetWeight y (r.1.bottomTarget x)) * w y
  have he (r : Layer s h) : (∑' y, f r y) = criticalWeight r.1.sideSize * w (r.1.bottomTarget x) := by
    rw [tsum_eq_single (r.1.bottomTarget x)]
    · simp [f, offsetWeight]
    · intro y hy
      simp [f, offsetWeight, Ne.symm hy]
  calc
    _ = ∑' r : Layer s h, ∑' y : ℤ, f r y := by simp_rw [he]
    _ = ∑' y : ℤ, ∑' r : Layer s h, f r y := ENNReal.tsum_comm
    _ = _ := by simp_rw [f, ENNReal.tsum_mul_right, ← rawOffset_eq_indicator]

private theorem rawOffset_even (H : ℕ) (x y : ℤ) :
    rawPrefixOffset true (2 * H) x y = rawPrefixOffset true (2 * H + 1) x y :=
  prefixMoment_even_odd H (offsetWeight y) x

private theorem rawOffset_skew_odd (H : ℕ) (x y : ℤ) :
    rawPrefixOffset false (2 * H + 1) x y = rawPrefixOffset true (2 * (H + 1) + 1) x y := by
  have h : rawPrefixOffset true ((2 * H + 1) + 1) x y = rawPrefixOffset false (2 * H + 1) x y :=
    prefixMoment_direct_unkilled (2 * H + 1) (offsetWeight y) x
  rw [show 2 * H + 1 + 1 = 2 * (H + 1) by omega, rawOffset_even] at h
  exact h.symm

/-- The Green sum after removing the time-zero contribution. -/
def positiveTimeGreenMass (x : ℤ) : ℝ≥0∞ :=
  ∑' H : ℕ, rawPrefixOffset true (2 * (H + 1) + 1) 0 x

theorem zeroStep_add_positiveTimeGreen (x : ℤ) :
    offsetWeight x 0 + positiveTimeGreenMass x = ENNReal.ofReal (actualSkewGreen x) := by
  rw [← rawOdd_tsum_eq_green, tsum_eq_zero_add'
    (f := fun H : ℕ => rawPrefixOffset true (2 * H + 1) 0 x) ENNReal.summable]
  unfold positiveTimeGreenMass
  congr 1
  change offsetWeight x 0 = rawPrefixOffset true 1 0 x
  unfold rawPrefixOffset
  rw [show (1 : ℕ) = 0 + 1 by rfl, prefixMoment_direct_unkilled, prefixMoment_zero]

/-- All finite paths ending at a direct root contribute the Green
convolution. At a skew-fitting start the time-zero term is absent. -/
theorem sum_direct_ancestor_paths (D : ℤ → ℝ≥0∞) (s : Bool) (x : ℤ) :
    (∑' h : ℕ, ∑' r : Layer s h, criticalWeight r.1.sideSize *
      (if r.1.bottomSign then D (r.1.bottomTarget x) else 0)) =
      ∑' y : ℤ, (if s then ENNReal.ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * D y := by
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  cases s with
  | true =>
    simp_rw [terminal_even, terminal_odd, Bool.not_true, if_true, Bool.false_eq_true, if_false,
      mul_zero, tsum_zero, add_zero, layer_endpoint_weight, rawOffset_even,
      rawPrefixOffset_from_zero true _ x]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, rawOdd_tsum_eq_green]
  | false =>
    simp_rw [terminal_even, terminal_odd, Bool.not_false, if_true, Bool.false_eq_true, if_false,
      mul_zero, tsum_zero, zero_add, layer_endpoint_weight, rawOffset_skew_odd,
      rawPrefixOffset_from_zero true _ x]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, positiveTimeGreenMass]

/-- The exact first moment plus the direct-ancestor convolution for any
nonnegative tree quantity with the specified local split contribution. -/
theorem meanToll_eq_firstMoment_add_green (Q T : PointToll) (D : ℤ → ℝ≥0∞)
    (hlocal : ∀ s t x, Q s t x = T s t x + childToll Q s t x)
    (hmean : ∀ s x, meanToll T s x = ENNReal.ofReal pointLeafProbability * offsetWeight 0 x +
      (if s then D x else 0)) (s : Bool) (x : ℤ) :
    meanToll Q s x = boltzmannPointMass s x +
      ∑' y : ℤ, (if s then ENNReal.ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * D y := by
  rw [meanToll_eq_marked_ancestor Q T hlocal]
  simp_rw [hmean, mul_add, ENNReal.tsum_add]
  rw [sum_direct_ancestor_paths]
  congr 1
  rw [boltzmannPointMass_eq_depths]
  have hleaf (h : ℕ) :
      (∑' r : Layer s h, criticalWeight r.1.sideSize *
        (ENNReal.ofReal pointLeafProbability * offsetWeight 0 (r.1.bottomTarget x))) =
      ENNReal.ofReal pointLeafProbability * rawPrefixOffset s h x 0 := by
    simp_rw [mul_left_comm (criticalWeight _), ENNReal.tsum_mul_left, ← rawOffset_eq_indicator]
  simp_rw [hleaf, ENNReal.tsum_mul_left]

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.sum_direct_ancestor_paths
#print axioms SeparableSource.SchroederChildren.meanToll_eq_firstMoment_add_green
