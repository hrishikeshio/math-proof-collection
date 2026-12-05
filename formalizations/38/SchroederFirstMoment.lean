import SchroederPointedTree
import SchroederGreenFourier
import SchroederAveragePair

/-!
# The first point moment of an actual Boltzmann tree

The finite marked-spine equivalence gives a nonnegative sum over all
depths. Direct levels preserve the target, and successive pairs of depths
have identical offset probabilities. This gives the exact Green sum.
-/

noncomputable section
open scoped Classical ENNReal

namespace SeparableSource.SchroederChildren

open SchroederAtoms (radius criticalMass)

/-- The normalized Boltzmann weight of the leaf. -/
def pointLeafProbability : ℝ := radius / criticalMass

private theorem pointLeafProbability_nonneg : 0 ≤ pointLeafProbability := by
  have hs : 0 < criticalMass := by
    unfold criticalMass
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact div_nonneg SeparableSize.radius_bounds.1.le hs.le

private def pointedTreesByTree (s : Bool) :
    (Σ t : FittingTree s, Fin t.1.1) ≃ PointedFittingTree s where
  toFun p := ⟨(p.1, p.2.1), p.2.2⟩
  invFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  left_inv := by rintro ⟨t, i⟩; rfl
  right_inv := by rintro ⟨⟨t, i⟩, hi⟩; rfl

/-- The nonnegative first moment prior to proving its finiteness. -/
def boltzmannPointMass (s : Bool) (x : ℤ) : ℝ≥0∞ :=
  ∑' t : FittingTree s, ENNReal.ofReal (boltzmannTreeWeight t) *
    (diagonalPointCount t.1.2.toPerm x : ℝ≥0∞)

private def markedPointContribution {s : Bool} (x : ℤ) (p : PointedFittingTree s) : ℝ≥0∞ :=
  if p.displacement = x then ENNReal.ofReal (boltzmannTreeWeight p.1.1) else 0

private theorem pointedFiberContribution (s : Bool) (x : ℤ) (t : FittingTree s) :
    (∑' i : Fin t.1.1, markedPointContribution x (pointedTreesByTree s ⟨t, i⟩)) =
      ENNReal.ofReal (boltzmannTreeWeight t) * (diagonalPointCount t.1.2.toPerm x : ℝ≥0∞) := by
  let P := fun i : Fin t.1.1 => (t.1.2.toPerm i : ℤ) - (i : ℤ) = x
  let w := ENNReal.ofReal (boltzmannTreeWeight t)
  change (∑' i : Fin t.1.1, if P i then w else 0) = w * (Nat.card {i // P i} : ℝ≥0∞)
  rw [tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

private theorem boltzmannPointMass_eq_marked (s : Bool) (x : ℤ) :
    boltzmannPointMass s x = ∑' p : PointedFittingTree s, markedPointContribution x p := by
  rw [← (pointedTreesByTree s).tsum_eq, ENNReal.tsum_sigma']
  simp only [pointedFiberContribution, boltzmannPointMass]

private theorem pointedTree_weight {s : Bool} (r : SpineRecord s) :
    ENNReal.ofReal (boltzmannTreeWeight (pointedFittingTreeEquiv s r).1.1) =
      ENNReal.ofReal pointLeafProbability * criticalWeight r.sideSize := by
  have hr : 0 ≤ radius := SeparableSize.radius_bounds.1.le
  rw [boltzmannTreeWeight, pointedFittingTreeEquiv_size, pow_add, pow_one, mul_comm radius,
    mul_div_assoc, mul_comm (radius ^ r.sideSize), ← pointLeafProbability,
    ENNReal.ofReal_mul pointLeafProbability_nonneg, ENNReal.ofReal_pow hr]
  rfl

private theorem markedPointContribution_spine {s : Bool} (x : ℤ) (r : SpineRecord s) :
    markedPointContribution x (pointedFittingTreeEquiv s r) =
      ENNReal.ofReal pointLeafProbability * (if r.bottomTarget x = 0 then criticalWeight r.sideSize else 0) := by
  have h : (pointedFittingTreeEquiv s r).displacement = x ↔ r.bottomTarget x = 0 := by
    rw [pointedFittingTreeEquiv_bottomTarget, sub_eq_zero, eq_comm]
  unfold markedPointContribution
  rw [pointedTree_weight]
  simp only [h]
  split_ifs <;> simp

theorem boltzmannPointMass_eq_depths (s : Bool) (x : ℤ) :
    boltzmannPointMass s x =
      ENNReal.ofReal pointLeafProbability * ∑' h : ℕ, rawPrefixOffset s h x 0 := by
  rw [boltzmannPointMass_eq_marked, ← (pointedFittingTreeEquiv s).tsum_eq]
  simp_rw [markedPointContribution_spine, ENNReal.tsum_mul_left]
  let e := Equiv.sigmaFiberEquiv (SpineRecord.depth (positive := s))
  rw [← e.tsum_eq, ENNReal.tsum_sigma']
  congr 1
  apply tsum_congr
  intro h
  change (∑' r : Layer s h, if r.1.bottomTarget x = 0 then criticalWeight r.1.sideSize else 0) =
    rawPrefixOffset s h x 0
  unfold rawPrefixOffset prefixMoment
  apply tsum_congr
  intro r
  by_cases h : r.1.bottomTarget x = 0 <;> simp [h, offsetWeight]

private theorem directFactor_unkilled (x : ℤ) : directFactor false x = 1 := by
  simp only [directFactor, Bool.false_eq_true, false_implies, if_true]
  exact rootRecord_weight_normalized true

theorem prefixMoment_direct_unkilled (h : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment false true (h + 1) weight x = prefixMoment false false h weight x := by
  rw [prefixMoment_direct, directFactor_unkilled, one_mul]

theorem prefixMoment_even_odd (H : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment false true (2 * H) weight x = prefixMoment false true (2 * H + 1) weight x := by
  induction H generalizing x with
  | zero =>
    simp only [mul_zero, zero_add]
    rw [show (1 : ℕ) = 0 + 1 by rfl, prefixMoment_direct_unkilled,
      prefixMoment_zero, prefixMoment_zero]
  | succ H ih =>
    rw [show 2 * (H + 1) = (2 * H + 1) + 1 by omega,
      prefixMoment_direct_unkilled, prefixMoment_direct_unkilled, prefixMoment_skew, prefixMoment_skew]
    exact congrArg (fun f => skewAverage f x) (funext ih)

private theorem pointMoment_bottomTarget_add {s : Bool} (r : SpineRecord s) (x y : ℤ) :
    r.bottomTarget (x + y) = x + r.bottomTarget y := by
  rw [pointedFittingTreeEquiv_bottomTarget, pointedFittingTreeEquiv_bottomTarget]
  ring

theorem rawPrefixOffset_from_zero (s : Bool) (h : ℕ) (x y : ℤ) :
    rawPrefixOffset s h x y = rawPrefixOffset s h 0 (y - x) := by
  unfold rawPrefixOffset prefixMoment
  apply tsum_congr
  intro r
  have he : r.1.bottomTarget x = x + r.1.bottomTarget 0 := by
    simpa only [add_zero] using pointMoment_bottomTarget_add r.1 x 0
  have h : x + r.1.bottomTarget 0 = y ↔ r.1.bottomTarget 0 = y - x := by omega
  simp only [he, offsetWeight, h, Bool.false_eq_true, false_implies, if_true]

private theorem rawPrefixOffset_ne_top (s : Bool) (h : ℕ) (x y : ℤ) :
    rawPrefixOffset s h x y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (rawPrefixOffset_le_one rootRecord_weight_normalized s h x y)

private theorem rawSkew_symmetric (k : ℤ) :
    rawPrefixOffset false 1 0 (-k) = rawPrefixOffset false 1 0 k :=
  (ENNReal.toReal_eq_toReal_iff' (rawPrefixOffset_ne_top _ _ _ _) (rawPrefixOffset_ne_top _ _ _ _)).1
    (actualSkewStep_symmetric k)

private theorem prefixMoment_reflect (s : Bool) (h : ℕ) (w : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment false s h (fun y => w (-y)) (-x) = prefixMoment false s h w x := by
  induction h generalizing s x with
  | zero => simp [prefixMoment_zero]
  | succ h ih =>
    cases s with
    | true =>
      rw [prefixMoment_direct_unkilled, prefixMoment_direct_unkilled]
      exact ih false x
    | false =>
      rw [prefixMoment_skew, prefixMoment_skew, skewAverage_eq_tsum_offset,
        skewAverage_eq_tsum_offset, ← (Equiv.neg ℤ).tsum_eq]
      apply tsum_congr
      intro k
      change rawPrefixOffset false 1 0 (-k) *
        prefixMoment false true h (fun y => w (-y)) (-x + -k) =
        rawPrefixOffset false 1 0 k * prefixMoment false true h w (x + k)
      rw [rawSkew_symmetric, show -x + -k = -(x + k) by ring, ih true (x + k)]

private theorem rawPrefixOffset_zero_symmetric (s : Bool) (h : ℕ) (k : ℤ) :
    rawPrefixOffset s h 0 (-k) = rawPrefixOffset s h 0 k := by
  have hw : offsetWeight (-k) = fun y => offsetWeight k (-y) := by
    funext y
    unfold offsetWeight
    have he : y = -k ↔ -y = k := by omega
    simp only [he]
  simpa only [rawPrefixOffset, hw, neg_zero] using prefixMoment_reflect s h (offsetWeight k) 0

theorem rawOdd_tsum_eq_green (x : ℤ) :
    (∑' H : ℕ, rawPrefixOffset true (2 * H + 1) 0 x) = ENNReal.ofReal (actualSkewGreen x) := by
  unfold actualSkewGreen
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) (actualSkewGreen_summable x)]
  exact tsum_congr (fun H => (ENNReal.ofReal_toReal (rawPrefixOffset_ne_top _ _ _ _)).symm)

private theorem rawDepth_tsum_direct (x : ℤ) :
    (∑' h : ℕ, rawPrefixOffset true h x 0) = 2 * ENNReal.ofReal (actualSkewGreen x) := by
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
  have he (H : ℕ) : rawPrefixOffset true (2 * H) x 0 = rawPrefixOffset true (2 * H + 1) x 0 :=
    prefixMoment_even_odd H (offsetWeight 0) x
  simp_rw [he, rawPrefixOffset_from_zero true (2 * _ + 1) x 0, zero_sub,
    rawPrefixOffset_zero_symmetric, rawOdd_tsum_eq_green, two_mul]

private theorem rawDepth_tsum_skew (x : ℤ) :
    offsetWeight 0 x + (∑' h : ℕ, rawPrefixOffset false h x 0) =
      2 * ENNReal.ofReal (actualSkewGreen x) := by
  rw [← rawDepth_tsum_direct]
  have he (h : ℕ) : rawPrefixOffset true (h + 1) x 0 = rawPrefixOffset false h x 0 :=
    prefixMoment_direct_unkilled h (offsetWeight 0) x
  have hz : rawPrefixOffset true 0 x 0 = offsetWeight 0 x :=
    prefixMoment_zero false true (offsetWeight 0) x
  rw [tsum_eq_zero_add' (f := fun h : ℕ => rawPrefixOffset true h x 0) ENNReal.summable, hz]
  simp_rw [he]

theorem boltzmannPointMass_ne_top (s : Bool) (x : ℤ) :
    boltzmannPointMass s x ≠ ∞ := by
  rw [boltzmannPointMass_eq_depths]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  have hf : 2 * ENNReal.ofReal (actualSkewGreen x) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  cases s with
  | true => rwa [rawDepth_tsum_direct]
  | false =>
    apply ne_top_of_le_ne_top hf
    rw [← rawDepth_tsum_skew]
    exact le_add_self

private theorem boltzmannPointMass_toReal (s : Bool) (x : ℤ) :
    (boltzmannPointMass s x).toReal = boltzmannPointMoment s x 1 1 := by
  unfold boltzmannPointMass boltzmannPointMoment
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (boltzmannTreeWeight_nonneg _),
    ENNReal.toReal_natCast, weightedPointPower, normalizedPointCount, div_one, pow_one]

theorem summable_weightedPointPower_one (s : Bool) (x : ℤ) :
    Summable (weightedPointPower (s := s) x 1 1) := by
  have h := ENNReal.summable_toReal (boltzmannPointMass_ne_top s x)
  apply h.congr
  intro t
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (boltzmannTreeWeight_nonneg _), ENNReal.toReal_natCast,
    weightedPointPower, normalizedPointCount, div_one, pow_one]

private theorem actualSkewGreen_nonneg' (x : ℤ) : 0 ≤ actualSkewGreen x :=
  tsum_nonneg fun _ => ENNReal.toReal_nonneg

/-- Exact first moment for the actual critical direct-fitting tree. -/
theorem boltzmannPointMoment_one_direct (x : ℤ) :
    boltzmannPointMoment true x 1 1 = 2 * pointLeafProbability * actualSkewGreen x := by
  rw [← boltzmannPointMass_toReal, boltzmannPointMass_eq_depths,
    rawDepth_tsum_direct, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal pointLeafProbability_nonneg,
    ENNReal.toReal_ofReal (actualSkewGreen_nonneg' x), ENNReal.toReal_ofNat]
  ring

/-- A skew-fitting root lacks the extra depth-zero direct layer. -/
theorem boltzmannPointMoment_one_skew (x : ℤ) :
    boltzmannPointMoment false x 1 1 =
      2 * pointLeafProbability * actualSkewGreen x - pointLeafProbability * (if x = 0 then 1 else 0) := by
  let a : ℝ≥0∞ := ∑' h : ℕ, rawPrefixOffset false h x 0
  have ha : a ≠ ∞ := by
    have hf : 2 * ENNReal.ofReal (actualSkewGreen x) ≠ ∞ :=
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    apply ne_top_of_le_ne_top hf
    rw [← rawDepth_tsum_skew]
    exact le_add_self
  have hd : offsetWeight 0 x ≠ ∞ := by unfold offsetWeight; split_ifs <;> simp
  have h := congrArg ENNReal.toReal (rawDepth_tsum_skew x)
  rw [ENNReal.toReal_add hd ha, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (actualSkewGreen_nonneg' x)] at h
  have hz : (offsetWeight 0 x).toReal = if x = 0 then 1 else 0 := by
    by_cases hx : x = 0 <;> simp [offsetWeight, hx]
  rw [hz] at h
  rw [← boltzmannPointMass_toReal, boltzmannPointMass_eq_depths,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal pointLeafProbability_nonneg]
  linear_combination pointLeafProbability * h

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.summable_weightedPointPower_one
#print axioms SeparableSource.SchroederChildren.boltzmannPointMoment_one_direct
#print axioms SeparableSource.SchroederChildren.boltzmannPointMoment_one_skew
