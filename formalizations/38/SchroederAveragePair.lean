import SchroederSkewLaw
import SchroederCowanBarrier
import SchroederConcaveDrift

/-!
# Pairing the normalized skew drift

First group the actual marked root records by displacement. Then use the
symmetry of the resulting probability law to combine positive and negative
displacements in the real logarithmic drift.
-/

noncomputable section
open scoped ENNReal

namespace SeparableSource.SchroederChildren

open SchroederConcaveDrift (logPower)

private theorem raw_skew_fiber (k : ℤ) :
    rawPrefixOffset false 1 0 k =
      ∑' r : RootRecord false, criticalWeight r.sideSize * offsetWeight k r.displacement := by
  rw [rawPrefixOffset, show (1 : ℕ) = 0 + 1 by rfl, prefixMoment_skew]
  simp_rw [skewAverage, prefixMoment_zero, RootRecord.skew_childTarget_eq_add_displacement, zero_add]

/-- Group all marked skew roots by the displacement of their continuing child. -/
theorem skewAverage_eq_tsum_offset (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    skewAverage weight x = ∑' k : ℤ, rawPrefixOffset false 1 0 k * weight (x + k) := by
  let a := fun (r : RootRecord false) (k : ℤ) =>
    criticalWeight r.sideSize * offsetWeight k r.displacement
  have he (r : RootRecord false) :
      (∑' k : ℤ, a r k * weight (x + k)) =
        criticalWeight r.sideSize * weight (r.childTarget x) := by
    rw [tsum_eq_single r.displacement]
    · simp [a, offsetWeight, RootRecord.skew_childTarget_eq_add_displacement]
    · intro k hk
      simp [a, offsetWeight, Ne.symm hk]
  calc
    _ = ∑' r : RootRecord false, ∑' k : ℤ, a r k * weight (x + k) := by
      simp_rw [he]
      rfl
    _ = ∑' k : ℤ, ∑' r : RootRecord false, a r k * weight (x + k) := ENNReal.tsum_comm
    _ = _ := by simp_rw [ENNReal.tsum_mul_right, a, ← raw_skew_fiber]

def actualSkewMass (k : ℤ) : ℝ := (rawPrefixOffset false 1 0 k).toReal

theorem actualSkewMass_nonneg (k : ℤ) : 0 ≤ actualSkewMass k := ENNReal.toReal_nonneg

theorem actualSkewMass_neg (k : ℤ) : actualSkewMass (-k) = actualSkewMass k :=
  actualSkewStep_symmetric k

private theorem skew_offset_ne_top (k : ℤ) : rawPrefixOffset false 1 0 k ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (rawPrefixOffset_le_one rootRecord_weight_normalized false 1 0 k)

theorem actualSkewMass_hasSum : HasSum actualSkewMass 1 := by
  have hnorm : (∑' k, rawPrefixOffset false 1 0 k) = 1 :=
    rawPrefixOffset_normalized rootRecord_weight_normalized false 1 0
  have hfinite : (∑' k, rawPrefixOffset false 1 0 k) ≠ ∞ := hnorm ▸ ENNReal.one_ne_top
  have hs := ENNReal.summable_toReal hfinite
  have he := ENNReal.tsum_toReal_eq skew_offset_ne_top
  rw [hnorm, ENNReal.toReal_one] at he
  have ht : (∑' k, actualSkewMass k) = 1 := he.symm
  rw [← ht]
  exact hs.hasSum

private theorem logWeight_zero_nonneg (β : ℝ) (x : ℤ) : 0 ≤ logWeight β 0 x := by
  unfold logWeight
  apply add_nonneg _ le_rfl
  apply Real.rpow_nonneg _ _
  apply Real.log_nonneg
  linarith [Nat.cast_nonneg (α := ℝ) x.natAbs]

private theorem log_weighted_average (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    let f := fun k : ℤ => actualSkewMass k * logWeight β 0 (x + k)
    Summable f ∧ (skewAverage (logBarrier β 0) x).toReal = ∑' k, f k := by
  let g := fun k : ℤ => rawPrefixOffset false 1 0 k * logBarrier β 0 (x + k)
  have hsum : skewAverage (logBarrier β 0) x = ∑' k, g k := skewAverage_eq_tsum_offset _ _
  have hf : (∑' k, g k) ≠ ∞ := hsum ▸ skew_logBarrier_moment_ne_top_at hβ le_rfl x
  have hterm (k : ℤ) : (g k).toReal = actualSkewMass k * logWeight β 0 (x + k) := by
    unfold g actualSkewMass logBarrier
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (logWeight_zero_nonneg β (x + k))]
  constructor
  · simpa only [hterm] using ENNReal.summable_toReal hf
  · rw [hsum, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf)]
    simp_rw [hterm]

private def unpairedLogTerm (β : ℝ) (x k : ℤ) : ℝ :=
  actualSkewMass k * (logWeight β 0 (x + k) - logWeight β 0 x)

private theorem summable_unpairedLogTerm (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    Summable (unpairedLogTerm β x) := by
  have h := (log_weighted_average β hβ x).1.sub (actualSkewMass_hasSum.summable.mul_right (logWeight β 0 x))
  exact h.congr (fun _ => (mul_sub _ _ _).symm)

private theorem skewAverage_log_drift_eq_unpaired (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    (skewAverage (logBarrier β 0) x).toReal - logWeight β 0 x = ∑' k, unpairedLogTerm β x k := by
  rw [(log_weighted_average β hβ x).2]
  simp_rw [unpairedLogTerm, mul_sub]
  rw [(log_weighted_average β hβ x).1.tsum_sub (actualSkewMass_hasSum.summable.mul_right _),
    tsum_mul_right, actualSkewMass_hasSum.tsum_eq, one_mul]

/-- The two orientations of a positive displacement (j+1) contribute
one term to the real logarithmic drift. -/
def pairedLogTerm (β : ℝ) (x j : ℕ) : ℝ :=
  let k := (j : ℝ) + 1
  actualSkewMass ((j : ℤ) + 1) *
    (logPower β (2 + x + k) + logPower β (2 + |(x : ℝ) - k|) - 2 * logPower β (2 + x))

private theorem logWeight_eq_logPower (β : ℝ) (x : ℤ) :
    logWeight β 0 x = logPower β (2 + |(x : ℝ)|) := by
  simp only [logWeight, logPower, add_zero, Nat.cast_natAbs, Int.cast_abs]

private theorem unpairedLogTerm_pair (β : ℝ) (x j : ℕ) :
    unpairedLogTerm β (x : ℤ) ((j : ℤ) + 1) +
        unpairedLogTerm β (x : ℤ) (-((j : ℤ) + 1)) = pairedLogTerm β x j := by
  unfold unpairedLogTerm pairedLogTerm
  have hx : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
  have hpos : 0 ≤ (x : ℝ) + ((j : ℝ) + 1) := by positivity
  simp only [actualSkewMass_neg, logWeight_eq_logPower, Int.cast_add, Int.cast_neg,
    Int.cast_natCast, Int.cast_one, abs_of_nonneg hx, abs_of_nonneg hpos, sub_eq_add_neg]
  rw [← add_assoc (2 : ℝ) (x : ℝ) ((j : ℝ) + 1)]
  ring

private theorem unpairedLogTerm_pos_summable (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    Summable (fun j : ℕ => unpairedLogTerm β x ((j : ℤ) + 1)) := by
  exact (summable_unpairedLogTerm β hβ x).comp_injective (fun a b h => by omega)

private theorem unpairedLogTerm_neg_summable (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    Summable (fun j : ℕ => unpairedLogTerm β x (-((j : ℤ) + 1))) := by
  exact (summable_unpairedLogTerm β hβ x).comp_injective (fun a b h => by omega)

theorem pairedLogTerm_summable (β : ℝ) (hβ : 0 ≤ β) (x : ℕ) :
    Summable (pairedLogTerm β x) := by
  have h := (unpairedLogTerm_pos_summable β hβ x).add (unpairedLogTerm_neg_summable β hβ x)
  simpa only [unpairedLogTerm_pair] using h

theorem skewAverage_log_drift_eq_paired (β : ℝ) (hβ : 0 ≤ β) (x : ℕ) :
    (skewAverage (logBarrier β 0) (x : ℤ)).toReal - logWeight β 0 (x : ℤ) =
      ∑' j : ℕ, pairedLogTerm β x j := by
  rw [skewAverage_log_drift_eq_unpaired β hβ]
  have hnat : Summable (fun j : ℕ => unpairedLogTerm β (x : ℤ) (j : ℤ)) :=
    (summable_unpairedLogTerm β hβ x).comp_injective Nat.cast_injective
  have hneg := unpairedLogTerm_neg_summable β hβ x
  rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add]
  have hz : unpairedLogTerm β (x : ℤ) (0 : ℤ) = 0 := by simp [unpairedLogTerm]
  simp only [Nat.cast_zero, hz, zero_add, Nat.cast_add, Nat.cast_one]
  rw [← (unpairedLogTerm_pos_summable β hβ x).tsum_add hneg]
  exact tsum_congr (unpairedLogTerm_pair β x)

theorem skewAverage_log_drift_even (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    (skewAverage (logBarrier β 0) (-x)).toReal - logWeight β 0 (-x) =
      (skewAverage (logBarrier β 0) x).toReal - logWeight β 0 x := by
  rw [skewAverage_log_drift_eq_unpaired β hβ, skewAverage_log_drift_eq_unpaired β hβ]
  rw [← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro k
  change unpairedLogTerm β (-x) (-k) = unpairedLogTerm β x k
  have he : -x + -k = -(x + k) := by ring
  simp only [unpairedLogTerm, actualSkewMass_neg, he, logWeight, Int.natAbs_neg]

/-- The paired formula at any integer target depends only on its magnitude. -/
theorem skewAverage_log_drift_eq_paired_int (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    (skewAverage (logBarrier β 0) x).toReal - logWeight β 0 x =
      ∑' j : ℕ, pairedLogTerm β x.natAbs j := by
  have h := skewAverage_log_drift_eq_paired β hβ x.natAbs
  rw [Int.natCast_natAbs] at h
  by_cases hx : 0 ≤ x
  · rwa [abs_of_nonneg hx] at h
  · rw [abs_of_nonpos (le_of_not_ge hx), skewAverage_log_drift_even β hβ x] at h
    exact h

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.skewAverage_eq_tsum_offset
#print axioms SeparableSource.SchroederChildren.pairedLogTerm_summable
#print axioms SeparableSource.SchroederChildren.skewAverage_log_drift_eq_paired_int
