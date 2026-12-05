import SchroederBarrierEndpoint
import SchroederPrefixFourier

/-! The actual one-step log-power moment follows from the verified one-third
size moment. The disproof transfer then requires only the concrete
superharmonic inequality for a log-power barrier. -/

noncomputable section
open Filter
open scoped ENNReal Topology

namespace SeparableSource.SchroederChildren

private theorem logPower_le_thirdPower {β constant : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ constant) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      (Real.log (2 + (n : ℝ))) ^ β + constant ≤ B + (n : ℝ) ^ (1 / 3 : ℝ) := by
  have ht := (isLittleO_log_rpow_rpow_atTop β (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
  obtain ⟨X, hX⟩ := (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).exists_forall_of_atTop
  let Y := max X 2
  have hY : (2 : ℝ) ≤ Y := le_max_right _ _
  let B := (Real.log Y) ^ β + (2 : ℝ) ^ (1 / 3 : ℝ) + constant
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg (add_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
      (Real.rpow_nonneg (by norm_num) _)) hC
  refine ⟨B, hB, fun n => ?_⟩
  by_cases hn : Y ≤ 2 + (n : ℝ)
  · have hrate := hX (2 + (n : ℝ)) ((le_max_left X 2).trans hn)
    have hlt := (div_lt_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).1 hrate
    have hsub := Real.rpow_add_le_add_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) ≤ 1)
    dsimp [B]
    linarith [Real.rpow_nonneg (Real.log_nonneg (show 1 ≤ Y by linarith)) β]
  · have hlog := Real.log_le_log (show (0 : ℝ) < 2 + n by positivity) (not_le.mp hn).le
    have hle := Real.rpow_le_rpow (Real.log_nonneg (show 1 ≤ (2 : ℝ) + n by linarith)) hlog hβ
    dsimp [B]
    linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (1 / 3 : ℝ),
      Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 3 : ℝ)]

theorem skew_logBarrier_moment_ne_top_at {β constant : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ constant)
    (x : ℤ) : skewAverage (logBarrier β constant) x ≠ ∞ := by
  obtain ⟨B, hB, hlog⟩ := logPower_le_thirdPower hβ hC
  let B' := B + (x.natAbs : ℝ) ^ (1 / 3 : ℝ)
  have hB' : 0 ≤ B' := add_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let moment := ∑' r : RootRecord false, criticalWeight r.sideSize * thirdPower r.sideSize
  have hfinite : ENNReal.ofReal B' + moment ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, root_record_moment_ne_top false⟩
  refine ne_top_of_le_ne_top hfinite ?_
  unfold skewAverage
  calc
    _ ≤ ∑' r : RootRecord false, criticalWeight r.sideSize * (ENNReal.ofReal B' + thirdPower r.sideSize) := by
      refine ENNReal.tsum_le_tsum fun r => ?_
      gcongr
      rw [logBarrier, thirdPower, ← ENNReal.ofReal_add hB' (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      unfold logWeight
      refine (hlog (r.childTarget x).natAbs).trans ?_
      have hsize := r.abs_childTarget_le x
      simp only [← Int.natCast_natAbs] at hsize
      have hs : ((r.childTarget x).natAbs : ℝ) ≤ (x.natAbs : ℝ) + (r.sideSize : ℝ) := by
        exact_mod_cast (show (r.childTarget x).natAbs ≤ x.natAbs + r.sideSize by exact_mod_cast hsize)
      have hle := Real.rpow_le_rpow (by positivity) hs (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      have hadd := Real.rpow_add_le_add_rpow (Nat.cast_nonneg x.natAbs : (0 : ℝ) ≤ x.natAbs)
        (Nat.cast_nonneg r.sideSize : (0 : ℝ) ≤ r.sideSize) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 / 3 : ℝ) ≤ 1)
      dsimp only [B']
      linarith
    _ = _ := by
      have hroot : (∑' r : RootRecord false, criticalWeight r.sideSize) = 1 :=
        rootRecord_weight_normalized false
      simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, hroot, one_mul, moment]

theorem skew_logBarrier_moment_ne_top {β constant : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ constant) :
    skewAverage (logBarrier β constant) 0 ≠ ∞ :=
  skew_logBarrier_moment_ne_top_at hβ hC 0

/-- The exact permutation conclusion uses the actual cutoff records, the
actual normalized offset law and the checked finite signed counts. -/
theorem excludes_cowan_of_actual_logBarrier {β constant : ℝ} (hβ : 1 < β) (hC : 0 ≤ constant)
    (hsuper : ∀ x, directFactor true x * skewAverage (logBarrier β constant) x ≤ logBarrier β constant x) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw :=
  excludes_cowan_of_logBarrier hβ hC hsuper (skew_logBarrier_moment_ne_top (by linarith) hC)
    rawPrefixOffset_characteristic

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.skew_logBarrier_moment_ne_top
#print axioms SeparableSource.SchroederChildren.excludes_cowan_of_actual_logBarrier
