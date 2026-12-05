import SchroederThreeHalves
import SchroederPrefixLaw

/-! This endpoint uses the checked cutoff and concrete finite counts. The
remaining inputs concern the logarithmic barrier and the Fourier identity of
the actual unkilled prefix offset law. -/

noncomputable section
open Filter
open scoped BigOperators Classical ENNReal Topology

namespace SeparableSource.SchroederChildren

theorem excludes_cowan_of_logBarrier {β constant : ℝ} (hβ : 1 < β) (hC : 0 ≤ constant)
    (hsuper : ∀ x, directFactor true x * skewAverage (logBarrier β constant) x ≤ logBarrier β constant x)
    (hfirst : skewAverage (logBarrier β constant) 0 ≠ ∞)
    (hchar : ∀ (positive : Bool) (H : ℕ) (t : ℝ), HasSum (fun y : ℤ =>
      ((rawPrefixOffset positive (2 * H + 1) 0 y).toReal : ℂ) * SchroederAtoms.mode y t)
        (SchroederWalk.stepCharacteristic t ^ prefixSkewSteps positive H)) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  let M := logWeight β constant 0 + (skewAverage (logBarrier β constant) 0).toReal
  have hM : 0 ≤ M := by
    exact add_nonneg (add_nonneg (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _) hC)
      ENNReal.toReal_nonneg
  let C := (1572864 : ℝ) + M * (4 : ℝ) ^ β
  have hC' : 0 ≤ C := by dsimp [C]; positivity
  apply excludes_cowan_of_critical_cutoff_survival hβ hC'
  have hrlog := (isLittleO_log_rpow_rpow_atTop β (by norm_num : (0 : ℝ) < 1 / 4))
    |>.tendsto_div_nhds_zero |>.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hevent := hrlog.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hevent] with n hn hsmall
  intro positive
  let H := Nat.floor ((n : ℝ) ^ (1 / 4 : ℝ))
  let k := prefixSkewSteps positive H
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpowOne : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hnreal (by norm_num)
  have hH : 0 < H := Nat.le_floor (by simpa only [Nat.cast_one] using hpowOne)
  have hHk : H ≤ k := by cases positive <;> simp [k, prefixSkewSteps]
  have hk : 0 < k := hH.trans_le hHk
  have hHreal : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHkreal : (H : ℝ) ≤ k := by exact_mod_cast hHk
  have hradius : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hfloor : (n : ℝ) ^ (1 / 4 : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsmall' : (Real.log (n : ℝ)) ^ β ≤ 2 * (k : ℝ) := by
    have hmul := (div_lt_iff₀ hradius).1 hsmall
    linarith
  have hcard := actual_prefix_survival_of_logBarrier hH rootRecord_weight_normalized
    (criticalCutoffRecords positive n) (fun r hr => ((mem_criticalCutoffRecords positive n r).1 hr).1)
    (by linarith) hC hsuper hfirst (hchar positive H)
  have hden : 0 < (Real.log (n : ℝ)) ^ β := Real.rpow_pos_of_pos hlogn _
  have hfirstTerm : (786432 : ℝ) / k ≤ 1572864 / (Real.log (n : ℝ)) ^ β := by
    apply (div_le_div_iff₀ (by positivity) hden).2
    linarith
  have hlog : Real.log (n : ℝ) / 4 ≤ Real.log (2 + (k : ℝ)) := by
    calc
      _ = Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) := by rw [Real.log_rpow (by positivity)]; ring
      _ ≤ _ := Real.log_le_log hradius (by linarith)
  have hpow := Real.rpow_le_rpow (div_nonneg hlogn.le (by norm_num : (0 : ℝ) ≤ 4)) hlog
    (show (0 : ℝ) ≤ β by linarith)
  have hsecondTerm : M / (Real.log (2 + (k : ℝ))) ^ β ≤
      M * (4 : ℝ) ^ β / (Real.log (n : ℝ)) ^ β := by
    calc
      _ ≤ M / (Real.log (n : ℝ) / 4) ^ β :=
        div_le_div_of_nonneg_left hM (Real.rpow_pos_of_pos (by positivity) _) hpow
      _ = _ := by rw [Real.div_rpow hlogn.le (by norm_num), div_div_eq_mul_div]
  calc
    _ ≤ 786432 / (k : ℝ) + M / (Real.log (2 + (k : ℝ))) ^ β := hcard
    _ ≤ _ := add_le_add hfirstTerm hsecondTerm
    _ = C * (Real.log (n : ℝ)) ^ (-β) := by
      dsimp only [C]
      rw [Real.rpow_neg hlogn.le, ← div_eq_mul_inv, add_div]

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.excludes_cowan_of_logBarrier
