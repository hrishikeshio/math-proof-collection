import SchroederCriticalConvolution
import SchroederPointPowerGreen
import SchroederMomentScaling

/-! Transport the critical convolution to the actual finite-permutation
point moments. The two possible root signs differ by one time-zero
Green atom, which has no effect on the large-displacement equivalent. -/

noncomputable section
open Filter
open scoped ENNReal Topology

namespace SeparableSource.SchroederChildren

theorem meanPointPower_one (s : Bool) (x : ℤ) :
    meanToll (pointPowerToll 1) s x = boltzmannPointMass s x := by
  simp [meanToll, pointPowerToll, boltzmannPointMass]

private theorem green_nonneg (x : ℤ) : 0 ≤ actualSkewGreen x :=
  tsum_nonneg fun _ => ENNReal.toReal_nonneg

private theorem positiveTimeGreen_ne_top (x : ℤ) : positiveTimeGreenMass x ≠ ∞ := by
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal (actualSkewGreen x)) ENNReal.ofReal_ne_top
  rw [← zeroStep_add_positiveTimeGreen]
  exact le_add_self

private theorem positiveTimeGreen_of_ne_zero (x : ℤ) (hx : x ≠ 0) :
    positiveTimeGreenMass x = ENNReal.ofReal (actualSkewGreen x) := by
  simpa [offsetWeight, Ne.symm hx] using zeroStep_add_positiveTimeGreen x

def rootGreen (s : Bool) (x : ℤ) : ℝ :=
  if s then actualSkewGreen x else (positiveTimeGreenMass x).toReal

private theorem rootGreen_nonneg (s : Bool) (x : ℤ) : 0 ≤ rootGreen s x := by
  cases s <;> simp [rootGreen, green_nonneg, ENNReal.toReal_nonneg]

private theorem ofReal_rootGreen (s : Bool) (x : ℤ) : ENNReal.ofReal (rootGreen s x) =
    if s then ENNReal.ofReal (actualSkewGreen x) else positiveTimeGreenMass x := by
  cases s <;> simp [rootGreen, ENNReal.ofReal_toReal, positiveTimeGreen_ne_top]

private theorem rootGreen_of_ne_zero (s : Bool) (x : ℤ) (hx : x ≠ 0) :
    rootGreen s x = actualSkewGreen x := by
  cases s <;> simp [rootGreen, positiveTimeGreen_of_ne_zero x hx, green_nonneg]

private theorem rootGreen_even (s : Bool) (hG : ∀ x, actualSkewGreen (-x) = actualSkewGreen x) :
    ∀ x, rootGreen s (-x) = rootGreen s x := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · rw [rootGreen_of_ne_zero s (-x) (neg_ne_zero.mpr hx), rootGreen_of_ne_zero s x hx, hG]

private theorem rootGreen_equivalent (s : Bool) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.sqrt n * actualSkewGreen n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => Real.sqrt n * rootGreen s n) atTop (𝓝 γ) := by
  refine hγ.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [rootGreen_of_ne_zero s _ (by exact_mod_cast (Nat.ne_zero_of_lt hn))]

theorem shifted_log_atTop : Tendsto (fun n : ℕ => Real.log (2 + (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono
    (fun n : ℕ => show (n : ℝ) ≤ 2 + (n : ℝ) by linarith) tendsto_natCast_atTop_atTop)

theorem shifted_log_ratio (p : ℕ) :
    Tendsto (fun n : ℕ => (Real.log (2 + (n : ℝ)) / Real.log n) ^ p) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ => Real.log (2 + (n : ℝ)) - Real.log n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_comm] using
      (Real.tendsto_log_comp_add_sub_log 2).comp tendsto_natCast_atTop_atTop
  have hBase : Tendsto (fun n : ℕ => Real.log (2 + (n : ℝ)) / Real.log n) atTop (𝓝 1) := by
    have hConst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hh := hConst.add (hsub.mul (tendsto_inv_atTop_zero.comp hl))
    rw [mul_zero, add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    change 1 + (Real.log (2 + (n : ℝ)) - Real.log (n : ℝ)) * (Real.log (n : ℝ))⁻¹ =
      Real.log (2 + (n : ℝ)) / Real.log (n : ℝ)
    field_simp [hlog.ne']
    ring
  simpa only [one_pow] using hBase.pow p

private theorem shifted_source_equivalent (D : ℤ → ℝ) (p : ℕ) {c : ℝ}
    (hD : Tendsto (fun n : ℕ => (n : ℝ) * D n / Real.log (2 + (n : ℝ)) ^ p) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => D n / SchroederLogSums.term p n) atTop (𝓝 c) := by
  have hh := hD.mul (shifted_log_ratio p)
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hs : 0 < Real.log (2 + (n : ℝ)) := Real.log_pos (by linarith)
  unfold SchroederLogSums.term
  rw [div_pow]
  field_simp [hn0.ne', hl.ne', hs.ne']

private theorem shifted_convolution_limit (G D : ℤ → ℝ) (p : ℕ) (γ c : ℝ)
    (hGEven : ∀ x, G (-x) = G x) (hDEven : ∀ x, D (-x) = D x) (hDNonneg : ∀ x, 0 ≤ D x)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ))
    (hD : Tendsto (fun n : ℕ => (n : ℝ) * D n / Real.log (2 + (n : ℝ)) ^ p) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (∑' e : ℤ, G ((n : ℤ) - e) * D e) /
      Real.log (2 + (n : ℝ)) ^ (p + 1)) atTop (𝓝 (2 * γ * c / (p + 1 : ℝ))) := by
  have hm := SchroederConvolution.normalized_critical_convolution G D p γ c hGEven hDEven
    hDNonneg hG (shifted_source_equivalent D p hD)
  have hh := hm.div (shifted_log_ratio (p + 1)) one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hs : 0 < Real.log (2 + (n : ℝ)) := Real.log_pos (by linarith)
  change (Real.sqrt n / Real.log (n : ℝ) ^ (p + 1) * (∑' e : ℤ, G ((n : ℤ) - e) * D e)) /
    (Real.log (2 + (n : ℝ)) / Real.log (n : ℝ)) ^ (p + 1) = _
  rw [div_pow]
  field_simp [hl.ne', hs.ne']

theorem firstMoment_equivalent (s : Bool) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.sqrt n * actualSkewGreen n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => Real.sqrt n * boltzmannPointMoment s n 1 1) atTop
      (𝓝 (2 * pointLeafProbability * γ)) := by
  refine (hγ.const_mul (2 * pointLeafProbability)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  cases s
  · rw [boltzmannPointMoment_one_skew, if_neg hn0]
    ring
  · rw [boltzmannPointMoment_one_direct]
    ring

theorem firstMoment_even (hG : ∀ x, actualSkewGreen (-x) = actualSkewGreen x) (s : Bool) (x : ℤ) :
    boltzmannPointMoment s (-x) 1 1 = boltzmannPointMoment s x 1 1 := by
  cases s
  · simp only [boltzmannPointMoment_one_skew, hG, neg_eq_zero]
  · rw [boltzmannPointMoment_one_direct, boltzmannPointMoment_one_direct, hG]

theorem meanPointPower_even_of_real (r : ℕ) (s : Bool)
    (hfinite : ∀ x, meanToll (pointPowerToll r) s x ≠ ∞)
    (heven : ∀ x, boltzmannPointMoment s (-x) 1 r = boltzmannPointMoment s x 1 r) (x : ℤ) :
    meanToll (pointPowerToll r) s (-x) = meanToll (pointPowerToll r) s x := by
  rw [← ENNReal.ofReal_toReal (hfinite (-x)), ← ENNReal.ofReal_toReal (hfinite x),
    meanPointPower_toReal, meanPointPower_toReal, heven]

private theorem firstMoment_lower_order (s : Bool) (p : ℕ) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.sqrt n * actualSkewGreen n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => Real.sqrt n * boltzmannPointMoment s n 1 1 /
      Real.log (2 + (n : ℝ)) ^ (p + 1)) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => Real.log (2 + (n : ℝ)) ^ (p + 1)) atTop atTop :=
    tendsto_pow_atTop (by omega : p + 1 ≠ 0) |>.comp shifted_log_atTop
  exact (firstMoment_equivalent s hγ).div_atTop hp

/-- One moment step from an exact local-source formula and its critical
equivalent. The conclusion includes finite moments at every displacement. -/
theorem rawMoment_step (r p : ℕ) (D : ℤ → ℝ≥0∞) (γ c : ℝ)
    (hDEven : ∀ x, D (-x) = D x) (hDfinite : ∀ x, D x ≠ ∞)
    (hGEven : ∀ x, actualSkewGreen (-x) = actualSkewGreen x)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * actualSkewGreen n) atTop (𝓝 γ))
    (hD : Tendsto (fun n : ℕ => (n : ℝ) * (D n).toReal / Real.log (2 + (n : ℝ)) ^ p) atTop (𝓝 c))
    (hLaw : ∀ s x, meanToll (pointPowerToll r) s x = boltzmannPointMass s x +
      ∑' y : ℤ, (if s then ENNReal.ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * D y) :
    (∀ s x, meanToll (pointPowerToll r) s x ≠ ∞) ∧
    (∀ s x, Summable (weightedPointPower (s := s) x 1 r)) ∧
    (∀ s x, boltzmannPointMoment s (-x) 1 r = boltzmannPointMoment s x 1 r) ∧
    ∀ s, Tendsto (fun n : ℕ => Real.sqrt n * boltzmannPointMoment s n 1 r /
      Real.log (2 + (n : ℝ)) ^ (p + 1)) atTop (𝓝 (2 * γ * c / (p + 1 : ℝ))) := by
  let F (x : ℤ) := (D x).toReal
  have hFNonneg (x : ℤ) : 0 ≤ F x := ENNReal.toReal_nonneg
  have hFEven (x : ℤ) : F (-x) = F x := congrArg ENNReal.toReal (hDEven x)
  have hS (s : Bool) (x : ℤ) : Summable (fun e : ℤ => rootGreen s (x - e) * F e) :=
    SchroederConvolution.summable_critical_convolution (rootGreen s) F p γ c
      (rootGreen_even s hGEven) hFEven (rootGreen_equivalent s hG)
      (shifted_source_equivalent F p hD) x
  have hConv (s : Bool) (x : ℤ) :
      (∑' y : ℤ, (if s then ENNReal.ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * D y) =
        ENNReal.ofReal (∑' e : ℤ, rootGreen s (x - e) * F e) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun e => mul_nonneg (rootGreen_nonneg s _) (hFNonneg e)) (hS s x)]
    apply tsum_congr
    intro y
    dsimp only [F]
    rw [ENNReal.ofReal_mul (rootGreen_nonneg s _), show x - y = -(y - x) by ring,
      rootGreen_even s hGEven, ofReal_rootGreen, ENNReal.ofReal_toReal (hDfinite y)]
  have hMeanFinite (s : Bool) (x : ℤ) : meanToll (pointPowerToll r) s x ≠ ∞ := by
    rw [hLaw, hConv]
    exact ENNReal.add_ne_top.2 ⟨boltzmannPointMass_ne_top s x, ENNReal.ofReal_ne_top⟩
  have hM (s : Bool) (x : ℤ) : boltzmannPointMoment s x 1 r = boltzmannPointMoment s x 1 1 +
      ∑' e : ℤ, rootGreen s (x - e) * F e := by
    rw [← meanPointPower_toReal r, ← meanPointPower_toReal 1, hLaw, hConv,
      ENNReal.toReal_add (boltzmannPointMass_ne_top s x) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ => mul_nonneg (rootGreen_nonneg s _) (hFNonneg _))]
    congr 1
    exact congrArg ENNReal.toReal (meanPointPower_one s x).symm
  refine ⟨hMeanFinite, fun s x => summable_weightedPointPower_of_mean_ne_top r s x (hMeanFinite s x), ?_, ?_⟩
  · intro s x
    rw [hM, hM, firstMoment_even hGEven]
    congr 1
    rw [← (Equiv.neg ℤ).tsum_eq (fun e : ℤ => rootGreen s (-x - e) * F e)]
    apply tsum_congr
    intro e
    change rootGreen s (-x - (-e)) * F (-e) = rootGreen s (x - e) * F e
    rw [show -x - (-e) = -(x - e) by ring, rootGreen_even s hGEven, hFEven]
  intro s
  have hh := (firstMoment_lower_order s p hG).add
    (shifted_convolution_limit (rootGreen s) F p γ c (rootGreen_even s hGEven) hFEven hFNonneg
      (rootGreen_equivalent s hG) hD)
  rw [zero_add] at hh
  refine hh.congr fun n => ?_
  rw [hM, mul_add, add_div]

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.rawMoment_step
