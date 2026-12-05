import SchroederMomentConvolution

/-! Induction through the four actual point moments. At each order the
two-child contribution supplies the leading logarithm. Contributions
from three or four children have an additional vanishing factor. -/

noncomputable section
open Filter
open scoped ENNReal Topology

namespace SeparableSource.SchroederChildren

/-- The unscaled point-power mean under the negative-root Boltzmann law. -/
def rawMean (r : ℕ) (x : ℤ) : ℝ≥0∞ :=
  meanToll (pointPowerToll r) false x

private def rawMoment (r : ℕ) (n : ℕ) : ℝ :=
  boltzmannPointMoment false n 1 r

private def shiftedLog (n : ℕ) : ℝ := Real.log (2 + (n : ℝ))

private def momentProfile (r p : ℕ) (n : ℕ) : ℝ :=
  Real.sqrt n * rawMoment r n / shiftedLog n ^ p

private def sourceProfile (r p : ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) * (directPointSplitMean r n).toReal / shiftedLog n ^ p

private theorem shiftedLog_pos (n : ℕ) : 0 < shiftedLog n := by
  unfold shiftedLog
  exact Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem square_root_square (n : ℕ) : (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 :=
  (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)).symm

private theorem momentOne_divLog_zero {C : ℝ}
    (h : Tendsto (momentProfile 1 0) atTop (𝓝 C)) :
    Tendsto (fun n => rawMoment 1 n / shiftedLog n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto shiftedLog atTop atTop := shifted_log_atTop
  have hh := (h.div_atTop hs).div_atTop hl
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hns : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  change (Real.sqrt n * rawMoment 1 n / shiftedLog n ^ (0 : ℕ)) / Real.sqrt n / shiftedLog n = _
  simp only [pow_zero, div_one, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hns).ne']

private theorem sourceTwo_equivalent (A C : ℝ)
    (hD : ∀ n : ℕ, (directPointSplitMean 2 n).toReal = 2 * A * rawMoment 1 n ^ 2)
    (h1 : Tendsto (momentProfile 1 0) atTop (𝓝 C)) :
    Tendsto (sourceProfile 2 0) atTop (𝓝 (2 * A * C ^ 2)) := by
  refine ((h1.pow 2).const_mul (2 * A)).congr fun n => ?_
  simp only [sourceProfile, momentProfile, pow_zero, div_one, hD, mul_pow]
  rw [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  ring

private theorem sourceThree_equivalent (A T C C₂ : ℝ)
    (hD : ∀ n : ℕ, (directPointSplitMean 3 n).toReal =
      6 * A * rawMoment 1 n * rawMoment 2 n + 6 * T * rawMoment 1 n ^ 3)
    (h1 : Tendsto (momentProfile 1 0) atTop (𝓝 C))
    (h2 : Tendsto (momentProfile 2 1) atTop (𝓝 C₂)) :
    Tendsto (sourceProfile 3 1) atTop (𝓝 (6 * A * C * C₂)) := by
  have htriple := (((h1.pow 2).const_mul (6 * T)).mul (momentOne_divLog_zero h1))
  have hh := (((h1.const_mul (6 * A)).mul h2)).add htriple
  rw [mul_zero, add_zero] at hh
  refine hh.congr fun n => ?_
  simp only [momentProfile, sourceProfile, pow_zero, div_one, pow_one, hD]
  rw [congrArg
    (fun z : ℝ => z * (6 * A * rawMoment 1 n * rawMoment 2 n + 6 * T * rawMoment 1 n ^ 3) /
      shiftedLog n) (square_root_square n)]
  field_simp [(shiftedLog_pos n).ne']

private theorem sourceFour_equivalent (A T U C C₂ C₃ : ℝ)
    (hD : ∀ n : ℕ, (directPointSplitMean 4 n).toReal =
      8 * A * rawMoment 1 n * rawMoment 3 n + 6 * A * rawMoment 2 n ^ 2 +
      36 * T * rawMoment 1 n ^ 2 * rawMoment 2 n + 24 * U * rawMoment 1 n ^ 4)
    (h1 : Tendsto (momentProfile 1 0) atTop (𝓝 C))
    (h2 : Tendsto (momentProfile 2 1) atTop (𝓝 C₂))
    (h3 : Tendsto (momentProfile 3 2) atTop (𝓝 C₃)) :
    Tendsto (sourceProfile 4 2) atTop (𝓝 (8 * A * C * C₃ + 6 * A * C₂ ^ 2)) := by
  have hz := momentOne_divLog_zero h1
  have hthree := (((h1.const_mul (36 * T)).mul h2).mul hz)
  have hfour := (((h1.pow 2).const_mul (24 * U)).mul (hz.pow 2))
  have hh := (((h1.const_mul (8 * A)).mul h3).add ((h2.pow 2).const_mul (6 * A))).add
    (hthree.add hfour)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, mul_zero, add_zero, add_zero] at hh
  refine hh.congr fun n => ?_
  simp only [momentProfile, sourceProfile, pow_zero, div_one, pow_one, hD]
  rw [congrArg
    (fun z : ℝ => z * (8 * A * rawMoment 1 n * rawMoment 3 n + 6 * A * rawMoment 2 n ^ 2 +
      36 * T * rawMoment 1 n ^ 2 * rawMoment 2 n + 24 * U * rawMoment 1 n ^ 4) /
      shiftedLog n ^ 2) (square_root_square n)]
  field_simp [(shiftedLog_pos n).ne']
  ring

private theorem rawMean_toReal (r n : ℕ) :
    (rawMean r n).toReal = rawMoment r n := meanPointPower_toReal r false n

private theorem rawMean_one_finite (x : ℤ) : rawMean 1 x ≠ ∞ := by
  unfold rawMean
  rw [meanPointPower_one]
  exact boltzmannPointMass_ne_top false x

/-- The coefficients are the fixed-arity Boltzmann factors from the
actual two-, three-, and four-child split identities. The only kernel
input is its leading Green coefficient. -/
theorem excludes_cowan_of_split_moment_identities (A T U γ : ℝ)
    (hA : 0 < A) (hT : 0 ≤ T) (hU : 0 ≤ U) (hγpos : 0 < γ)
    (hGEven : ∀ x, actualSkewGreen (-x) = actualSkewGreen x)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * actualSkewGreen n) atTop (𝓝 γ))
    (hCoefficient : 2 * A * γ * occupationMomentConstant = 1)
    (hD₂ : ∀ x, directPointSplitMean 2 x = ENNReal.ofReal (2 * A) * rawMean 1 x ^ 2)
    (hD₃ : ∀ x, directPointSplitMean 3 x = ENNReal.ofReal (6 * A) * rawMean 1 x * rawMean 2 x +
      ENNReal.ofReal (6 * T) * rawMean 1 x ^ 3)
    (hD₄ : ∀ x, directPointSplitMean 4 x = ENNReal.ofReal (8 * A) * rawMean 1 x * rawMean 3 x +
      ENNReal.ofReal (6 * A) * rawMean 2 x ^ 2 +
      ENNReal.ofReal (36 * T) * rawMean 1 x ^ 2 * rawMean 2 x +
      ENNReal.ofReal (24 * U) * rawMean 1 x ^ 4) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  let C := 2 * pointLeafProbability * γ
  let B := 2 * A * γ * C
  have h1 : Tendsto (momentProfile 1 0) atTop (𝓝 C) := by
    unfold momentProfile rawMoment shiftedLog
    simpa only [pow_zero, div_one] using firstMoment_equivalent false hG
  have hCpos : 0 < C := by
    have hMass : 0 < SchroederAtoms.criticalMass := by
      unfold SchroederAtoms.criticalMass
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    unfold C pointLeafProbability
    exact mul_pos (mul_pos (by norm_num) (div_pos SeparableSize.radius_bounds.1 hMass)) hγpos
  have hBpos : 0 < B := mul_pos (mul_pos (mul_pos (by norm_num) hA) hγpos) hCpos
  have h1even : ∀ x, rawMean 1 (-x) = rawMean 1 x :=
    meanPointPower_even_of_real 1 false rawMean_one_finite (firstMoment_even hGEven false)
  have hD₂fin (x : ℤ) : directPointSplitMean 2 x ≠ ∞ := by
    rw [hD₂]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (rawMean_one_finite x))
  have d₂ := sourceTwo_equivalent A C (fun n => by
    rw [hD₂, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow, rawMean_toReal]) h1
  have hStep₂ := rawMoment_step 2 0 (directPointSplitMean 2) γ (2 * A * C ^ 2)
    (fun x => by rw [hD₂, hD₂, h1even]) hD₂fin hGEven hG d₂
    (meanPointPower_eq_firstMoment_add_green 2 (by decide))
  obtain ⟨h2finite, h2sum, h2even, h2base⟩ := hStep₂
  have h2const : 2 * γ * (2 * A * C ^ 2) / ((0 : ℕ) + 1 : ℝ) = 2 * C * B := by
    dsimp [B]
    ring
  have h2 : Tendsto (momentProfile 2 1) atTop (𝓝 (2 * C * B)) := by
    unfold momentProfile rawMoment shiftedLog
    simpa only [h2const] using h2base false
  have h2even' : ∀ x, rawMean 2 (-x) = rawMean 2 x :=
    meanPointPower_even_of_real 2 false (h2finite false) (h2even false)
  have hD₃left (x : ℤ) : ENNReal.ofReal (6 * A) * rawMean 1 x * rawMean 2 x ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rawMean_one_finite x)) (h2finite false x)
  have hD₃right (x : ℤ) : ENNReal.ofReal (6 * T) * rawMean 1 x ^ 3 ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (rawMean_one_finite x))
  have hD₃fin (x : ℤ) : directPointSplitMean 3 x ≠ ∞ := by
    rw [hD₃]
    exact ENNReal.add_ne_top.2 ⟨hD₃left x, hD₃right x⟩
  have d₃ := sourceThree_equivalent A T C (2 * C * B) (fun n => by
    rw [hD₃, ENNReal.toReal_add (hD₃left n) (hD₃right n)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, rawMean_toReal]
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 6 * A),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 6 * T)]) h1 h2
  have hStep₃ := rawMoment_step 3 1 (directPointSplitMean 3) γ (6 * A * C * (2 * C * B))
    (fun x => by rw [hD₃, hD₃, h1even, h2even']) hD₃fin hGEven hG d₃
    (meanPointPower_eq_firstMoment_add_green 3 (by decide))
  obtain ⟨h3finite, h3sum, h3even, h3base⟩ := hStep₃
  have h3const : 2 * γ * (6 * A * C * (2 * C * B)) / ((1 : ℕ) + 1 : ℝ) = 6 * C * B ^ 2 := by
    dsimp [B]
    ring
  have h3 : Tendsto (momentProfile 3 2) atTop (𝓝 (6 * C * B ^ 2)) := by
    unfold momentProfile rawMoment shiftedLog
    simpa only [h3const] using h3base false
  have h3even' : ∀ x, rawMean 3 (-x) = rawMean 3 x :=
    meanPointPower_even_of_real 3 false (h3finite false) (h3even false)
  have hD₄a (x : ℤ) : ENNReal.ofReal (8 * A) * rawMean 1 x * rawMean 3 x ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (rawMean_one_finite x)) (h3finite false x)
  have hD₄b (x : ℤ) : ENNReal.ofReal (6 * A) * rawMean 2 x ^ 2 ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (h2finite false x))
  have hD₄c (x : ℤ) : ENNReal.ofReal (36 * T) * rawMean 1 x ^ 2 * rawMean 2 x ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (rawMean_one_finite x))) (h2finite false x)
  have hD₄d (x : ℤ) : ENNReal.ofReal (24 * U) * rawMean 1 x ^ 4 ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (rawMean_one_finite x))
  have hD₄ab (x : ℤ) := ENNReal.add_ne_top.2 ⟨hD₄a x, hD₄b x⟩
  have hD₄abc (x : ℤ) := ENNReal.add_ne_top.2 ⟨hD₄ab x, hD₄c x⟩
  have hD₄fin (x : ℤ) : directPointSplitMean 4 x ≠ ∞ := by
    rw [hD₄]
    exact ENNReal.add_ne_top.2 ⟨hD₄abc x, hD₄d x⟩
  have d₄ := sourceFour_equivalent A T U C (2 * C * B) (6 * C * B ^ 2) (fun n => by
    rw [hD₄, ENNReal.toReal_add (hD₄abc n) (hD₄d n),
      ENNReal.toReal_add (hD₄ab n) (hD₄c n), ENNReal.toReal_add (hD₄a n) (hD₄b n)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, rawMean_toReal]
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 8 * A), ENNReal.toReal_ofReal (by positivity : 0 ≤ 6 * A),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 36 * T), ENNReal.toReal_ofReal (by positivity : 0 ≤ 24 * U)]) h1 h2 h3
  have hStep₄ := rawMoment_step 4 2 (directPointSplitMean 4) γ
    (8 * A * C * (6 * C * B ^ 2) + 6 * A * (2 * C * B) ^ 2)
    (fun x => by rw [hD₄, hD₄, h1even, h2even', h3even']) hD₄fin hGEven hG d₄
    (meanPointPower_eq_firstMoment_add_green 4 (by decide))
  obtain ⟨_, h4sum, h4even, h4base⟩ := hStep₄
  have h4const : 2 * γ * (8 * A * C * (6 * C * B ^ 2) + 6 * A * (2 * C * B) ^ 2) /
      ((2 : ℕ) + 1 : ℝ) = 24 * C * B ^ 3 := by
    dsimp [B]
    ring
  have h4 : Tendsto (momentProfile 4 3) atTop (𝓝 (24 * C * B ^ 3)) := by
    unfold momentProfile rawMoment shiftedLog
    simpa only [h4const] using h4base false
  have hcB : C = occupationMomentConstant * B := by
    unfold B
    linear_combination -C * hCoefficient
  have hFactor (r : ℕ) (hr : 1 ≤ r) :
      (r.factorial : ℝ) * occupationMomentConstant * B ^ r =
        (r.factorial : ℝ) * C * B ^ (r - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [hcB, pow_succ, Nat.succ_sub_one]
    ring
  have hEven (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 4) (x : ℤ) :
      boltzmannPointMoment false (-x) 1 r = boltzmannPointMoment false x 1 r := by
    interval_cases r
    · exact firstMoment_even hGEven false x
    · exact h2even false x
    · exact h3even false x
    · exact h4even false x
  have hSigned (s : Bool) (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 4) (n : ℕ) :
      boltzmannPointMoment false (signedDistance s n) 1 r = rawMoment r n := by
    cases s
    · exact hEven r hr hr' n
    · rfl
  apply excludes_cowan_of_raw_moments B hBpos
  · intro s n r hr hr'
    interval_cases r
    · exact summable_weightedPointPower_one false _
    · exact h2sum false _
    · exact h3sum false _
    · exact h4sum false _
  · intro s r hr hr'
    simp_rw [hSigned s r hr hr']
    change Tendsto (momentProfile r (r - 1)) atTop (𝓝 ((r.factorial : ℝ) * occupationMomentConstant * B ^ r))
    rw [hFactor r hr]
    interval_cases r
    · simpa [Nat.factorial] using h1
    · simpa [Nat.factorial] using h2
    · simpa [Nat.factorial] using h3
    · simpa [Nat.factorial] using h4

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.excludes_cowan_of_split_moment_identities
