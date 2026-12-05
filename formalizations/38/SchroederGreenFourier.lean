import SchroederWalk
import SchroederPrefixFourier

/-! The Green series for the critical skew-spine law is the Fourier
coefficient of the reciprocal of one minus its characteristic function.
The square-root loss in the characteristic gives an integrable majorant
for the finite Green multipliers. -/

noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Interval Topology

namespace SchroederWalk
open SchroederAtoms

private theorem norm_step_lt_one {t : ℝ} (ht : |t| ≤ Real.pi) (ht₀ : t ≠ 0) :
    ‖stepCharacteristic t‖ < 1 := by
  have h := stepCharacteristic_norm ht
  have hs : 0 < Real.sqrt |t| := Real.sqrt_pos.2 (abs_pos.2 ht₀)
  linarith

private def greenDominant (t : ℝ) : ℝ := 256 * |t| ^ (-1 / 2 : ℝ)

private theorem greenDominant_integrable : IntervalIntegrable greenDominant volume (-Real.pi) Real.pi := by
  refine intervalIntegrable_of_even (fun t => by simp [greenDominant]) (fun u hu => ?_)
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (hr.const_mul 256).congr_ae ?_
  rw [uIoc_of_le hu.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp [greenDominant, abs_of_pos ht.1]

private theorem norm_greenPartial_le (H : ℕ) {t : ℝ} (ht : |t| ≤ Real.pi) (ht₀ : t ≠ 0) :
    ‖∑ j ∈ Finset.range H, stepCharacteristic t ^ j‖ ≤ greenDominant t := by
  have hs : 0 < Real.sqrt |t| := Real.sqrt_pos.2 (abs_pos.2 ht₀)
  have hφ := stepCharacteristic_norm ht
  let q := ‖stepCharacteristic t‖
  have hq : q < 1 := norm_step_lt_one ht ht₀
  have hq₀ : 0 ≤ q := norm_nonneg _
  have hb := hasSum_geometric_of_lt_one hq₀ hq
  calc
    _ ≤ ∑ j ∈ Finset.range H, ‖stepCharacteristic t ^ j‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range H, q ^ j := by simp [q, norm_pow]
    _ ≤ (1 - q)⁻¹ := by
      rw [← hb.tsum_eq]
      exact hb.summable.sum_le_tsum _ (fun j _ => pow_nonneg hq₀ j)
    _ ≤ (Real.sqrt |t| / 256)⁻¹ := by
      apply inv_anti₀ (by positivity)
      dsimp [q]
      linarith
    _ = _ := by
      rw [greenDominant, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
        Real.rpow_neg (abs_nonneg _), ← Real.sqrt_eq_rpow]
      field_simp [hs.ne']

/-- The coefficient sequence in the Green sum is absolutely summable. -/
theorem greenCoefficients_summable (k : ℤ) :
    Summable (fun H : ℕ => ‖SchroederAtoms.fourierCoeff (fun t => stepCharacteristic t ^ H) k‖) := by
  rw [← summable_nat_add_iff 1]
  have h := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left (4 * (256 : ℝ) ^ 2)
  refine ((summable_nat_add_iff 1).mpr h).of_nonneg_of_le (fun _ => norm_nonneg _) (fun H => ?_)
  simpa only [div_eq_mul_inv] using fourierCoeff_norm_le 256 (by norm_num) stepCharacteristic
    continuous_stepCharacteristic (fun _ ht => stepCharacteristic_norm ht) (H + 1) (by omega) k

def greenCoefficient (k : ℤ) : ℂ :=
  ∑' H : ℕ, SchroederAtoms.fourierCoeff (fun t => stepCharacteristic t ^ H) k

/-- Exact Fourier inversion of the Green series. This justification uses
the modulus loss of the actual critical displacement characteristic. -/
theorem greenCoefficient_eq_fourierCoeff (k : ℤ) :
    greenCoefficient k = SchroederAtoms.fourierCoeff (fun t => (1 - stepCharacteristic t)⁻¹) k := by
  let phase := fun t : ℝ => Complex.exp (Complex.I * (-(k : ℂ) * t))
  let integrand := fun H t => (∑ j ∈ Finset.range H, stepCharacteristic t ^ j) * phase t
  have hphase (t : ℝ) : ‖phase t‖ = 1 := by
    simpa [phase, mode] using norm_mode (-k) t
  have hcont (j : ℕ) : Continuous (fun t => stepCharacteristic t ^ j * phase t) :=
    (continuous_stepCharacteristic.pow _).mul (by dsimp [phase]; fun_prop)
  have himp : Tendsto (fun H => ∫ t in -Real.pi..Real.pi, integrand H t) atTop
      (𝓝 (∫ t in -Real.pi..Real.pi, (1 - stepCharacteristic t)⁻¹ * phase t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence greenDominant ?_ ?_
      greenDominant_integrable ?_
    · refine Eventually.of_forall fun H => Continuous.aestronglyMeasurable ?_
      have he : integrand H = fun t => ∑ j ∈ Finset.range H, stepCharacteristic t ^ j * phase t := by
        funext t
        exact Finset.sum_mul ..
      rw [he]
      exact continuous_finsetSum _ (fun j _ => hcont j)
    · refine Eventually.of_forall fun H => ?_
      filter_upwards [volume.ae_ne (0 : ℝ)] with t ht₀ ht
      have ht' : |t| ≤ Real.pi := by
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
        exact abs_le.mpr ⟨ht.1.le, ht.2⟩
      change ‖(∑ j ∈ Finset.range H, stepCharacteristic t ^ j) * phase t‖ ≤ greenDominant t
      rw [norm_mul, hphase, mul_one]
      exact norm_greenPartial_le H ht' ht₀
    · filter_upwards [volume.ae_ne (0 : ℝ)] with t ht₀ ht
      have ht' : |t| ≤ Real.pi := by
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
        exact abs_le.mpr ⟨ht.1.le, ht.2⟩
      exact (hasSum_geometric_of_norm_lt_one (norm_step_lt_one ht' ht₀)).tendsto_sum_nat.mul_const _
  have hsum := himp.div_const (2 * (Real.pi : ℂ))
  have hpartial (H : ℕ) :
      (∫ t in -Real.pi..Real.pi, integrand H t) / (2 * (Real.pi : ℂ)) =
        ∑ j ∈ Finset.range H, SchroederAtoms.fourierCoeff (fun t => stepCharacteristic t ^ j) k := by
    simp only [integrand, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont j).intervalIntegrable _ _)]
    simp [SchroederAtoms.fourierCoeff, phase, Finset.sum_div]
  simp_rw [hpartial] at hsum
  exact tendsto_nhds_unique (greenCoefficients_summable k).of_norm.hasSum.tendsto_sum_nat hsum

/-- The damped inverse-square-root model used to extract the sharp Green
coefficient integrates exactly by the complex Gaussian formula. -/
theorem integral_inv_sqrt_mul_cexp {b : ℂ} (hb : 0 < b.re) :
    (∫ t : ℝ in Ioi 0, ((Real.sqrt t)⁻¹ : ℝ) • Complex.exp (-b * t)) =
      ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) := by
  let g := fun t : ℝ => ((Real.sqrt t)⁻¹ : ℝ) • Complex.exp (-b * t)
  rw [show (∫ t : ℝ in Ioi 0, ((Real.sqrt t)⁻¹ : ℝ) • Complex.exp (-b * t)) = _ from
    (integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0 : ℝ) < 2)).symm]
  have h : (∫ t : ℝ in Ioi 0, ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) • g (t ^ (2 : ℝ))) =
      ∫ t : ℝ in Ioi 0, (2 : ℂ) * Complex.exp (-b * (t : ℂ) ^ 2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht₀ : 0 < t := ht
    change ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) • g (t ^ (2 : ℝ)) = _
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show t ^ (2 : ℝ) = t ^ (2 : ℕ) from Real.rpow_natCast t 2]
    dsimp [g]
    rw [Real.sqrt_sq ht₀.le]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht₀.ne']
  rw [h, integral_const_mul, integral_gaussian_complex_Ioi hb]
  ring

/-- The rescaled real part of the damped model transform converges to the
exact half-line constant. -/
theorem damped_model_scale_tendsto :
    Tendsto (fun x : ℝ => Real.sqrt x *
      (((Real.pi : ℂ) / (1 + Complex.I * (x : ℂ))) ^ (2⁻¹ : ℂ)).re)
      atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  let f := fun x : ℝ => Real.sqrt ((Real.pi / Real.sqrt (1 + x⁻¹ ^ 2) +
    Real.pi * x⁻¹ / (1 + x⁻¹ ^ 2)) / 2)
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hs := (hi.pow 2).const_add 1
  have hs' : Tendsto (fun x : ℝ => 1 + x⁻¹ ^ 2) atTop (𝓝 1) := by simpa using hs
  have hlim : Tendsto f atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
    have hp : Tendsto (fun _ : ℝ => Real.pi) atTop (𝓝 Real.pi) := tendsto_const_nhds
    have h := ((hp.div hs'.sqrt (by simp : Real.sqrt 1 ≠ 0)).add
      ((hi.const_mul Real.pi).div hs' (by norm_num : (1 : ℝ) ≠ 0))).div_const 2
    simpa [f] using h.sqrt
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx₀ := hx.ne'
  have hnorm : ‖1 + Complex.I * (x : ℂ)‖ = Real.sqrt (1 + x ^ 2) := by
    simp [Complex.norm_def, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  have hrad : Real.sqrt (1 + x ^ 2) = x * Real.sqrt (1 + x⁻¹ ^ 2) := by
    rw [show 1 + x ^ 2 = x ^ 2 * (1 + x⁻¹ ^ 2) by field_simp [hx₀]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]
  have hre : ((Real.pi : ℂ) / (1 + Complex.I * (x : ℂ))).re = Real.pi / (1 + x ^ 2) := by
    rw [Complex.div_re, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, pow_two]
  rw [Complex.cpow_inv_two_re, norm_div, hnorm, hre, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_mul hx.le, hrad]
  unfold f
  congr 1
  have hh : 0 < Real.sqrt (1 + x⁻¹ ^ 2) := by positivity
  field_simp [hx₀, hh.ne']
  ring

theorem analytic_first_order_factor {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) :
    ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g 0 ∧ g 0 = deriv f 0 ∧
      ∀ᶠ u in 𝓝 (0 : 𝕜), f u = f 0 + u * g u := by
  obtain ⟨g, hg, h⟩ := hf.exists_eventuallyEq_sum_add_pow_mul 1
  have he : ∀ᶠ u in 𝓝 (0 : 𝕜), f u = f 0 + u * g u := by
    simpa [smul_eq_mul] using h
  refine ⟨g, hg, ?_, he⟩
  have hd : HasDerivAt (fun u => f 0 + u * g u) (g 0) 0 := by
    simpa [add_comm] using (((hasDerivAt_id (0 : 𝕜)).mul
      hg.differentiableAt.hasDerivAt).const_add (f 0))
  exact (hd.congr_of_eventuallyEq he).deriv.symm

/-- After replacing the displacement variable by its positive square root,
the resolvent remainder is analytic whenever the denominator extends
analytically and has the asserted simple zero. -/
theorem green_resolvent_remainder_analytic {F : ℝ → ℝ} {c : ℝ}
    (hF : AnalyticAt ℝ F 0) (hF₀ : F 0 = 0) (hderiv : HasDerivAt F c 0) (hc : c ≠ 0) :
    ∃ remainder : ℝ → ℝ, AnalyticAt ℝ remainder 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0,
        (F u)⁻¹ - c⁻¹ * u⁻¹ * Real.exp (-u ^ 2) = remainder u := by
  obtain ⟨g, hg, hg₀, he⟩ := analytic_first_order_factor hF
  have he₀ : g 0 = c := hg₀.trans hderiv.deriv
  let q := fun u : ℝ => (g u)⁻¹ - c⁻¹ * Real.exp (-u ^ 2)
  have hq : AnalyticAt ℝ q 0 := by
    exact (hg.inv (he₀.symm ▸ hc)).sub (by fun_prop)
  have hq₀ : q 0 = 0 := by simp [q, he₀]
  obtain ⟨remainder, hrem, _, he'⟩ := analytic_first_order_factor hq
  refine ⟨remainder, hrem, ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, he'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u hu hu' hu₀
  have hu_ne : u ≠ 0 := (show 0 < u from hu₀).ne'
  rw [hF₀, zero_add] at hu
  rw [hq₀, zero_add] at hu'
  calc
    _ = u⁻¹ * q u := by rw [hu, mul_inv]; dsimp [q]; ring
    _ = _ := by rw [hu', ← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]

/-- An oscillatory integral over a finite interval is `O(1/|k|)` when its
factor is continuous with an integrable derivative. No derivative at an
endpoint is required, so this applies to each side of the Green remainder. -/
theorem oscillatoryIntegral_le_inv {a b k : ℝ} (hab : a ≤ b) (hk : k ≠ 0)
    {w w' : ℝ → ℂ} (hcont : ContinuousOn w [[a, b]])
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hint : IntervalIntegrable w' volume a b) :
    ‖∫ t in a..b, w t * Complex.exp (Complex.I * ((k * t : ℝ) : ℂ))‖ ≤
      (‖w a‖ + ‖w b‖ + ∫ t in a..b, ‖w' t‖) / |k| := by
  let omega := Complex.I * (k : ℂ)
  let phase := fun t : ℝ => Complex.exp (omega * t)
  have harg (t : ℝ) : omega * (t : ℂ) = Complex.I * ((k * t : ℝ) : ℂ) := by
    simp only [omega, Complex.ofReal_mul, mul_assoc]
  have hp (t : ℝ) : ‖phase t‖ = 1 := by
    change ‖Complex.exp (omega * (t : ℂ))‖ = 1
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hpnorm : ‖omega‖ = |k| := by
    simp [omega, Complex.norm_real, Real.norm_eq_abs]
  have hpd (t : ℝ) : HasDerivAt phase (omega * phase t) t := by
    have h := (Complex.hasDerivAt_exp (omega * (t : ℂ))).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_mul omega)
    simpa [phase, Function.comp_def, mul_comm] using h.comp_ofReal
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hint' : IntervalIntegrable (fun t => omega * phase t) volume a b :=
    (continuous_const.mul hphase).intervalIntegrable _ _
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hcont hphase.continuousOn
    (by simpa [min_eq_left hab, max_eq_right hab] using hderiv) (fun t _ => hpd t) hint hint'
  simp_rw [show ∀ t, w t * (omega * phase t) = omega * (w t * phase t) by intro t; ring] at he
  rw [intervalIntegral.integral_const_mul] at he
  simp_rw [← harg]
  apply (le_div_iff₀ (abs_pos.mpr hk)).2
  have hnorm : ‖∫ x in a..b, w' x * phase x‖ ≤ ∫ x in a..b, ‖w' x‖ := by
    simpa only [norm_mul, hp, mul_one] using
      (intervalIntegral.norm_integral_le_integral_norm (f := fun x => w' x * phase x) hab)
  calc
    _ = ‖omega * (∫ t in a..b, w t * phase t)‖ := by rw [norm_mul, hpnorm, mul_comm]
    _ = ‖w b * phase b - w a * phase a - ∫ t in a..b, w' t * phase t‖ := by rw [he]
    _ ≤ ‖w b * phase b - w a * phase a‖ + ‖∫ t in a..b, w' t * phase t‖ := norm_sub_le _ _
    _ ≤ _ := by
      have hn := norm_sub_le (w b * phase b) (w a * phase a)
      simp only [norm_mul, hp, mul_one] at hn
      linarith

end SchroederWalk

namespace SeparableSource.SchroederChildren

/-- The actual Green mass is the sum of offset probabilities of the
normalized unconditioned records, with `H` skew levels in depth `2H + 1`. -/
def actualSkewGreen (k : ℤ) : ℝ :=
  ∑' H : ℕ, (rawPrefixOffset true (2 * H + 1) 0 k).toReal

theorem rawSkewOffset_eq_fourier (H : ℕ) (k : ℤ) :
    ((rawPrefixOffset true (2 * H + 1) 0 k).toReal : ℂ) =
      SchroederAtoms.fourierCoeff (fun t => SchroederWalk.stepCharacteristic t ^ H) k := by
  have hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1 :=
    rootRecord_weight_normalized
  have hs := ENNReal.summable_toReal (f := rawPrefixOffset true (2 * H + 1) 0)
    (by rw [rawPrefixOffset_normalized hroot]; exact ENNReal.one_ne_top)
  have hnorm : Summable (fun y : ℤ => ‖((rawPrefixOffset true (2 * H + 1) 0 y).toReal : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hs
  apply (SchroederAtoms.fourierCoeff_eq_of_hasSum _ _ _ hnorm ?_).symm
  intro t
  simpa [prefixSkewSteps] using rawPrefixOffset_characteristic true H t

theorem actualSkewGreen_summable (k : ℤ) :
    Summable (fun H : ℕ => (rawPrefixOffset true (2 * H + 1) 0 k).toReal) := by
  have h := SchroederWalk.greenCoefficients_summable k
  simp_rw [← rawSkewOffset_eq_fourier, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg] at h
  exact h

theorem actualSkewGreen_eq_fourier (k : ℤ) :
    (actualSkewGreen k : ℂ) =
      SchroederAtoms.fourierCoeff (fun t => (1 - SchroederWalk.stepCharacteristic t)⁻¹) k := by
  unfold actualSkewGreen
  rw [Complex.ofReal_tsum]
  simp_rw [rawSkewOffset_eq_fourier]
  exact SchroederWalk.greenCoefficient_eq_fourierCoeff k

end SeparableSource.SchroederChildren

#print axioms SchroederWalk.greenCoefficient_eq_fourierCoeff
#print axioms SchroederWalk.integral_inv_sqrt_mul_cexp
#print axioms SchroederWalk.damped_model_scale_tendsto
#print axioms SchroederWalk.green_resolvent_remainder_analytic
#print axioms SchroederWalk.oscillatoryIntegral_le_inv
#print axioms SeparableSource.SchroederChildren.actualSkewGreen_eq_fourier
