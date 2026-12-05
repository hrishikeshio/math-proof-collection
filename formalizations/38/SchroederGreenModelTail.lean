import SchroederGreenFourier

/-! Truncating the damped inverse-square-root model at the edge of the
Fourier interval costs only an inverse-frequency tail. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace SchroederWalk

def dampedHalfModel (t : ℝ) : ℝ := (Real.sqrt t)⁻¹ * Real.exp (-t)

private def dampedHalfDeriv (t : ℝ) : ℝ :=
  (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2) * Real.exp (-t) +
    (Real.sqrt t)⁻¹ * (-Real.exp (-t))

private theorem dampedHalfModel_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt dampedHalfModel (dampedHalfDeriv t) t := by
  have hs := (Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne'
  have he := (hasDerivAt_id t).neg.exp
  refine (hs.mul he).congr_deriv ?_
  simp [dampedHalfDeriv]

private theorem dampedHalfDeriv_nonpos {t : ℝ} (ht : 0 < t) : dampedHalfDeriv t ≤ 0 := by
  unfold dampedHalfDeriv
  have h : 0 ≤ 1 / (2 * Real.sqrt t) := by positivity
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (by positivity)) (by positivity))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity)))

private theorem dampedHalfDeriv_continuousAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt dampedHalfDeriv t := by
  have ht' : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  unfold dampedHalfDeriv
  fun_prop (disch := simp [ht'])

/-- For any positive lower limit, the omitted damped-model tail is bounded
by twice the endpoint value divided by the frequency. -/
theorem dampedHalfModel_tail_le_inv {a k : ℝ} (ha : 0 < a) (hk : k ≠ 0) :
    ‖∫ t : ℝ in Ioi a, (dampedHalfModel t : ℂ) * Complex.exp (Complex.I * ((k * t : ℝ) : ℂ))‖ ≤
      2 * dampedHalfModel a / |k| := by
  let f := fun t : ℝ => (dampedHalfModel t : ℂ) * Complex.exp (Complex.I * ((k * t : ℝ) : ℂ))
  have hf : IntegrableOn f (Ioi a) := by
    refine ((integrableOn_exp_neg_Ioi a).const_mul (Real.sqrt a)⁻¹).mono' (by
      unfold f dampedHalfModel
      fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hmodel : 0 ≤ dampedHalfModel t := by unfold dampedHalfModel; positivity
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [abs_of_nonneg hmodel, dampedHalfModel]
    gcongr
    exact ht.le
  have hl := (intervalIntegral_tendsto_integral_Ioi a hf tendsto_id).norm
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop a] with b hab
  have hderiv (t : ℝ) (ht : t ∈ [[a, b]]) : HasDerivAt dampedHalfModel (dampedHalfDeriv t) t :=
    dampedHalfModel_deriv (ha.trans_le ((uIcc_of_le hab ▸ ht).1))
  have hint : IntervalIntegrable dampedHalfDeriv volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (dampedHalfDeriv_continuousAt (ha.trans_le ((uIcc_of_le hab ▸ ht).1))).continuousWithinAt
  have hdint : ∫ t in a..b, ‖(dampedHalfDeriv t : ℂ)‖ = dampedHalfModel a - dampedHalfModel b := by
    calc
      _ = ∫ t in a..b, -dampedHalfDeriv t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have h := dampedHalfDeriv_nonpos (ha.trans_le ((uIcc_of_le hab ▸ ht).1))
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos h]
      _ = _ := by rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, neg_sub]
  have hintC : IntervalIntegrable (fun t => (dampedHalfDeriv t : ℂ)) volume a b := by
    rw [intervalIntegrable_iff] at hint ⊢
    exact Complex.ofRealCLM.integrable_comp hint
  have he : ‖∫ t in a..b, f t‖ ≤
      (‖(dampedHalfModel a : ℂ)‖ + ‖(dampedHalfModel b : ℂ)‖ +
        ∫ t in a..b, ‖(dampedHalfDeriv t : ℂ)‖) / |k| := by
    refine oscillatoryIntegral_le_inv hab hk ?_ ?_ hintC
    · apply Complex.continuous_ofReal.comp_continuousOn
      exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (dampedHalfModel_deriv (ha.trans ht.1))
  have hp (t : ℝ) : 0 ≤ dampedHalfModel t := by unfold dampedHalfModel; positivity
  rw [hdint] at he
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp _)] at he
  rw [show dampedHalfModel a + dampedHalfModel b + (dampedHalfModel a - dampedHalfModel b) =
    2 * dampedHalfModel a by ring] at he
  exact he

end SchroederWalk

#print axioms SchroederWalk.dampedHalfModel_tail_le_inv
