import SchroederGreenRemainder
import SchroederGreenModelTail

/-! Sharp decay of the actual Boltzmann skew-spine Green mass. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace SchroederWalk

private def phase (k t : ℝ) : ℂ := Complex.exp (Complex.I * ((-k * t : ℝ) : ℂ))

private theorem continuous_phase (k : ℝ) : Continuous (phase k) := by
  unfold phase
  fun_prop

private theorem model_intervalIntegrable :
    IntervalIntegrable dampedHalfModel volume 0 Real.pi := by
  have h : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 Real.pi :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (h.mul_continuousOn (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-t)) [[0, Real.pi]])).congr_uIoo ?_
  rw [uIoo_of_le Real.pi_pos.le]
  intro t ht
  dsimp only
  rw [dampedHalfModel, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]

private def realSymbol (t : ℝ) : ℝ := (1 - (stepCharacteristic t).re)⁻¹

private theorem realSymbol_split (t : ℝ) : realSymbol t =
    positiveGreenRemainder t + greenDenominatorSlope⁻¹ * dampedHalfModel t := by
  unfold realSymbol positiveGreenRemainder dampedHalfModel
  ring

private theorem complexSymbol_eq (t : ℝ) :
    (1 - stepCharacteristic t)⁻¹ = (realSymbol t : ℂ) := by
  simp [realSymbol, stepCharacteristic, ← Complex.ofReal_one, ← Complex.ofReal_sub]

private theorem realSymbol_even {t : ℝ} (ht : |t| ≤ Real.pi) :
    realSymbol (-t) = realSymbol t := by
  simp [realSymbol, stepCharacteristic_even_on ht]

private theorem realSymbol_intervalIntegrable :
    IntervalIntegrable realSymbol volume 0 Real.pi := by
  rw [show realSymbol = _ from funext realSymbol_split]
  exact positiveGreenRemainder_intervalIntegrable.add
    (model_intervalIntegrable.const_mul greenDenominatorSlope⁻¹)

private theorem intervalIntegrable_phase_mul {a b : ℝ} {w : ℝ → ℝ}
    (h : IntervalIntegrable w volume a b) (k : ℝ) :
    IntervalIntegrable (fun t => (w t : ℂ) * phase k t) volume a b := by
  apply IntervalIntegrable.mul_continuousOn _ (continuous_phase k).continuousOn
  rw [intervalIntegrable_iff] at h ⊢
  exact Complex.ofRealCLM.integrable_comp h

private theorem symbolPhase_real_half (k : ℤ) :
    (SchroederAtoms.fourierCoeff (fun t => (1 - stepCharacteristic t)⁻¹) k).re =
      (∫ t in 0..Real.pi, (realSymbol t : ℂ) * phase k t).re / Real.pi := by
  let f := fun t : ℝ => (realSymbol t : ℂ) * phase k t
  have hneg : -Real.pi ≤ 0 := neg_nonpos.mpr Real.pi_pos.le
  have hs : IntervalIntegrable realSymbol volume (-Real.pi) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := realSymbol)).mp
      realSymbol_intervalIntegrable
    rw [neg_zero] at h
    refine h.symm.congr_uIoo ?_
    rw [uIoo_of_le hneg]
    intro t ht
    exact realSymbol_even (abs_le.mpr ⟨ht.1.le, ht.2.le.trans Real.pi_pos.le⟩)
  have h2 : IntervalIntegrable f volume (-Real.pi) 0 := intervalIntegrable_phase_mul hs k
  have h3 : IntervalIntegrable f volume 0 Real.pi := intervalIntegrable_phase_mul realSymbol_intervalIntegrable k
  have heven (t : ℝ) (ht : t ∈ [[0, Real.pi]]) : (f (-t)).re = (f t).re := by
    rw [uIcc_of_le Real.pi_pos.le] at ht
    have ha : |t| ≤ Real.pi := by simpa [abs_of_nonneg ht.1] using ht.2
    simp [f, phase, realSymbol_even ha, Complex.mul_re, Complex.mul_im, Complex.exp_re,
      mul_neg, Real.cos_neg]
  have he : (∫ t in -Real.pi..0, f t).re = (∫ t in 0..Real.pi, f t).re := by
    change Complex.reCLM (∫ t in -Real.pi..0, f t) =
      Complex.reCLM (∫ t in 0..Real.pi, f t)
    rw [← Complex.reCLM.intervalIntegral_comp_comm h2, ← Complex.reCLM.intervalIntegral_comp_comm h3]
    change (∫ t in -Real.pi..0, (f t).re) = ∫ t in 0..Real.pi, (f t).re
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi)
      (f := fun t => (f t).re)
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr heven
  have hphase (t : ℝ) : Complex.exp (Complex.I * (-(k : ℂ) * (t : ℂ))) = phase k t := by
    simp [phase]
  unfold SchroederAtoms.fourierCoeff
  simp_rw [complexSymbol_eq, hphase]
  change ((∫ t in -Real.pi..Real.pi, f t) / (2 * (Real.pi : ℂ))).re = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h2 h3,
    show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.add_re, he]
  field_simp [Real.pi_ne_zero]; ring

theorem greenFourier_real_even (k : ℤ) :
    (SchroederAtoms.fourierCoeff (fun t => (1 - stepCharacteristic t)⁻¹) (-k)).re =
      (SchroederAtoms.fourierCoeff (fun t => (1 - stepCharacteristic t)⁻¹) k).re := by
  rw [symbolPhase_real_half, symbolPhase_real_half]
  congr 1
  change Complex.reCLM (∫ t in 0..Real.pi, (realSymbol t : ℂ) * phase ((-k : ℤ) : ℝ) t) =
    Complex.reCLM (∫ t in 0..Real.pi, (realSymbol t : ℂ) * phase (k : ℝ) t)
  rw [← Complex.reCLM.intervalIntegral_comp_comm
    (intervalIntegrable_phase_mul realSymbol_intervalIntegrable (-k : ℤ)),
    ← Complex.reCLM.intervalIntegral_comp_comm
    (intervalIntegrable_phase_mul realSymbol_intervalIntegrable k)]
  apply intervalIntegral.integral_congr
  intro t _
  simp [phase, Complex.mul_re, Complex.mul_im, Complex.exp_re, neg_mul]

private theorem modelPhase_integrableOn {a : ℝ} (ha : 0 < a) (k : ℝ) :
    IntegrableOn (fun t => (dampedHalfModel t : ℂ) * phase k t) (Ioi a) := by
  refine ((integrableOn_exp_neg_Ioi a).const_mul (Real.sqrt a)⁻¹).mono' (by
    unfold phase dampedHalfModel
    fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hm : 0 ≤ dampedHalfModel t := by unfold dampedHalfModel; positivity
  simp only [phase, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [abs_of_nonneg hm, dampedHalfModel]
  gcongr
  exact ht.le

private theorem modelPhase_partial_eq (k : ℝ) :
    (∫ t in 0..Real.pi, (dampedHalfModel t : ℂ) * phase k t) =
      ((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ) -
        ∫ t in Ioi Real.pi, (dampedHalfModel t : ℂ) * phase k t := by
  let f := fun t : ℝ => (dampedHalfModel t : ℂ) * phase k t
  have hfull : (∫ t in Ioi 0, f t) =
      ((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ) := by
    rw [← integral_inv_sqrt_mul_cexp (by simp [Complex.mul_re] :
      0 < (1 + Complex.I * (k : ℂ)).re)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp [f, phase, dampedHalfModel]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  have hfin : IntervalIntegrable f volume 0 Real.pi :=
    intervalIntegrable_phase_mul model_intervalIntegrable k
  have htail : IntegrableOn f (Ioi Real.pi) := modelPhase_integrableOn Real.pi_pos k
  have hd : Disjoint (Ioc 0 Real.pi) (Ioi Real.pi) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2 hy).elim
  have hsum := setIntegral_union hd measurableSet_Ioi hfin.1 htail
  rw [Ioc_union_Ioi_eq_Ioi Real.pi_pos.le, hfull, ← intervalIntegral.integral_of_le Real.pi_pos.le] at hsum
  exact eq_sub_of_add_eq hsum.symm

private theorem symbolPhase_half_split (k : ℝ) :
    (∫ t in 0..Real.pi, (realSymbol t : ℂ) * phase k t) =
      (∫ t in 0..Real.pi, (positiveGreenRemainder t : ℂ) * phase k t) +
        (greenDenominatorSlope⁻¹ : ℝ) •
          (∫ t in 0..Real.pi, (dampedHalfModel t : ℂ) * phase k t) := by
  simp_rw [realSymbol_split, Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc]
  rw [intervalIntegral.integral_add (intervalIntegrable_phase_mul positiveGreenRemainder_intervalIntegrable k)
    ((intervalIntegrable_phase_mul model_intervalIntegrable k).const_mul _),
    intervalIntegral.integral_const_mul, Complex.real_smul]

theorem greenDenominatorSlope_pos : 0 < greenDenominatorSlope := by
  have hlo : 0 < SchroederAtoms.radius := SeparableSize.radius_bounds.1
  have hhi : SchroederAtoms.radius < 1 / 5 := SeparableSize.radius_bounds.2
  unfold greenDenominatorSlope
  exact Real.sqrt_pos.2 (by nlinarith)

/-- The actual Green mass differs from the exact Fourier transform of its
damped singular model by at most an inverse-frequency error. -/
theorem actualGreen_approximation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, k ≠ 0 →
      |SeparableSource.SchroederChildren.actualSkewGreen k -
        (((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ)).re /
          (Real.pi * greenDenominatorSlope)| ≤ C / |(k : ℝ)| := by
  obtain ⟨B, hB, hrem⟩ := positiveGreenRemainder_integral_le_inv
  let C := (B + greenDenominatorSlope⁻¹ * (2 * dampedHalfModel Real.pi)) / Real.pi
  have hs := greenDenominatorSlope_pos
  refine ⟨C, by unfold C dampedHalfModel; positivity, ?_⟩
  intro k hk
  have hk' : -(k : ℝ) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
  let R := ∫ t in 0..Real.pi, (positiveGreenRemainder t : ℂ) * phase k t
  let T := ∫ t in Ioi Real.pi, (dampedHalfModel t : ℂ) * phase k t
  have hR : ‖R‖ ≤ B / |(k : ℝ)| := by simpa [R, phase] using hrem (-(k : ℝ)) hk'
  have hT : ‖T‖ ≤ 2 * dampedHalfModel Real.pi / |(k : ℝ)| := by
    simpa [T, phase] using dampedHalfModel_tail_le_inv Real.pi_pos hk'
  have hG := congrArg Complex.re (SeparableSource.SchroederChildren.actualSkewGreen_eq_fourier k)
  rw [Complex.ofReal_re, symbolPhase_real_half, symbolPhase_half_split, modelPhase_partial_eq] at hG
  rw [hG]
  change |(R + greenDenominatorSlope⁻¹ • (_ - T)).re / Real.pi - _| ≤ _
  rw [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.sub_re]
  simp only [Complex.ofReal_intCast]
  rw [show
      (R.re + greenDenominatorSlope⁻¹ *
        ((((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ)).re - T.re)) / Real.pi -
        (((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ)).re /
          (Real.pi * greenDenominatorSlope) =
      (R.re - greenDenominatorSlope⁻¹ * T.re) / Real.pi by simp only [div_eq_mul_inv, mul_inv]; ring]
  rw [abs_div, abs_of_pos Real.pi_pos]
  have hr := (Complex.abs_re_le_norm R).trans hR
  have ht := (Complex.abs_re_le_norm T).trans hT
  have hn : |R.re - greenDenominatorSlope⁻¹ * T.re| ≤
      B / |(k : ℝ)| + greenDenominatorSlope⁻¹ * (2 * dampedHalfModel Real.pi / |(k : ℝ)|) := by
    calc
      _ ≤ |R.re| + |greenDenominatorSlope⁻¹ * T.re| := by
        simpa using abs_sub_le R.re 0 (greenDenominatorSlope⁻¹ * T.re)
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le)]
        exact add_le_add hr (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hs.le))
  refine (div_le_div_of_nonneg_right hn Real.pi_pos.le).trans_eq ?_
  dsimp [C]
  ring

end SchroederWalk

namespace SeparableSource.SchroederChildren

theorem actualSkewGreen_neg (k : ℤ) : actualSkewGreen (-k) = actualSkewGreen k := by
  have h (l : ℤ) := congrArg Complex.re (actualSkewGreen_eq_fourier l)
  simp only [Complex.ofReal_re] at h
  rw [h, h, SchroederWalk.greenFourier_real_even]

/-- At positive integer displacement, the critical Green mass has the
sharp half-power decay needed in the Boltzmann occupation moment method. -/
theorem actualSkewGreen_scale_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * actualSkewGreen (n : ℤ)) atTop
      (𝓝 (1 / (SchroederWalk.greenDenominatorSlope * Real.sqrt (2 * Real.pi)))) := by
  let g := SchroederWalk.greenDenominatorSlope
  let model := fun k : ℝ => (((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ)).re /
    (Real.pi * g)
  obtain ⟨C, _, hbound⟩ := SchroederWalk.actualGreen_approximation
  have hs : 0 < g := SchroederWalk.greenDenominatorSlope_pos
  have hmodel : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * model n) atTop
      (𝓝 (Real.sqrt (Real.pi / 2) / (Real.pi * g))) := by
    convert (SchroederWalk.damped_model_scale_tendsto.comp tendsto_natCast_atTop_atTop).div_const
      (Real.pi * g) using 1
    funext n
    simp [model, mul_div_assoc, one_div]
  have hsmall : Tendsto (fun n : ℕ => C * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul C
  have herror : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (actualSkewGreen (n : ℤ) - model n))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have h := hbound (k := (n : ℤ)) (by exact_mod_cast hn.ne')
    push_cast at h
    rw [abs_of_pos hn'] at h
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
    have he : Real.sqrt (n : ℝ) / n = (Real.sqrt (n : ℝ))⁻¹ := calc
      _ = Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hn'.le]
      _ = _ := by field_simp [(Real.sqrt_pos.2 hn').ne']
    calc
      _ = C * (Real.sqrt (n : ℝ) / n) := by ring
      _ = _ := by rw [he]
  have hl : Real.sqrt (Real.pi / 2) / (Real.pi * g) =
      1 / (g * Real.sqrt (2 * Real.pi)) := by
    have hh : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have he : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) = Real.pi := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
        show Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]
    field_simp [hs.ne', hh.ne', Real.pi_ne_zero]
    simpa only [mul_comm Real.pi 2] using he
  rw [← hl]
  convert hmodel.add herror using 1
  · funext n
    ring
  · simp

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.actualSkewGreen_scale_tendsto
#print axioms SeparableSource.SchroederChildren.actualSkewGreen_neg
