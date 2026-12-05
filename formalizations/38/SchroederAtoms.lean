import Mathlib

/-!
# Characteristic function for the item 38 side-size law

The critical quadratic equation identifies the boundary modulus of the
explicit Schröder series. The estimates use rational constants throughout.
-/

open Set MeasureTheory
open scoped Interval

noncomputable section

namespace SchroederAtoms

def radius : ℝ := 3 - 2 * Real.sqrt 2

def criticalMass : ℝ := 1 - Real.sqrt 2 / 2

def discriminant (z : ℂ) : ℂ := 1 - 6 * z + z ^ 2

/-- The explicit generating function, using the principal square root. -/
def sideSeries (z : ℂ) : ℂ := (1 + z - discriminant z ^ (1 / 2 : ℂ)) / 4

private theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private theorem sqrt_two_bounds : 7 / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 10 / 7 := by
  have h := sqrt_two_sq
  have h₀ := Real.sqrt_nonneg 2
  constructor
  · by_contra! hb
    nlinarith
  · by_contra! hb
    nlinarith

private theorem radius_bounds : 1 / 7 < radius ∧ radius < 1 / 5 := by
  obtain ⟨hl, hu⟩ := sqrt_two_bounds
  unfold radius
  constructor <;> linarith

private theorem critical_bounds : 1 / 4 < criticalMass ∧ criticalMass < 1 / 3 := by
  obtain ⟨hl, hu⟩ := sqrt_two_bounds
  unfold criticalMass
  constructor <;> linarith

private theorem critical_linear : 4 * criticalMass = 1 + radius := by
  unfold criticalMass radius
  ring

private theorem critical_quadratic : radius = 2 * criticalMass ^ 2 := by
  unfold criticalMass radius
  nlinarith [sqrt_two_sq]

theorem criticalMass_eq : criticalMass = 1 - 1 / Real.sqrt 2 := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  unfold criticalMass
  field_simp
  nlinarith [sqrt_two_sq]

private theorem sideSeries_zero : sideSeries 0 = 0 := by
  simp [sideSeries, discriminant]

private theorem sideSeries_equation (z : ℂ) :
    z * (1 - sideSeries z) = sideSeries z * (1 - 2 * sideSeries z) := by
  have hs : (discriminant z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = discriminant z := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  unfold sideSeries discriminant
  unfold discriminant at hs
  linear_combination hs / 8

private theorem critical_factor (r : ℝ) :
    radius * (1 - r) - r * (1 - 2 * r) = 2 * (criticalMass - r) ^ 2 := by
  have hl := critical_linear
  have hq := critical_quadratic
  linear_combination hl * r + hq

private theorem critical_factor_complex (q z : ℂ)
    (h : z * (1 - q) = q * (1 - 2 * q)) :
    ((radius : ℂ) - z) * (1 - q) = 2 * ((criticalMass : ℂ) - q) ^ 2 := by
  have hl : 4 * (criticalMass : ℂ) = 1 + (radius : ℂ) := mod_cast critical_linear
  have hq : (radius : ℂ) = 2 * (criticalMass : ℂ) ^ 2 := mod_cast critical_quadratic
  linear_combination -h + q * hl + hq

private theorem norm_sub_mul_sq (a b : ℝ) (q : ℂ) :
    ‖(a : ℂ) - (b : ℂ) * q‖ ^ 2 =
      (a - b * ‖q‖) ^ 2 + 2 * a * b * (‖q‖ - q.re) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sub_im, Complex.mul_im, add_zero]
  have h : ‖q‖ ^ 2 = q.re * q.re + q.im * q.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  linear_combination -b ^ 2 * h

private theorem norm_relation (q z : ℂ) (r : ℝ) (hr : r = ‖q‖)
    (h : z * (1 - q) = q * (1 - 2 * q)) :
    ‖z‖ ^ 2 * ((1 - r) ^ 2 + 2 * (r - q.re)) =
      r ^ 2 * ((1 - 2 * r) ^ 2 + 4 * (r - q.re)) := by
  have hn := congrArg (fun x : ℂ => ‖x‖ ^ 2) h
  simp only [norm_mul, mul_pow] at hn
  have h₁ := norm_sub_mul_sq 1 1 q
  have h₂ := norm_sub_mul_sq 1 2 q
  norm_num at h₁ h₂
  rw [h₁, h₂] at hn
  rw [hr]
  exact hn

private theorem radius_le_of_critical_norm (q z : ℂ) (hr : ‖q‖ = criticalMass)
    (h : z * (1 - q) = q * (1 - 2 * q)) : radius ≤ ‖z‖ := by
  obtain ⟨hs₀, hs₁⟩ := critical_bounds
  obtain ⟨hR₀, hR₁⟩ := radius_bounds
  have d₀ : 0 ≤ criticalMass - q.re := sub_nonneg.mpr (hr ▸ Complex.re_le_norm q)
  have hn := norm_relation q z criticalMass hr.symm h
  have hfac := critical_factor criticalMass
  have hgap : 0 ≤ 4 * criticalMass ^ 2 - 2 * radius ^ 2 := by
    have hR : 0 ≤ radius := by linarith
    have hR₂ := (sq_le_sq₀ hR (show (0 : ℝ) ≤ 1 / 5 by norm_num)).mpr hR₁.le
    have hs₂ := (sq_le_sq₀ (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by linarith)).mpr hs₀.le
    linarith
  have hp : radius * (1 - criticalMass) = criticalMass * (1 - 2 * criticalMass) := by
    nlinarith [hfac]
  have hps := congrArg (fun x : ℝ => x ^ 2) hp
  have hm : 0 < (1 - criticalMass) ^ 2 + 2 * (criticalMass - q.re) := by
    have hpos : 0 < 1 - criticalMass := by linarith
    positivity
  apply (sq_le_sq₀ (by linarith) (norm_nonneg _)).mp
  apply (le_of_mul_le_mul_right · hm)
  calc
    radius ^ 2 * ((1 - criticalMass) ^ 2 + 2 * (criticalMass - q.re)) ≤
        criticalMass ^ 2 * ((1 - 2 * criticalMass) ^ 2 + 4 * (criticalMass - q.re)) := by
      nlinarith [hps, mul_nonneg hgap d₀]
    _ = ‖z‖ ^ 2 * ((1 - criticalMass) ^ 2 + 2 * (criticalMass - q.re)) := hn.symm

private theorem discriminant_re_nonneg {z : ℂ} (hz : ‖z‖ ≤ radius) :
    0 ≤ (discriminant z).re := by
  have hR : radius ≤ 1 / 5 := radius_bounds.2.le
  have hr₀ := norm_nonneg z
  have hz₀ := Complex.re_le_norm z
  have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hp : 1 - 6 * radius + radius ^ 2 = 0 := by
    unfold radius
    nlinarith [sqrt_two_sq]
  have him : z.im ^ 2 ≤ (‖z‖ - z.re) * (‖z‖ + z.re) := by
    nlinarith
  have hre : -‖z‖ ≤ z.re := (abs_le.mp (Complex.abs_re_le_norm z)).1
  unfold discriminant
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz₀) (show 0 ≤ 6 - 2 * (‖z‖ + z.re) by linarith),
    mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 6 - radius - ‖z‖ by linarith)]

private theorem sideSeries_continuousOn :
    ContinuousOn sideSeries {z : ℂ | ‖z‖ ≤ radius} := by
  intro z hz
  have hpoly : Continuous discriminant := by unfold discriminant; fun_prop
  have hsqrt := Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (discriminant_re_nonneg hz))
    (show 0 < ((1 / 2 : ℂ)).re by norm_num [Complex.div_re])
  unfold sideSeries
  exact (((continuousAt_const.add continuousAt_id).sub
    (hsqrt.comp hpoly.continuousAt)).div_const _).continuousWithinAt

theorem sideSeries_norm_le {z : ℂ} (hz : ‖z‖ ≤ radius) :
    ‖sideSeries z‖ ≤ criticalMass := by
  by_contra! h
  let f : ℝ → ℝ := fun t => ‖sideSeries ((t : ℂ) * z)‖
  have hrad {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖(t : ℂ) * z‖ ≤ radius := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
  have hc : ContinuousOn f (Icc 0 1) := by
    have hc₀ : Continuous (fun t : ℝ => (t : ℂ) * z) := by fun_prop
    exact (sideSeries_continuousOn.comp hc₀.continuousOn (fun _ ht => hrad ht)).norm
  have h₀ : f 0 = 0 := by simp [f, sideSeries_zero]
  have h₁ : f 1 = ‖sideSeries z‖ := by simp [f]
  obtain ⟨t, ht, htf⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hc
    (show criticalMass ∈ Icc (f 0) (f 1) by rw [h₀, h₁]; exact ⟨by linarith [critical_bounds.1], h.le⟩)
  have ht₁ : t < 1 := lt_of_le_of_ne ht.2 (fun e => by rw [e, h₁] at htf; linarith)
  have hq := radius_le_of_critical_norm _ _ htf (sideSeries_equation _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at hq
  have hRp : 0 < radius := by linarith [radius_bounds.1]
  have hlt : t * ‖z‖ < radius := calc
    t * ‖z‖ ≤ t * radius := mul_le_mul_of_nonneg_left hz ht.1
    _ < radius := mul_lt_of_lt_one_left hRp ht₁
  exact hlt.not_ge hq

/-- The boundary loss for the explicit generating function. -/
theorem sideSeries_boundary_loss {z : ℂ} (hz : ‖z‖ = radius) :
    ‖(radius : ℂ) - z‖ ≤ 160 * (criticalMass - ‖sideSeries z‖) ^ 2 := by
  let q := sideSeries z
  let r := ‖q‖
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hr₁ : r ≤ criticalMass := sideSeries_norm_le hz.le
  have hd : 0 ≤ r - q.re := sub_nonneg.mpr (Complex.re_le_norm _)
  obtain ⟨hs₀, hs₁⟩ := critical_bounds
  obtain ⟨hR₀, hR₁⟩ := radius_bounds
  have hsn : 0 ≤ criticalMass := by linarith
  have hRn : 0 ≤ radius := by linarith
  change ‖(radius : ℂ) - z‖ ≤ 160 * (criticalMass - r) ^ 2
  by_cases hr : r ≤ 1 / 5
  · have hgap : 1 / 20 ≤ criticalMass - r := by linarith
    have hnorm := norm_sub_le (radius : ℂ) z
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hRn] at hnorm
    have hsq := (sq_le_sq₀ (show (0 : ℝ) ≤ 1 / 20 by norm_num) (by linarith)).mpr hgap
    nlinarith
  have hr' : 1 / 5 < r := lt_of_not_ge hr
  have hn := norm_relation q z r rfl (sideSeries_equation z)
  rw [hz] at hn
  have hbalance : (4 * r ^ 2 - 2 * radius ^ 2) * (r - q.re) =
      (2 * (criticalMass - r) ^ 2) * (radius * (1 - r) + r * (1 - 2 * r)) := by
    rw [← critical_factor r]
    linear_combination -hn
  have hf₀ : 2 / 25 ≤ 4 * r ^ 2 - 2 * radius ^ 2 := by
    have hr₂ := (sq_le_sq₀ (show (0 : ℝ) ≤ 1 / 5 by norm_num) hr₀).mpr hr'.le
    have hR₂ := (sq_le_sq₀ hRn (show (0 : ℝ) ≤ 1 / 5 by norm_num)).mpr hR₁.le
    linarith
  have hf₁ : radius * (1 - r) + r * (1 - 2 * r) ≤ 1 := by
    nlinarith [mul_nonneg hRn hr₀, sq_nonneg r]
  have hd' : r - q.re ≤ 25 * (criticalMass - r) ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hf₀ hd
    have h₂ := mul_le_mul_of_nonneg_left hf₁ (by positivity : 0 ≤ 2 * (criticalMass - r) ^ 2)
    rw [← hbalance] at h₂
    linarith
  have hsq : ‖(criticalMass : ℂ) - q‖ ^ 2 ≤ 18 * (criticalMass - r) ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 2 * criticalMass)
    have h₂ := mul_le_mul_of_nonneg_right (show 50 * criticalMass ≤ 17 by linarith)
      (sq_nonneg (criticalMass - r))
    have he := norm_sub_mul_sq criticalMass 1 q
    norm_num at he
    change ‖(criticalMass : ℂ) - q‖ ^ 2 = (criticalMass - r) ^ 2 +
        2 * criticalMass * (r - q.re) at he
    nlinarith only [he, h₁, h₂]
  have hprod := congrArg (fun x : ℂ => ‖x‖)
    (critical_factor_complex q z (sideSeries_equation z))
  have hprod' : ‖(radius : ℂ) - z‖ * ‖1 - q‖ = 2 * ‖(criticalMass : ℂ) - q‖ ^ 2 := by
    simpa only [norm_mul, norm_pow, Complex.norm_ofNat] using hprod
  have hlo : (2 : ℝ) / 3 ≤ ‖1 - q‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one] at htri
    change 1 - r ≤ ‖1 - q‖ at htri
    linarith
  have hleft := mul_le_mul_of_nonneg_left hlo (norm_nonneg ((radius : ℂ) - z))
  rw [hprod'] at hleft
  nlinarith [sq_nonneg (criticalMass - r)]

def characteristic (t : ℝ) : ℂ :=
  sideSeries ((radius : ℂ) * Complex.exp (Complex.I * t)) / (criticalMass : ℂ)

private theorem norm_radius_exp (t : ℝ) :
    ‖(radius : ℂ) * Complex.exp (Complex.I * t)‖ = radius := by
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [radius_bounds.1])]

private theorem chord_lower {t : ℝ} (ht : |t| ≤ Real.pi) :
    |t| / 14 ≤ ‖(radius : ℂ) - (radius : ℂ) * Complex.exp (Complex.I * t)‖ := by
  have hR : 0 ≤ radius := by linarith [radius_bounds.1]
  have he : (radius : ℂ) - (radius : ℂ) * Complex.exp (Complex.I * t) =
      (radius : ℂ) * -(Complex.exp (Complex.I * t) - 1) := by ring
  rw [he, norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hJordan := Real.mul_abs_le_abs_sin (x := t / 2) (by
    rwa [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_div_iff_of_pos_right (by norm_num)])
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hJordan
  have hpi : 0 < Real.pi := Real.pi_pos
  have hJordan' : |t| ≤ Real.pi * |Real.sin (t / 2)| := by
    field_simp at hJordan
    exact hJordan
  have h₁ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (Real.sin (t / 2)))
  have h₂ := mul_le_mul_of_nonneg_right radius_bounds.1.le (abs_nonneg (Real.sin (t / 2)))
  linarith

/-- A numerical square-root loss for the exact characteristic function on
one full period. -/
theorem characteristic_norm_le {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖characteristic t‖ ≤ 1 - Real.sqrt |t| / 64 := by
  let z := (radius : ℂ) * Complex.exp (Complex.I * t)
  let gap := criticalMass - ‖sideSeries z‖
  have hsz : 0 < criticalMass := by linarith [critical_bounds.1]
  have hg₀ : 0 ≤ gap := sub_nonneg.mpr (sideSeries_norm_le (norm_radius_exp t).le)
  have hnorm := sideSeries_boundary_loss (norm_radius_exp t)
  have hchord := chord_lower ht
  have hsq : (Real.sqrt |t| / 64) ^ 2 ≤ gap ^ 2 := by
    have ht₀ := Real.sq_sqrt (abs_nonneg t)
    change ‖(radius : ℂ) - z‖ ≤ 160 * gap ^ 2 at hnorm
    nlinarith [sq_nonneg gap]
  have hgap := (sq_le_sq₀ (by positivity) hg₀).mp hsq
  have hscale := mul_le_mul_of_nonneg_right critical_bounds.2.le
    (by positivity : 0 ≤ Real.sqrt |t| / 64)
  unfold characteristic
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsz]
  change ‖sideSeries z‖ / criticalMass ≤ 1 - Real.sqrt |t| / 64
  apply (div_le_iff₀ hsz).mpr
  change ‖sideSeries z‖ ≤ (1 - Real.sqrt |t| / 64) * criticalMass
  dsimp [gap] at hgap
  nlinarith [Real.sqrt_nonneg |t|]

theorem continuous_characteristic : Continuous characteristic := by
  have hc : Continuous (fun t : ℝ => (radius : ℂ) * Complex.exp (Complex.I * t)) := by
    fun_prop
  exact continuousOn_univ.mp
    ((sideSeries_continuousOn.comp hc.continuousOn (fun t _ => (norm_radius_exp t).le)).div_const _)

private theorem integral_exp_sqrt_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ t in 0..b, Real.exp (-a * Real.sqrt t)) ≤ 2 / a ^ 2 := by
  let F := fun t : ℝ => -2 / a ^ 2 * (1 + a * Real.sqrt t) * Real.exp (-a * Real.sqrt t)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hE : Continuous (fun t : ℝ => Real.exp (-a * Real.sqrt t)) := by fun_prop
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) :
      HasDerivAt F (Real.exp (-a * Real.sqrt t)) t := by
    have hd := Real.hasDerivAt_sqrt ht.1.ne'
    have h₁ := ((hd.const_mul a).const_add 1).const_mul (-2 / a ^ 2)
    have h₂ := (hd.const_mul (-a)).exp
    refine (h₁.mul h₂).congr_deriv ?_
    have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht.1).ne'
    field_simp [ha.ne', hs]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hF.continuousOn hderiv
    (hE.intervalIntegrable _ _)]
  have hFb : F b ≤ 0 := by
    dsimp [F]
    have h₁ : -2 / a ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg a)
    have h₂ : 0 ≤ 1 + a * Real.sqrt b := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h₁ h₂) (Real.exp_pos _).le
  have hF₀ : F 0 = -2 / a ^ 2 := by simp [F]
  simpa only [hF₀, neg_div, sub_neg_eq_add, zero_add] using add_le_add_left hFb (2 / a ^ 2)

private theorem integral_exp_sqrt_abs_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ t in -b..b, Real.exp (-a * Real.sqrt |t|)) ≤ 4 / a ^ 2 := by
  let G := fun t : ℝ => Real.exp (-a * Real.sqrt |t|)
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hright : (∫ t in 0..b, G t) = ∫ t in 0..b, Real.exp (-a * Real.sqrt t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hb
    intro t ht
    simp [G, abs_of_nonneg ht.1.le]
  have hleft : (∫ t in -b..0, G t) = ∫ t in 0..b, G t := by
    simpa [G] using (intervalIntegral.integral_comp_neg (f := G) (a := 0) (b := b)).symm
  change (∫ t in -b..b, G t) ≤ 4 / a ^ 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable (-b) 0) (hG.intervalIntegrable 0 b), hleft, hright]
  have hi := integral_exp_sqrt_le ha hb
  exact (add_le_add hi hi).trans_eq (by ring)

private theorem fourier_pow_norm_le (K : ℝ) (φ : ℝ → ℂ)
    (hφ : ∀ t : ℝ, |t| ≤ Real.pi → ‖φ t‖ ≤ 1 - Real.sqrt |t| / K)
    (H : ℕ) {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖φ t ^ H‖ ≤ Real.exp (-(H : ℝ) / K * Real.sqrt |t|) := by
  have hexp := Real.add_one_le_exp (-(Real.sqrt |t| / K))
  have hb : ‖φ t‖ ≤ Real.exp (-(Real.sqrt |t| / K)) := by
    linarith [hφ t ht]
  calc
    ‖φ t ^ H‖ = ‖φ t‖ ^ H := norm_pow _ _
    _ ≤ Real.exp (-(Real.sqrt |t| / K)) ^ H := pow_le_pow_left₀ (norm_nonneg _) hb _
    _ = Real.exp (-(H : ℝ) / K * Real.sqrt |t|) := by rw [← Real.exp_nat_mul]; congr 1; ring

def fourierCoeff (φ : ℝ → ℂ) (k : ℤ) : ℂ :=
  (∫ t in -Real.pi..Real.pi, φ t * Complex.exp (Complex.I * (-(k : ℂ) * t))) /
    (2 * (Real.pi : ℂ))

theorem fourierCoeff_norm_le (K : ℝ) (hK : 0 < K) (φ : ℝ → ℂ) (hcont : Continuous φ)
    (hφ : ∀ t : ℝ, |t| ≤ Real.pi → ‖φ t‖ ≤ 1 - Real.sqrt |t| / K)
    (H : ℕ) (hH : 0 < H) (k : ℤ) :
    ‖fourierCoeff (fun t => φ t ^ H) k‖ ≤ (4*K^2) / (H : ℝ)^2 := by
  let f := fun t : ℝ => φ t ^ H * Complex.exp (Complex.I * (-(k : ℂ) * t))
  let g := fun t : ℝ => Real.exp (-(H : ℝ) / K * Real.sqrt |t|)
  have hf : Continuous f := by
    dsimp [f]
    exact (hcont.pow _).mul (by fun_prop)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have ha : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hnorm : ‖∫ t in -Real.pi..Real.pi, f t‖ ≤ ∫ t in -Real.pi..Real.pi, g t := by
    refine (intervalIntegral.norm_integral_le_integral_norm ha).trans
      (intervalIntegral.integral_mono_on ha (hf.norm.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _) fun t ht => ?_)
    have he : Complex.I * (-(k : ℂ) * (t : ℂ)) = Complex.I * ((-(k : ℝ) * t : ℝ) : ℂ) := by
      push_cast
      ring
    dsimp [f, g]
    rw [norm_mul, he, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact fourier_pow_norm_le K φ hφ H (abs_le.mpr ht)
  have hb : (∫ t in -Real.pi..Real.pi, g t) ≤ (4*K^2) / (H : ℝ) ^ 2 := by
    have hh : 0 < (H : ℝ) / K := by positivity
    have hG := integral_exp_sqrt_abs_le hh Real.pi_pos.le
    have he : (4 : ℝ) / ((H : ℝ) / K) ^ 2 = (4*K^2) / (H : ℝ) ^ 2 := by
      have hn : (H : ℝ) ≠ 0 := by positivity
      field_simp
    simpa only [g, he, neg_div] using hG
  have hpi : 1 ≤ ‖2 * (Real.pi : ℂ)‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hnorm₀ := norm_nonneg (∫ t in -Real.pi..Real.pi, f t)
  unfold fourierCoeff
  rw [norm_div]
  exact (div_le_self hnorm₀ hpi).trans (hnorm.trans hb)

/-- Fourier coefficient for the sum of H independent critical side sizes. -/
def atom (H : ℕ) (k : ℤ) : ℂ := fourierCoeff (fun t => characteristic t ^ H) k

theorem atom_norm_le (H : ℕ) (hH : 0 < H) (k : ℤ) :
    ‖atom H k‖ ≤ 16384 / (H : ℝ) ^ 2 := by
  simpa only [atom, show (4:ℝ)*64^2 = 16384 by norm_num] using
    fourierCoeff_norm_le 64 (by norm_num) characteristic continuous_characteristic
      (fun _ h => characteristic_norm_le h) H hH k

def mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (Complex.I * ((k : ℂ) * t))

theorem norm_mode (k : ℤ) (t : ℝ) : ‖mode k t‖ = 1 := by
  unfold mode
  simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using
    Complex.norm_exp_I_mul_ofReal ((k : ℝ) * t)

private theorem integral_mode (k : ℤ) :
    (∫ t in -Real.pi..Real.pi, mode k t) = if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst k
    simp [mode, two_mul]
  unfold mode
  simp_rw [← mul_assoc]
  rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk))]
  have hn (x : ℝ) : Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hn, hn, Complex.exp_mul_I, Complex.exp_mul_I]
  simp [Complex.sin_int_mul_pi]

/-- Fourier inversion for an absolutely summable integer law whose
characteristic function is the stated power of the explicit side-size
characteristic function. -/
theorem fourierCoeff_eq_of_hasSum (φ : ℝ → ℂ) (k : ℤ) (p : ℤ → ℂ)
    (hp : Summable (fun j => ‖p j‖))
    (hchar : ∀ t : ℝ, HasSum (fun j => p j * mode j t) (φ t)) :
    fourierCoeff φ k = p k := by
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  let F := fun (j : ℤ) (t : ℝ) => p j * mode (j - k) t
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hF (j : ℤ) : Continuous (F j) := by dsimp [F, mode]; fun_prop
  have hwrap (t : ℝ) :
      (∑' j, F j t) = φ t * mode (-k) t := by
    have hterm (j : ℤ) : p j * mode j t * mode (-k) t = F j t := by
      dsimp [F, mode]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simpa only [hterm] using ((hchar t).mul_right (mode (-k) t)).tsum_eq
  have hsum : Summable (fun j : ℤ => ∫ t, ‖F j t‖ ∂μ) := by
    simp_rw [F, norm_mul, norm_mode, mul_one, integral_const, smul_eq_mul]
    exact hp.mul_left _
  have hFi (j : ℤ) : Integrable (F j) μ := by
    exact (hF j).intervalIntegrable (-Real.pi) Real.pi |>.1
  have hi := integral_tsum_of_summable_integral_norm hFi hsum
  simp_rw [hwrap] at hi
  have hj (j : ℤ) : (∫ t, F j t ∂μ) = if j = k then p k * (2 * (Real.pi : ℂ)) else 0 := by
    change (∫ t in Ioc (-Real.pi) Real.pi, F j t) = _
    rw [← intervalIntegral.integral_of_le hle]
    dsimp [F]
    rw [intervalIntegral.integral_const_mul, integral_mode]
    by_cases h : j = k
    · subst j
      simp
    · simp [h, sub_ne_zero.mpr h]
  simp_rw [hj] at hi
  classical
  rw [tsum_eq_single k (fun j hj => if_neg hj), if_pos rfl] at hi
  change p k * (2 * (Real.pi : ℂ)) =
    ∫ t in Ioc (-Real.pi) Real.pi, φ t * mode (-k) t at hi
  rw [← intervalIntegral.integral_of_le hle] at hi
  unfold fourierCoeff
  have he (t : ℝ) : Complex.exp (Complex.I * (-(k : ℂ) * t)) = mode (-k) t := by
    simp [mode]
  simp_rw [he]
  rw [← hi, mul_div_cancel_right₀]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')

theorem atom_eq_of_hasSum (H : ℕ) (k : ℤ) (p : ℤ → ℂ)
    (hp : Summable (fun j => ‖p j‖))
    (hchar : ∀ t : ℝ, HasSum (fun j => p j * mode j t) (characteristic t ^ H)) :
    atom H k = p k :=
  fourierCoeff_eq_of_hasSum _ k p hp hchar

theorem law_atom_norm_le (H : ℕ) (hH : 0 < H) (k : ℤ) (p : ℤ → ℂ)
    (hp : Summable (fun j => ‖p j‖))
    (hchar : ∀ t : ℝ, HasSum (fun j => p j * mode j t) (characteristic t ^ H)) :
    ‖p k‖ ≤ 16384 / (H : ℝ) ^ 2 := by
  rw [← atom_eq_of_hasSum H k p hp hchar]
  exact atom_norm_le H hH k

end SchroederAtoms

#print axioms SchroederAtoms.characteristic_norm_le
#print axioms SchroederAtoms.atom_norm_le
#print axioms SchroederAtoms.law_atom_norm_le
