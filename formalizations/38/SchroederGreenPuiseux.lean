import SchroederGreenFourier

/-! The actual skew characteristic has a square-root zero at the origin.
Using `t = u^2` on positive angles exposes its analytic branch and its
exact first-order coefficient. -/

noncomputable section
open Filter Complex Set
open scoped ComplexConjugate Topology

namespace SchroederWalk
open SchroederAtoms

def greenDenominatorSlope : ℝ := Real.sqrt (1 - radius ^ 2)

private theorem rad_sq_lt_one : radius ^ 2 < 1 := by
  have h₁ := SeparableSize.radius_bounds.1
  have h₂ := SeparableSize.radius_bounds.2
  change 0 < radius at h₁
  change radius < 1 / 5 at h₂
  nlinarith [mul_nonneg h₁.le (show 0 ≤ 1 / 5 - radius by linarith)]

private theorem rad_identity : 1 + radius ^ 2 = 6 * radius := by
  unfold radius
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem mass_linear : (1 + radius) / 4 = criticalMass := by
  unfold radius criticalMass
  ring

private theorem mass_gap_sq : (1 - criticalMass) ^ 2 = 1 / 2 := by
  unfold criticalMass
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem mass_ne_zero : criticalMass ≠ 0 := by
  unfold criticalMass
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

private theorem scale_positive : 0 < greenDenominatorSlope :=
  Real.sqrt_pos.2 (sub_pos.mpr rad_sq_lt_one)

private theorem half_scale : Real.sqrt ((1 - radius ^ 2) / 2) =
    greenDenominatorSlope * (1 - criticalMass) := by
  have hp : 0 ≤ 1 - criticalMass := by
    unfold criticalMass
    linarith [Real.sqrt_nonneg 2]
  unfold greenDenominatorSlope
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hp)).mp
  rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr rad_sq_lt_one.le) (by norm_num)),
    mul_pow, Real.sq_sqrt (sub_nonneg.mpr rad_sq_lt_one.le), mass_gap_sq]
  ring

/-- The actual characteristic denominator extends analytically in `u`
on the side `t = u^2`, with derivative `sqrt(1-R²)` at zero. -/
theorem actual_green_denominator_right_analytic :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧ HasDerivAt F greenDenominatorSlope 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, 1 - (stepCharacteristic (u ^ 2)).re = F u := by
  let e := fun z : ℂ => Complex.exp (I * z)
  have hea : AnalyticAt ℂ e 0 := by unfold e; fun_prop
  have hed : HasDerivAt e I 0 := by
    simpa [e, Function.comp_def] using
      (Complex.hasDerivAt_exp (I * 0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul I)
  have ho : AnalyticAt ℂ (fun z => 1 - e z) 0 := analyticAt_const.sub hea
  obtain ⟨a, ha, ha₀, hef⟩ := analytic_first_order_factor ho
  have ha₀' : a 0 = -I := by rw [ha₀, hed.const_sub (1 : ℂ) |>.deriv]
  have hef' : ∀ᶠ z : ℂ in 𝓝 0, 1 - e z = z * a z := by
    simpa [e] using hef
  have hz : AnalyticAt ℂ (fun z : ℂ => z ^ 2) 0 := by fun_prop
  have haz : AnalyticAt ℂ (fun z : ℂ => a (z ^ 2)) 0 := ha.fun_comp_of_eq hz (by norm_num)
  have hez : AnalyticAt ℂ (fun z : ℂ => e (z ^ 2)) 0 := hea.fun_comp_of_eq hz (by norm_num)
  let B := fun z : ℂ => a (z ^ 2) * (1 - (radius : ℂ) ^ 2 * e (z ^ 2))
  have hBa : AnalyticAt ℂ B 0 := haz.mul (analyticAt_const.sub (analyticAt_const.mul hez))
  have hB₀ : B 0 = -I * ((1 - radius ^ 2 : ℝ) : ℂ) := by
    simp [B, e, ha₀']
  have hBi : (B 0).im < 0 := by
    rw [hB₀, Complex.mul_im]
    simpa only [neg_re, neg_im, I_re, I_im, neg_zero, ofReal_im, ofReal_re, mul_zero,
      zero_add, neg_mul, one_mul] using neg_lt_zero.mpr (sub_pos.mpr rad_sq_lt_one)
  have hslit : B 0 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hBi.ne)
  let rootB := fun z : ℂ => B z ^ (2⁻¹ : ℂ)
  have hrootB : AnalyticAt ℂ rootB 0 := hBa.cpow analyticAt_const hslit
  let Q := fun z : ℂ => (1 + (radius : ℂ) * e (z ^ 2) - z * rootB z) / 4
  have hQa : AnalyticAt ℂ Q 0 :=
    ((analyticAt_const.add (analyticAt_const.mul hez)).sub (analyticAt_id.mul hrootB)).div
      analyticAt_const (by norm_num)
  have hQ₀ : Q 0 = (criticalMass : ℂ) := by
    simpa [Q, e] using congrArg Complex.ofReal mass_linear
  have hQd : HasDerivAt Q (-(rootB 0) / 4) 0 := by
    have he' : HasDerivAt (fun z : ℂ => e (z ^ 2)) 0 0 := by
      have hd : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
      have hE : HasDerivAt e I ((fun z : ℂ => z ^ 2) 0) := by simpa using hed
      simpa [Function.comp_def] using hE.comp 0 hd
    have hprod := (hasDerivAt_id (0 : ℂ)).mul hrootB.differentiableAt.hasDerivAt
    simpa [Q] using (((he'.const_mul (radius : ℂ)).const_add (1 : ℂ)).sub hprod).div_const 4
  have hrootRe : (rootB 0).re = Real.sqrt ((1 - radius ^ 2) / 2) := by
    unfold rootB
    rw [Complex.cpow_inv_two_re, hB₀, Complex.mul_re, norm_mul]
    simp only [norm_neg, norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr rad_sq_lt_one), one_mul, neg_re, I_re, neg_im, I_im,
      ofReal_re, ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero, add_zero]
  have hQr : HasDerivAt (fun u : ℝ => (Q u).re) (-(rootB 0).re / 4) 0 := by
    have he : (-(rootB 0) / 4).re = -(rootB 0).re / 4 := by
      change (-(rootB 0) / ((4 : ℝ) : ℂ)).re = _
      rw [Complex.div_ofReal_re, Complex.neg_re]
    rw [← he]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hQd.comp_ofReal
  have hQi : HasDerivAt (fun u : ℝ => (Q u).im) (-(rootB 0) / 4).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hQd.comp_ofReal
  let L := fun u : ℝ => (1 - (Q u).re) ^ 2 + (Q u).im ^ 2
  have hLa : AnalyticAt ℝ L 0 := by
    have hRe := hQa.re_ofReal
    have hIm := hQa.im_ofReal
    unfold L
    fun_prop
  have hL₀ : L 0 = 1 / 2 := by simpa [L, hQ₀] using mass_gap_sq
  have hLd : HasDerivAt L (greenDenominatorSlope / 4) 0 := by
    have hQ₀' : Q ((0 : ℝ) : ℂ) = (criticalMass : ℂ) := hQ₀
    refine (((hQr.const_sub 1).pow 2).add (hQi.pow 2)).congr_deriv ?_
    simp only [hQ₀', ofReal_re, ofReal_im, Nat.cast_ofNat, Nat.reduceSub, pow_one, hrootRe, half_scale]
    linear_combination (greenDenominatorSlope / 2) * mass_gap_sq
  let F := fun u : ℝ => 2 - (L u)⁻¹
  have hF : AnalyticAt ℝ F 0 := analyticAt_const.sub (hLa.inv (by simp [hL₀]))
  have hFd : HasDerivAt F greenDenominatorSlope 0 := by
    refine ((hLd.inv (by simp [hL₀])).const_sub 2).congr_deriv ?_
    rw [hL₀]
    ring
  refine ⟨F, hF, by norm_num [F, hL₀], hFd, ?_⟩
  have ht : Tendsto (fun u : ℝ => (u : ℂ) ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => (u : ℂ) ^ 2) := Complex.continuous_ofReal.pow 2
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hecomp := ht.eventually hef'
  have hBneg : ∀ᶠ u : ℝ in 𝓝 0, (B u).im < 0 := hBa.im_ofReal.continuousAt.tendsto.eventually_lt_const hBi
  filter_upwards [hecomp.filter_mono nhdsWithin_le_nhds, hBneg.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u heu hBu hu
  change 0 < u at hu
  let z := (radius : ℂ) * e ((u : ℂ) ^ 2)
  have hDis : discriminant z = (u : ℂ) ^ 2 * B u := by
    have hR := congrArg Complex.ofReal rad_identity
    push_cast at hR
    calc
      _ = (1 - e ((u : ℂ) ^ 2)) * (1 - (radius : ℂ) ^ 2 * e ((u : ℂ) ^ 2)) := by
        unfold discriminant z
        linear_combination e ((u : ℂ) ^ 2) * hR
      _ = _ := by rw [heu]; dsimp [B]; ring
  have hScaleRoot : discriminant z ^ (1 / 2 : ℂ) = (u : ℂ) * rootB u := by
    rw [hDis, show (1 / 2 : ℂ) = 2⁻¹ by norm_num, ← Complex.ofReal_pow]
    change (((u ^ 2 : ℝ) : ℂ) * B u) ^ (2⁻¹ : ℂ) = (u : ℂ) * (B u ^ (2⁻¹ : ℂ))
    have hreal : (0 : ℝ) ≤ u ^ 2 := sq_nonneg _
    have him : (((u ^ 2 : ℝ) : ℂ) * B u).im < 0 := by
      simp only [Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hu) hBu
    have hre : (((u ^ 2 : ℝ) : ℂ) * B u).re = u ^ 2 * (B u).re := by
      simp only [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hnorm : ‖((u ^ 2 : ℝ) : ℂ) * B u‖ = u ^ 2 * ‖B u‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hreal]
    apply Complex.ext
    · rw [Complex.mul_re]
      simp only [Complex.cpow_inv_two_re, hre, hnorm, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rw [show (u ^ 2 * ‖B u‖ + u ^ 2 * (B ↑u).re) / 2 =
        u ^ 2 * ((‖B u‖ + (B ↑u).re) / 2) by ring, Real.sqrt_mul hreal, Real.sqrt_sq hu.le]
    · rw [Complex.mul_im]
      simp only [Complex.cpow_inv_two_im_eq_neg_sqrt him, Complex.cpow_inv_two_im_eq_neg_sqrt hBu,
        hre, hnorm, ofReal_re, ofReal_im, zero_mul, add_zero]
      rw [show (u ^ 2 * ‖B u‖ - u ^ 2 * (B ↑u).re) / 2 =
        u ^ 2 * ((‖B u‖ - (B ↑u).re) / 2) by ring, Real.sqrt_mul hreal, Real.sqrt_sq hu.le, mul_neg]
  have hQ : sideSeries z = Q u := by rw [sideSeries, hScaleRoot]
  have hb : (criticalMass : ℂ) * characteristic (u ^ 2) = Q u := by
    rw [characteristic, ← hQ]
    have hz' : z = (radius : ℂ) * Complex.exp (I * ((u ^ 2 : ℝ) : ℂ)) := by
      dsimp [z, e]
      rw [Complex.ofReal_pow]
    rw [← hz']
    field_simp [Complex.ofReal_ne_zero.mpr mass_ne_zero]
  change 1 - (((1 / ‖1 - (criticalMass : ℂ) * characteristic (u ^ 2)‖ ^ 2 - 1 : ℝ) : ℂ)).re = _
  rw [hb, Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
  unfold F L
  rw [one_div, neg_mul_neg]
  ring_nf

theorem actual_green_remainder_right_analytic :
    ∃ remainder : ℝ → ℝ, AnalyticAt ℝ remainder 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0,
        (1 - (stepCharacteristic (u ^ 2)).re)⁻¹ -
          greenDenominatorSlope⁻¹ * u⁻¹ * Real.exp (-u ^ 2) = remainder u := by
  obtain ⟨F, hFa, hF₀, hFderiv, hF⟩ := actual_green_denominator_right_analytic
  obtain ⟨g, hga, hg⟩ := green_resolvent_remainder_analytic hFa hF₀ hFderiv scale_positive.ne'
  refine ⟨g, hga, ?_⟩
  filter_upwards [hF, hg] with u hu hg'
  rw [hu, hg']

private theorem rad_sq_lt_third : radius ^ 2 < 1 / 3 := by
  have h₁ := SeparableSize.radius_bounds.1
  have h₂ := SeparableSize.radius_bounds.2
  change 0 < radius at h₁
  change radius < 1 / 5 at h₂
  nlinarith [mul_nonneg h₁.le (show 0 ≤ 1 / 5 - radius by linarith)]

private def boundaryPoint (z : ℂ) : ℂ := (radius : ℂ) * Complex.exp (I * z)

private theorem discriminant_boundary_re_pos {t : ℝ} (ht : |t| ≤ Real.pi) (h₀ : t ≠ 0) :
    0 < (discriminant (boundaryPoint t)).re := by
  have hc₀ := Real.cos_le_one t
  have ht₁ := (abs_le.mp ht).1
  have ht₂ := (abs_le.mp ht).2
  have hc : Real.cos t < 1 := lt_of_le_of_ne hc₀ (fun h =>
    h₀ ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 h))
  have hboundaryRe (t : ℝ) : (boundaryPoint t).re = radius * Real.cos t := by
    simp [boundaryPoint, Complex.mul_re, Complex.mul_im, Complex.exp_re]
  have hboundaryIm (t : ℝ) : (boundaryPoint t).im = radius * Real.sin t := by
    simp [boundaryPoint, Complex.mul_re, Complex.mul_im, Complex.exp_im]
  have hD : (discriminant (boundaryPoint t)).re =
      (1 - Real.cos t) * (1 - radius ^ 2 - 2 * radius ^ 2 * Real.cos t) := by
    unfold discriminant
    rw [pow_two]
    have h6r : (6 : ℂ).re = 6 := rfl
    have h6i : (6 : ℂ).im = 0 := rfl
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, h6r,
      h6i, zero_mul, sub_zero, hboundaryRe, hboundaryIm]
    linear_combination -(radius ^ 2) * Real.sin_sq_add_cos_sq t + Real.cos t * rad_identity
  rw [hD]
  refine mul_pos (sub_pos.mpr hc) ?_
  linarith [rad_sq_lt_third, mul_le_mul_of_nonneg_left hc₀ (by positivity : 0 ≤ 2 * radius ^ 2)]

/-- Away from angle zero, the reciprocal characteristic denominator is
real analytic on the integration interval. -/
theorem actual_green_resolvent_analyticAt_of_ne_zero {t : ℝ}
    (ht : |t| ≤ Real.pi) (h₀ : t ≠ 0) :
    AnalyticAt ℝ (fun u => (1 - (stepCharacteristic u).re)⁻¹) t := by
  let h := fun z : ℂ => sideSeries (boundaryPoint z)
  have hBa : AnalyticAt ℂ boundaryPoint (t : ℂ) := by unfold boundaryPoint; fun_prop
  have hDa : AnalyticAt ℂ (fun z => discriminant (boundaryPoint z)) (t : ℂ) := by
    unfold discriminant
    fun_prop
  have hD₀ := discriminant_boundary_re_pos ht h₀
  have hS := hDa.cpow (g := fun _ => (1 / 2 : ℂ)) analyticAt_const
    (Complex.mem_slitPlane_iff.2 (.inl hD₀))
  have hA : AnalyticAt ℂ h (t : ℂ) :=
    ((analyticAt_const.add hBa).sub hS).div analyticAt_const (by norm_num)
  let L := fun u : ℝ => (1 - (h u).re) ^ 2 + (h u).im ^ 2
  have hLa : AnalyticAt ℝ L t := by
    have hRe := hA.re_ofReal
    have hIm := hA.im_ofReal
    unfold L
    fun_prop
  have hn (u : ℝ) : ‖1 - (criticalMass : ℂ) * characteristic u‖ ^ 2 = L u := by
    have he : (criticalMass : ℂ) * characteristic u = h u := by
      change (criticalMass : ℂ) * (h u / (criticalMass : ℂ)) = h u
      field_simp [Complex.ofReal_ne_zero.mpr mass_ne_zero]
    rw [he, Complex.sq_norm, Complex.normSq_apply]
    simp only [L, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
      neg_mul_neg, sq]
  have he (u : ℝ) : (stepCharacteristic u).re = (L u)⁻¹ - 1 := by
    change (((1 / ‖1 - (criticalMass : ℂ) * characteristic u‖ ^ 2 - 1 : ℝ) : ℂ)).re = _
    rw [Complex.ofReal_re, hn, one_div]
  have hnorm : ‖stepCharacteristic t‖ < 1 :=
    (stepCharacteristic_norm ht).trans_lt (by linarith [Real.sqrt_pos.2 (abs_pos.2 h₀)])
  have hL₀ : L t ≠ 0 := by
    intro hLt
    have hre := Complex.abs_re_le_norm (stepCharacteristic t)
    rw [he, hLt, inv_zero, zero_sub, abs_neg, abs_one] at hre
    exact (not_lt_of_ge hre) hnorm
  simp_rw [he]
  refine (analyticAt_const.sub ((hLa.inv hL₀).sub analyticAt_const)).inv ?_
  change 1 - ((L t)⁻¹ - 1) ≠ 0
  rw [← he]
  have hre := Complex.abs_re_le_norm (stepCharacteristic t)
  linarith [(abs_le.mp hre).2]

theorem stepCharacteristic_even_on {t : ℝ} (ht : |t| ≤ Real.pi) :
    stepCharacteristic (-t) = stepCharacteristic t := by
  by_cases h₀ : t = 0
  · subst t
    simp
  let z := boundaryPoint t
  have hz : boundaryPoint (-t : ℝ) = conj z := by
    simp [boundaryPoint, z, ← Complex.exp_conj, neg_mul, mul_neg]
  have hd : discriminant (conj z) = conj (discriminant z) := by
    simp [discriminant, map_ofNat]
  have harg : (discriminant z).arg ≠ Real.pi :=
    (Complex.mem_slitPlane_iff_arg.mp (Complex.mem_slitPlane_iff.2
      (.inl (discriminant_boundary_re_pos ht h₀)))).1
  have hq : sideSeries (conj z) = conj (sideSeries z) := by
    unfold sideSeries
    rw [hd, Complex.conj_cpow _ _ harg]
    simp [map_ofNat]
  have hboundary (x : ℝ) : (criticalMass : ℂ) * characteristic x = sideSeries (boundaryPoint x) := by
    change (criticalMass : ℂ) * (sideSeries (boundaryPoint x) / (criticalMass : ℂ)) = _
    field_simp [Complex.ofReal_ne_zero.mpr mass_ne_zero]
  have hnorm : ‖1 - conj (sideSeries z)‖ = ‖1 - sideSeries z‖ := by
    rw [← Complex.norm_conj (1 - sideSeries z)]
    simp
  change (((1 / ‖1 - (criticalMass : ℂ) * characteristic (-t)‖ ^ 2 - 1 : ℝ) : ℂ)) =
    ((1 / ‖1 - (criticalMass : ℂ) * characteristic t‖ ^ 2 - 1 : ℝ) : ℂ)
  rw [hboundary, hboundary, hz, hq, hnorm]

def positiveGreenRemainder (t : ℝ) : ℝ :=
  (1 - (stepCharacteristic t).re)⁻¹ - greenDenominatorSlope⁻¹ * (Real.sqrt t)⁻¹ * Real.exp (-t)

/-- On positive angles, the derivative of the actual canceled remainder
is locally bounded by a constant times the inverse square root. -/
theorem positiveGreenRemainder_deriv_bound :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ t ∈ Ioo 0 δ,
      DifferentiableAt ℝ positiveGreenRemainder t ∧
        |deriv positiveGreenRemainder t| ≤ M / Real.sqrt t := by
  obtain ⟨R, hR, hre⟩ := actual_green_remainder_right_analytic
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.sqrt_pos.2 ht
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, positiveGreenRemainder t = R (Real.sqrt t) := by
    filter_upwards [hs.eventually hre, self_mem_nhdsWithin] with t ht ht₀
    simpa only [positiveGreenRemainder, Real.sq_sqrt (show 0 < t from ht₀).le] using ht
  let M := |deriv R 0| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hbounded : ∀ᶠ u : ℝ in 𝓝 0, |deriv R u| < M :=
    (hR.deriv.continuousAt.abs.tendsto).eventually_lt_const (by dsimp [M]; linarith)
  have hnear := hs.eventually ((hR.eventually_analyticAt.and hbounded).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ, hδ, hspan⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (he.and hnear)
  refine ⟨δ, M, hδ, hM, ?_⟩
  intro t ht
  obtain ⟨_, hRa, hRb⟩ := hspan ht
  have hloc : (fun v => R (Real.sqrt v)) =ᶠ[𝓝 t] positiveGreenRemainder := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (hspan hu).1.symm
  have hd := ((hRa.differentiableAt.hasDerivAt).comp t (Real.hasDerivAt_sqrt ht.1.ne')).congr_of_eventuallyEq hloc.symm
  refine ⟨hd.differentiableAt, ?_⟩
  have hsign : 0 ≤ 1 / (2 * Real.sqrt t) := by positivity
  rw [hd.deriv, abs_mul, abs_of_nonneg hsign]
  have hp : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  calc
    _ ≤ M * (1 / (2 * Real.sqrt t)) := by gcongr
    _ ≤ M / Real.sqrt t := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left hM.le hp (by linarith)

end SchroederWalk

#print axioms SchroederWalk.actual_green_denominator_right_analytic
#print axioms SchroederWalk.actual_green_remainder_right_analytic
#print axioms SchroederWalk.actual_green_resolvent_analyticAt_of_ne_zero
#print axioms SchroederWalk.stepCharacteristic_even_on
#print axioms SchroederWalk.positiveGreenRemainder_deriv_bound
