import SchroederGreenPuiseux

/-! The canceled Green symbol contributes an inverse-frequency error on
the positive half of the Fourier integration interval. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace SchroederWalk

private theorem sqrt_analyticAt {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ Real.sqrt t := by
  have h : AnalyticAt ℝ (fun x => Real.exp (Real.log x * (1 / 2 : ℝ))) t := by
    have hl := analyticAt_log ht
    fun_prop
  apply h.congr
  filter_upwards [Ioi_mem_nhds ht] with x hx
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]

private theorem positiveGreenRemainder_analyticAt {t : ℝ} (ht₀ : 0 < t) (htπ : t ≤ Real.pi) :
    AnalyticAt ℝ positiveGreenRemainder t := by
  have h := actual_green_resolvent_analyticAt_of_ne_zero
    (by simpa [abs_of_pos ht₀] using htπ) ht₀.ne'
  have hs := (sqrt_analyticAt ht₀).inv (Real.sqrt_pos.2 ht₀).ne'
  unfold positiveGreenRemainder
  exact h.sub ((analyticAt_const.mul hs).mul (by fun_prop))

private theorem exists_continuous_remainder :
    ∃ w : ℝ → ℝ, ContinuousOn w [[0, Real.pi]] ∧
      (∀ x, 0 < x → w =ᶠ[𝓝 x] positiveGreenRemainder) := by
  obtain ⟨R, hR, he⟩ := actual_green_remainder_right_analytic
  let w := fun t : ℝ => if t = 0 then R 0 else positiveGreenRemainder t
  have hw (x : ℝ) (hx : 0 < x) : w =ᶠ[𝓝 x] positiveGreenRemainder := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact if_neg (show 0 < t from ht).ne'
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.sqrt_pos.2 hx
  have he' : w =ᶠ[𝓝[>] (0 : ℝ)] fun x => R (Real.sqrt x) := by
    filter_upwards [hsqrt.eventually he, self_mem_nhdsWithin] with x hx hx₀
    simpa [w, (show 0 < x from hx₀).ne', positiveGreenRemainder, Real.sq_sqrt (show 0 < x from hx₀).le] using hx
  have hI : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext x; simp [le_iff_eq_or_lt, eq_comm]
  have he'' : w =ᶠ[𝓝[≥] (0 : ℝ)] fun x => R (Real.sqrt x) := by
    change {x | w x = R (Real.sqrt x)} ∈ 𝓝[Ici 0] (0 : ℝ)
    rw [hI, mem_nhdsWithin_insert]
    exact ⟨by simp [w], he'⟩
  refine ⟨w, ?_, hw⟩
  rw [uIcc_of_le Real.pi_pos.le]
  intro t ht
  by_cases hz : t = 0
  · subst t
    have hc : ContinuousAt (fun x => R (Real.sqrt x)) 0 := by
      have hR' : ContinuousAt R (Real.sqrt 0) := by simpa using hR.continuousAt
      exact ContinuousAt.comp' hR' Real.continuous_sqrt.continuousAt
    exact hc.continuousWithinAt.congr_of_eventuallyEq
      (he''.filter_mono (nhdsWithin_mono _ Icc_subset_Ici_self)) (by simp [w])
  · have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (fun h => hz h.symm)
    exact ((positiveGreenRemainder_analyticAt ht₀ ht.2).continuousAt.congr (hw t ht₀).symm).continuousWithinAt

theorem positiveGreenRemainder_intervalIntegrable :
    IntervalIntegrable positiveGreenRemainder volume 0 Real.pi := by
  obtain ⟨w, hcont, hw⟩ := exists_continuous_remainder
  refine hcont.intervalIntegrable.congr_uIoo ?_
  rw [uIoo_of_le Real.pi_pos.le]
  intro t ht
  have he := mem_of_mem_nhds (hw t ht.1 : {x | w x = positiveGreenRemainder x} ∈ 𝓝 t)
  exact he

/-- The actual canceled remainder is an `O(1/|k|)` Fourier term. -/
theorem positiveGreenRemainder_integral_le_inv :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, k ≠ 0 →
      ‖∫ t in 0..Real.pi, (positiveGreenRemainder t : ℂ) * Complex.exp (Complex.I * ((k * t : ℝ) : ℂ))‖ ≤ C / |k| := by
  obtain ⟨w, hcont, hw⟩ := exists_continuous_remainder
  obtain ⟨δ, M, hδ, hM, hbound⟩ := positiveGreenRemainder_deriv_bound
  let d := min δ Real.pi / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdδ : d < δ := by have := min_le_left δ Real.pi; dsimp [d]; linarith
  have hdπ : d < Real.pi := by have := min_le_right δ Real.pi; dsimp [d]; linarith [Real.pi_pos]
  have hwA (x : ℝ) (hx : 0 < x) (hxπ : x ≤ Real.pi) : AnalyticAt ℝ w x :=
    (positiveGreenRemainder_analyticAt hx hxπ).congr (hw x hx).symm
  have hint₀ : IntervalIntegrable (deriv w) volume 0 d := by
    have hg : IntervalIntegrable (fun t : ℝ => M * t ^ (-1 / 2 : ℝ)) volume 0 d :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul M
    rw [intervalIntegrable_iff, uIoc_of_le hd.le] at hg ⊢
    refine hg.mono' (aestronglyMeasurable_deriv _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [(hw t ht.1).deriv_eq, Real.norm_eq_abs]
    have h := (hbound t ⟨ht.1, ht.2.trans_lt hdδ⟩).2
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv]
    exact h
  have hint₁ : IntervalIntegrable (deriv w) volume d Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hdπ.le]
    exact fun x hx => (hwA x (hd.trans_le hx.1) hx.2).deriv.continuousAt.continuousWithinAt
  have hint := hint₀.trans hint₁
  let wC := fun t : ℝ => (w t : ℂ)
  let vC := fun t : ℝ => ((deriv w t : ℝ) : ℂ)
  have hintC : IntervalIntegrable vC volume 0 Real.pi := by
    rw [intervalIntegrable_iff] at hint ⊢
    exact Complex.ofRealCLM.integrable_comp hint
  let C := ‖wC 0‖ + ‖wC Real.pi‖ + ∫ t in 0..Real.pi, ‖vC t‖
  have hC : 0 ≤ C := by
    refine add_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le (fun _ _ => norm_nonneg _))
  refine ⟨C, hC, fun k hk => ?_⟩
  have hEq : (∫ t in 0..Real.pi, (positiveGreenRemainder t : ℂ) * Complex.exp (Complex.I * ((k * t : ℝ) : ℂ))) =
      ∫ t in 0..Real.pi, wC t * Complex.exp (Complex.I * ((k * t : ℝ) : ℂ)) := by
    apply intervalIntegral.integral_congr_ae'
    · filter_upwards [] with x hx
      have he := mem_of_mem_nhds ((hw x hx.1) : {t | w t = positiveGreenRemainder t} ∈ 𝓝 x)
      change w x = positiveGreenRemainder x at he
      simp [wC, he]
    · filter_upwards [] with x hx
      exact (not_lt_of_ge Real.pi_pos.le (hx.1.trans_le hx.2)).elim
  rw [hEq]
  refine oscillatoryIntegral_le_inv Real.pi_pos.le hk (Complex.continuous_ofReal.comp_continuousOn hcont)
    (fun x hx => ?_) hintC
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (hwA x hx.1 hx.2.le).differentiableAt.hasDerivAt

end SchroederWalk

#print axioms SchroederWalk.positiveGreenRemainder_integral_le_inv
