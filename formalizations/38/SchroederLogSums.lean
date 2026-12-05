import Mathlib

/-! Elementary sum–integral estimates for the logarithmically divergent
part of the critical convolution. -/

noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace SchroederLogSums

def term (p : ℕ) (x : ℝ) : ℝ := (Real.log x) ^ p / x

def primitive (p : ℕ) (x : ℝ) : ℝ := (Real.log x) ^ (p + 1) / (p + 1 : ℝ)

private theorem primitive_derivative (p : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive p) (term p x) x := by
  have h := (((Real.hasDerivAt_log hx.ne').pow (p + 1)).div_const (p + 1 : ℝ))
  have he : ((p + 1 : ℕ) : ℝ) * Real.log x ^ (p + 1 - 1) * x⁻¹ / (p + 1 : ℝ) = term p x := by
    simp only [term, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hp : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp, hx.ne']
  rw [he] at h
  convert h using 1 <;> rfl

private theorem term_antitone (p : ℕ) :
    AntitoneOn (term p) (Ici (Real.exp p)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro x hx
    have hp : 0 < x := (Real.exp_pos _).trans_le hx
    exact ((((Real.hasDerivAt_log hp.ne').pow p).div (hasDerivAt_id x) hp.ne').continuousAt).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := (Real.exp_pos _).trans hx
    exact ((((Real.hasDerivAt_log hx'.ne').pow p).div (hasDerivAt_id x) hx'.ne').differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := (Real.exp_pos _).trans hx
    have hlog : (p : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx').2 hx.le
    have hd := (((Real.hasDerivAt_log hx'.ne').pow p).div (hasDerivAt_id x) hx'.ne').deriv
    change deriv (term p) x = _ at hd
    rw [hd]
    simp only [id, Pi.pow_apply]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
    rw [mul_assoc, inv_mul_cancel₀ hx'.ne', mul_one]
    cases p with
    | zero => norm_num
    | succ p =>
      simp only [Nat.cast_succ, Nat.succ_sub_one, pow_succ, mul_one]
      have hp : 0 ≤ Real.log x := (Nat.cast_nonneg p.succ).trans hlog
      have hlog' : (p : ℝ) + 1 ≤ Real.log x := by simpa only [Nat.cast_succ] using hlog
      nlinarith only [mul_le_mul_of_nonneg_right hlog' (pow_nonneg hp p)]

private theorem term_integral (p : ℕ) {k n : ℝ} (hk : 0 < k) (hkn : k ≤ n) :
    (∫ x in k..n, term p x) = primitive p n - primitive p k := by
  have hc : ContinuousOn (term p) (uIcc k n) := by
    intro x hx
    have hx0 : 0 < x := hk.trans_le ((uIcc_of_le hkn ▸ hx).1)
    exact ((((Real.hasDerivAt_log hx0.ne').pow p).div (hasDerivAt_id x) hx0.ne').continuousAt).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact primitive_derivative p (hk.trans_le ((uIcc_of_le hkn ▸ hx).1))
  · exact hc.intervalIntegrable

private theorem term_telescope (p : ℕ) (k : ℝ) (length : ℕ) :
    (∑ i ∈ Finset.range length, term p (k + i)) -
      (∑ i ∈ Finset.range length, term p (k + ↑(i + 1))) = term p k - term p (k + length) := by
  induction length with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- The sum of `log(k)^p/k` on the interval starting at `k` differs from
its explicit integral by at most the first summand. -/
theorem partial_sum_bounds (p k length : ℕ) (hk : Real.exp p ≤ k) :
    primitive p (k + length : ℝ) - primitive p k ≤
      (∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) ∧
    (∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) ≤
      primitive p (k + length : ℝ) - primitive p k + term p k := by
  have hk0 := (Real.exp_pos (p : ℝ)).trans_le hk
  have ha : AntitoneOn (term p) (Icc (k : ℝ) ((k : ℝ) + length)) :=
    (term_antitone p).mono (fun x hx => hk.trans hx.1)
  have hI := term_integral p hk0 (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) length))
  constructor
  · exact hI ▸ ha.integral_le_sum
  · have hs := ha.sum_le_integral
    have hd := term_telescope p (k : ℝ) length
    have hLast : 0 ≤ term p ((k : ℝ) + length) := by
      unfold term
      apply div_nonneg _ (by positivity)
      apply pow_nonneg
      have hOne : 1 ≤ (k : ℝ) := (Real.one_le_exp (Nat.cast_nonneg p)).trans hk
      exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) length])
    linarith

/-- The coefficient of the divergent logarithmic partial sum is `1/(p+1)`.
The lower endpoint is any fixed integer above the monotonicity threshold. -/
theorem partial_sum_normalized (p k : ℕ) (hk : Real.exp p ≤ k) :
    Tendsto (fun length : ℕ => (∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) /
      (Real.log ((k : ℝ) + length)) ^ (p + 1)) atTop (𝓝 (1 / (p + 1 : ℝ))) := by
  let D (length : ℕ) := (Real.log ((k : ℝ) + length)) ^ (p + 1)
  have hbase : Tendsto (fun length : ℕ => (k : ℝ) + length) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
      (tendsto_add_atTop_nat k)
    refine h.congr (fun n => ?_)
    change ((n + k : ℕ) : ℝ) = (k : ℝ) + n
    push_cast
    ring
  have hlog := Real.tendsto_log_atTop.comp hbase
  have hD : Tendsto D atTop atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity)).comp hlog
    refine h.congr (fun n => ?_)
    change (Real.log ((k : ℝ) + n)) ^ ((p + 1 : ℕ) : ℝ) = D n
    rw [Real.rpow_natCast]
  have hInv : Tendsto (fun n => (D n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hD
  have hLow : Tendsto (fun n => 1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹) atTop
      (𝓝 (1 / (p + 1 : ℝ))) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hInv.const_mul (primitive p k))
  have hHigh : Tendsto (fun n => 1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹ +
      term p k * (D n)⁻¹) atTop (𝓝 (1 / (p + 1 : ℝ))) := by
    simpa only [mul_zero, add_zero] using hLow.add (hInv.const_mul (term p k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with n hn
    have h := div_le_div_of_nonneg_right (partial_sum_bounds p k n hk).1 hn.le
    change 1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹ ≤
      (∑ i ∈ Finset.range n, term p ((k : ℝ) + i)) / D n
    have e : (primitive p ((k : ℝ) + n) - primitive p k) / D n =
        1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹ := by
      change (D n / (p + 1 : ℝ) - primitive p k) / D n = _
      field_simp [hn.ne', show (p + 1 : ℝ) ≠ 0 by positivity]
    rw [e] at h
    exact h
  · filter_upwards [hD.eventually_gt_atTop 0] with n hn
    have h := div_le_div_of_nonneg_right (partial_sum_bounds p k n hk).2 hn.le
    change (∑ i ∈ Finset.range n, term p ((k : ℝ) + i)) / D n ≤
      1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹ + term p k * (D n)⁻¹
    have e : (primitive p ((k : ℝ) + n) - primitive p k + term p k) / D n =
        1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹ + term p k * (D n)⁻¹ := by
      change (D n / (p + 1 : ℝ) - primitive p k + term p k) / D n = _
      field_simp [hn.ne', show (p + 1 : ℝ) ≠ 0 by positivity]
    rw [e] at h
    exact h

/-- An asymptotic multiple of the logarithmic term has the same multiple of
the harmonic partial-sum coefficient. -/
theorem partial_sum_of_equivalent (p : ℕ) (F : ℕ → ℝ) (c : ℝ)
    (hF : Tendsto (fun n : ℕ => F n / term p n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, F i) / (Real.log n) ^ (p + 1))
      atTop (𝓝 (c / (p + 1 : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hF (ε / 8) (by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (Real.exp (p : ℝ))
  let k := max K (max k₀ 2)
  have hKk : K ≤ k := le_max_left _ _
  have hk₂ : 2 ≤ k := (le_max_right k₀ 2).trans (le_max_right K _)
  have hk : Real.exp p ≤ k := hk₀.trans (by exact_mod_cast (le_max_left k₀ 2).trans (le_max_right K _))
  let D (length : ℕ) := (Real.log ((k : ℝ) + length)) ^ (p + 1)
  let harmonic (length : ℕ) := (∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) / D length
  have hh : Tendsto harmonic atTop (𝓝 (1 / (p + 1 : ℝ))) := partial_sum_normalized p k hk
  let head := ∑ i ∈ Finset.range k, F i
  have hD : Tendsto D atTop atTop := by
    have hb : Tendsto (fun length : ℕ => (k : ℝ) + length) atTop atTop := by
      have h := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat k)
      refine h.congr (fun n => ?_)
      change ((n + k : ℕ) : ℝ) = (k : ℝ) + n
      push_cast
      ring
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity)).comp
      (Real.tendsto_log_atTop.comp hb)
    refine h.congr (fun n => ?_)
    change (Real.log ((k : ℝ) + n)) ^ ((p + 1 : ℕ) : ℝ) = D n
    rw [Real.rpow_natCast]
  have hInv : Tendsto (fun n => (D n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hD
  have hhead : Tendsto (fun length => head / D length) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul head
  have hc : Tendsto (fun length => c * harmonic length) atTop (𝓝 (c / (p + 1 : ℝ))) := by
    simpa only [div_eq_mul_inv, one_mul] using hh.const_mul c
  have h₁ := (Metric.tendsto_nhds.mp hhead) (ε / 4) (by positivity)
  have h₂ := (Metric.tendsto_nhds.mp hc) (ε / 4) (by positivity)
  have h₃ : ∀ᶠ length : ℕ in atTop, harmonic length < 2 := by
    refine hh.eventually_lt_const ?_
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₁.and (h₂.and (h₃.and (hD.eventually_gt_atTop 0))))
  refine ⟨k + N, fun n hn => ?_⟩
  let length := n - k
  have hlength : N ≤ length := by dsimp [length]; omega
  obtain ⟨hhead', hc', hhar, hden⟩ := hN length hlength
  have hn' : k + length = n := by dsimp [length]; omega
  have hCast : (k : ℝ) + length = (n : ℝ) := by exact_mod_cast hn'
  have hTail : |(∑ i ∈ Finset.range length, F (k + i)) -
      c * (∑ i ∈ Finset.range length, term p ((k : ℝ) + i))| ≤
        (ε / 8) * (∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hi : K ≤ k + i := by omega
    have h := hK (k + i) hi
    rw [Real.dist_eq] at h
    have hki : (1 : ℝ) < (k : ℝ) + i := by exact_mod_cast (show 1 < k + i by omega)
    have hterm : 0 < term p ((k : ℝ) + i) :=
      div_pos (pow_pos (Real.log_pos hki) _) (zero_lt_one.trans hki)
    rw [Nat.cast_add] at h
    have he : F (k + i) / term p ((k : ℝ) + i) - c =
        (F (k + i) - c * term p ((k : ℝ) + i)) / term p ((k : ℝ) + i) := by
      field_simp [hterm.ne']
    rw [he, abs_div, abs_of_pos hterm] at h
    exact ((div_lt_iff₀ hterm).1 h).le
  have herror : |(∑ i ∈ Finset.range length, F (k + i)) / D length - c * harmonic length| < ε / 4 := by
    change |(∑ i ∈ Finset.range length, F (k + i)) / D length -
      c * ((∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) / D length)| < ε / 4
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hden]
    refine (div_le_div_of_nonneg_right hTail hden.le).trans_lt ?_
    rw [mul_div_assoc]
    change ε / 8 * harmonic length < ε / 4
    nlinarith [mul_lt_mul_of_pos_left hhar (show (0 : ℝ) < ε / 8 by positivity)]
  rw [Real.dist_eq, ← hCast]
  rw [← hn', Finset.sum_range_add]
  change |(head + ∑ i ∈ Finset.range length, F (k + i)) / D length - c / (p + 1 : ℝ)| < ε
  rw [add_div, add_sub_assoc]
  have he : (∑ i ∈ Finset.range length, F (k + i)) / D length - c / (p + 1 : ℝ) =
      ((∑ i ∈ Finset.range length, F (k + i)) / D length - c * harmonic length) +
        (c * harmonic length - c / (p + 1 : ℝ)) := by ring
  rw [he]
  rw [Real.dist_eq, sub_zero] at hhead'
  rw [Real.dist_eq] at hc'
  calc
    _ ≤ |head / D length| + |((∑ i ∈ Finset.range length, F (k + i)) / D length -
          c * harmonic length) + (c * harmonic length - c / (p + 1 : ℝ))| := abs_add_le _ _
    _ ≤ |head / D length| + (|((∑ i ∈ Finset.range length, F (k + i)) / D length -
          c * harmonic length)| + |c * harmonic length - c / (p + 1 : ℝ)|) :=
        add_le_add le_rfl (abs_add_le _ _)
    _ < ε := by linarith

end SchroederLogSums

#print axioms SchroederLogSums.partial_sum_bounds
#print axioms SchroederLogSums.partial_sum_normalized
#print axioms SchroederLogSums.partial_sum_of_equivalent
