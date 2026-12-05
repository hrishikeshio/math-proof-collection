import SchroederSizeSeries

/-!
# Sharp critical Schröder coefficients

Wallis' product gives the leading Catalan coefficient. The exact
discriminant convolution then gives the critical small Schröder constant.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace SeparableSize

/-- Multiplication by this scale extracts the leading (n^{-3/2}) coefficient. -/
def tailScale (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt n

/-- The coefficient of the square-root singular term, with positive sign. -/
def singularCoefficient : ℝ := Real.sqrt (1 - radius ^ 2) / 4

private def scaledCentral (n : ℕ) : ℝ := (n.centralBinom : ℝ) / (4 : ℝ) ^ n

private theorem centralFactorial (n : ℕ) :
    (((2 * n).factorial : ℕ) : ℝ) =
      (n.centralBinom : ℝ) * (n.factorial : ℝ) ^ 2 := by
  rw [Nat.centralBinom_eq_two_mul_choose, pow_two, ← mul_assoc]
  exact_mod_cast (by
    simpa [Nat.two_mul, Nat.add_sub_cancel_left] using
      (Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)).symm)

private theorem wallis_central (n : ℕ) :
    Real.Wallis.W n * (2 * (n : ℝ) + 1) * (scaledCentral n) ^ 2 = 1 := by
  rw [Real.Wallis.W_eq_factorial_ratio, centralFactorial]
  have hc : (0 : ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : (2 : ℝ) ^ (4 * n) = ((4 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, show 4 * n = 2 * (n * 2) by omega, pow_mul]
    norm_num
  rw [hp]
  unfold scaledCentral
  field_simp

/-- The central-binomial coefficient of the periodic square-root kernel. -/
theorem centralBinom_scale_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt n * ((n.centralBinom : ℝ) / (4 : ℝ) ^ n)) atTop
      (𝓝 (1 / Real.sqrt Real.pi)) := by
  change Tendsto (fun n : ℕ => Real.sqrt n * scaledCentral n) atTop _
  have he (n : ℕ) :
      (Real.sqrt n * scaledCentral n) ^ 2 =
        (n : ℝ) / (2 * (n : ℝ) + 1) / Real.Wallis.W n := by
    have hW := wallis_central n
    have hWp := Real.Wallis.W_pos n
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
    nlinarith only [congrArg (fun x : ℝ => (n : ℝ) * x) hW]
  have hq := Stirling.tendsto_self_div_two_mul_self_add_one.div Real.Wallis.tendsto_W_nhds_pi_div_two
    (by positivity : Real.pi / 2 ≠ 0)
  change Tendsto (fun n : ℕ => (n : ℝ) / (2 * (n : ℝ) + 1) / Real.Wallis.W n) atTop _ at hq
  have hsq : Tendsto (fun n : ℕ => (Real.sqrt n * scaledCentral n) ^ 2)
      atTop (𝓝 (1 / Real.pi)) := by
    simpa only [he, show (1 / 2 : ℝ) / (Real.pi / 2) = 1 / Real.pi by ring] using hq
  have hc : ContinuousAt Real.sqrt (1 / Real.pi) := Real.continuous_sqrt.continuousAt
  have hs := hc.tendsto.comp hsq
  change Tendsto (fun n : ℕ => Real.sqrt ((Real.sqrt n * scaledCentral n) ^ 2))
    atTop (𝓝 (Real.sqrt (1 / Real.pi))) at hs
  have hnon (n : ℕ) : 0 ≤ Real.sqrt n * scaledCentral n := by unfold scaledCentral; positivity
  simpa only [Real.sqrt_sq (hnon _), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
    Real.sqrt_one] using hs

private theorem atom_from_central (n : ℕ) :
    atom (n + 1) = scaledCentral n / (2 * (n + 1 : ℝ)) := by
  have h : (n + 1 : ℝ) * (catalan n : ℝ) = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  simp only [atom, scaledCentral]
  field_simp
  linear_combination h

private theorem atom_scale_square (n : ℕ) :
    (tailScale (n + 1) * atom (n + 1)) ^ 2 =
      (((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) / (4 * Real.Wallis.W n) := by
  have hW := wallis_central n
  have hWp := Real.Wallis.W_pos n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [atom_from_central]
  unfold tailScale
  push_cast
  rw [show ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) *
      (scaledCentral n / (2 * ((n : ℝ) + 1))) =
        Real.sqrt ((n : ℝ) + 1) * scaledCentral n / 2 by field_simp]
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith only [mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
    (congrArg (fun x : ℝ => 4 * x) hW), hW,
    congrArg (fun x : ℝ => (n + 1 : ℝ) * x) hW]

theorem atom_scale_tendsto :
    Tendsto (fun n => tailScale n * atom n) atTop (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht := Stirling.tendsto_self_div_two_mul_self_add_one.const_sub (1 : ℝ)
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * (n : ℝ) + 1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have he (n : ℕ) : 1 - (n : ℝ) / (2 * (n : ℝ) + 1) =
        ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) := by
      field_simp
      ring
    simpa only [he, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using ht
  have hsq : Tendsto (fun n => (tailScale (n + 1) * atom (n + 1)) ^ 2)
      atTop (𝓝 (1 / (4 * Real.pi))) := by
    have h := hratio.div (Real.Wallis.tendsto_W_nhds_pi_div_two.const_mul (4 : ℝ))
      (by positivity : 4 * (Real.pi / 2) ≠ 0)
    change Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) / (4 * Real.Wallis.W n))
      atTop _ at h
    simpa only [atom_scale_square, show (1 / 2 : ℝ) / (4 * (Real.pi / 2)) = 1 / (4 * Real.pi) by ring]
      using h
  have hc : ContinuousAt Real.sqrt (1 / (4 * Real.pi)) := Real.continuous_sqrt.continuousAt
  have hs := hc.tendsto.comp hsq
  change Tendsto (fun n : ℕ => Real.sqrt ((tailScale (n + 1) * atom (n + 1)) ^ 2))
    atTop (𝓝 (Real.sqrt (1 / (4 * Real.pi)))) at hs
  have he (n : ℕ) : Real.sqrt ((tailScale (n + 1) * atom (n + 1)) ^ 2) =
      tailScale (n + 1) * atom (n + 1) :=
    Real.sqrt_sq (mul_nonneg (by unfold tailScale; positivity) (atom_nonneg _))
  have hlim : Real.sqrt (1 / (4 * Real.pi)) = 1 / (2 * Real.sqrt Real.pi) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  simpa only [he, hlim] using hs

open PowerSeries in
private theorem atom_convolution (n : ℕ) :
    (∑ j ∈ range (n + 1), atom j * atom (n - j)) = 2 * atom n - (if n = 1 then 1 else 0) := by
  let a : PowerSeries ℝ := PowerSeries.mk atom
  have he : a ^ 2 = C (2 : ℝ) * a - X := by
    have hs : (1 - a) ^ 2 = 1 - X := atomSeries_square_root
    have htwo : (2 : PowerSeries ℝ) = C (2 : ℝ) := (map_ofNat (C (R := ℝ)) 2).symm
    rw [← htwo]
    linear_combination hs
  have h := congrArg (coeff n) he
  rw [pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => coeff p.1 a * coeff p.2 a) n,
    map_sub, coeff_C_mul, coeff_X] at h
  simpa [a] using h

private theorem radius_sq_lt_half : radius ^ 2 < 1 / 2 := by
  obtain ⟨hr₀, hr₁⟩ := radius_bounds
  have hr₂ := (sq_le_sq₀ hr₀.le (show (0 : ℝ) ≤ 1 / 5 by norm_num)).mpr hr₁.le
  linarith

/-- Exact evaluation of the analytic Catalan factor at the subcritical radius. -/
theorem atom_weight_tsum :
    (∑' j : ℕ, (radius ^ 2) ^ j * atom j) = 1 - Real.sqrt (1 - radius ^ 2) := by
  let r := radius ^ 2
  let a := fun n : ℕ => r ^ n * atom n
  have hr₀ : 0 ≤ r := sq_nonneg _
  have hr₁ : r < 1 / 2 := radius_sq_lt_half
  have hr : r < 1 := by linarith
  have hs₀ := (summable_geometric_of_lt_one hr₀ hr).mul_right (1 / 2 : ℝ)
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg (pow_nonneg hr₀ _) (atom_nonneg _)
  have hb (n : ℕ) : a n ≤ r ^ n * (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left (atom_le_half n) (pow_nonneg hr₀ _)
  have hs : Summable a := hs₀.of_nonneg_of_le ha hb
  have hnorm : Summable (fun n => ‖a n‖) := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (ha _)]
    exact hs
  let A := ∑' n, a n
  have hA : A ≤ 1 := by
    have h := hs.tsum_le_tsum hb hs₀
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr₀ hr] at h
    have hr' : 0 < 1 - r := sub_pos.mpr hr
    have hg : (1 - r)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ hr']
      linarith
    exact h.trans (by linarith)
  have hp := hasSum_sum_range_mul_of_summable_norm hnorm hnorm
  have he (n : ℕ) :
      (∑ j ∈ range (n + 1), a j * a (n - j)) = 2 * a n - (if n = 1 then r else 0) := by
    have hsum : (∑ j ∈ range (n + 1), a j * a (n - j)) =
        r ^ n * ∑ j ∈ range (n + 1), atom j * atom (n - j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold a
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by simpa using hj)]
    rw [hsum, atom_convolution, mul_sub]
    by_cases h : n = 1
    · subst n
      simp [a]
      ring
    · simp [h, a]
      ring
  simp_rw [he] at hp
  have hh : A * A = 2 * A - r :=
    hp.unique ((hs.hasSum.mul_left 2).sub (hasSum_ite_eq 1 r))
  have hsq : (1 - A) ^ 2 = 1 - r := by nlinarith only [hh]
  have heq : Real.sqrt (1 - r) = 1 - A := by
    rw [← hsq, Real.sqrt_sq (by linarith)]
  change A = 1 - Real.sqrt (1 - r)
  linarith

private theorem cast_div_shift_tendsto (j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat j)) :
      Tendsto (fun n : ℕ => (j : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 0)).const_add 1
  have h' : Tendsto (fun n : ℕ => 1 + (j : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using h
  refine h'.congr' (eventually_atTop.mpr ⟨j + 1, fun n hn => ?_⟩)
  have hn' : j ≤ n := by omega
  have hj : ((n - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - j ≠ 0)
  have hnj : (n : ℝ) = ((n - j : ℕ) : ℝ) + (j : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hn').symm
  field_simp
  linarith only [hnj]

private theorem scale_shift_tendsto (j : ℕ) :
    Tendsto (fun n : ℕ => tailScale n / tailScale (n - j)) atTop (𝓝 1) := by
  have hq := cast_div_shift_tendsto j
  have hc : ContinuousAt Real.sqrt (1 : ℝ) := Real.continuous_sqrt.continuousAt
  have hs := hq.mul (hc.tendsto.comp hq)
  have h' : Tendsto (fun n : ℕ => ((n : ℝ) / ((n - j : ℕ) : ℝ)) *
      Real.sqrt ((n : ℝ) / ((n - j : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, mul_one, Function.comp_apply] using hs
  refine h'.congr' (Eventually.of_forall (fun n => ?_))
  unfold tailScale
  change (n : ℝ) / (↑(n - j : ℕ) : ℝ) * Real.sqrt ((n : ℝ) / (↑(n - j : ℕ) : ℝ)) =
    ((n : ℝ) * Real.sqrt n) / ((↑(n - j : ℕ) : ℝ) * Real.sqrt (n - j : ℕ))
  rw [Real.sqrt_div (Nat.cast_nonneg n), mul_div_mul_comm]

theorem tailScale_add_ratio_tendsto (j : ℕ) :
    Tendsto (fun n => tailScale n / tailScale (n + j)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => n + j) atTop atTop := (tendsto_add_atTop_iff_nat j).2 tendsto_id
  have h := ((scale_shift_tendsto j).comp ht).inv₀ (by norm_num)
  simpa only [Function.comp_apply, Nat.add_sub_cancel, inv_div, inv_one] using h

private theorem atom_shift_scaled_tendsto (j : ℕ) :
    Tendsto (fun n => tailScale n * atom (n - j)) atTop (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
  have h := (scale_shift_tendsto j).mul (atom_scale_tendsto.comp (tendsto_sub_atTop_nat j))
  have h' : Tendsto (fun n => (tailScale n / tailScale (n - j)) *
      (tailScale (n - j) * atom (n - j))) atTop (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
    simpa only [one_mul, Function.comp_apply] using h
  refine h'.congr' (eventually_atTop.mpr ⟨j + 1, fun n hn => ?_⟩)
  have hn' : 0 < n - j := by omega
  have hz : tailScale (n - j) ≠ 0 := by unfold tailScale; positivity
  rw [← mul_assoc, div_mul_cancel₀ _ hz]

private def scaledConvTerm (n j : ℕ) : ℝ :=
  if j ∈ Ioo 0 n then (radius ^ 2) ^ j * atom j * (tailScale n * atom (n - j)) else 0

private theorem scaledConvTerm_tendsto (j : ℕ) :
    Tendsto (fun n => scaledConvTerm n j) atTop
      (𝓝 ((radius ^ 2) ^ j * atom j * (1 / (2 * Real.sqrt Real.pi)))) := by
  by_cases hj : j = 0
  · subst j
    simp [scaledConvTerm, atom]
  refine ((atom_shift_scaled_tendsto j).const_mul ((radius ^ 2) ^ j * atom j)).congr'
    (eventually_atTop.mpr ⟨j + 1, fun n hn => ?_⟩)
  simp [scaledConvTerm, Finset.mem_Ioo, Nat.pos_of_ne_zero hj, show j < n by omega]

private theorem scaledConvTerm_bound (n j : ℕ) :
    ‖scaledConvTerm n j‖ ≤ (4 * radius ^ 2) ^ j * (1 / 4) := by
  unfold scaledConvTerm
  split_ifs with hj
  · obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ioo.mp hj
    have hscale : 0 ≤ tailScale n := by unfold tailScale; positivity
    have hshift := atom_shift_bound (n - j) j
    rw [Nat.sub_add_cancel hj₁.le] at hshift
    have ha := (atom_size_bounds (by omega : 0 < n)).2
    change tailScale n * atom n ≤ 1 / 2 at ha
    have hmul : tailScale n * atom (n - j) ≤ 4 ^ j * (1 / 2 : ℝ) := by
      calc
        _ ≤ tailScale n * (4 ^ j * atom n) := mul_le_mul_of_nonneg_left hshift hscale
        _ = 4 ^ j * (tailScale n * atom n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
    have hnon : 0 ≤ (radius ^ 2) ^ j * atom j * (tailScale n * atom (n - j)) :=
      mul_nonneg (mul_nonneg (by positivity) (atom_nonneg _)) (mul_nonneg hscale (atom_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    calc
      _ ≤ (radius ^ 2) ^ j * (1 / 2) * (4 ^ j * (1 / 2 : ℝ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (atom_le_half _) (by positivity))
          hmul (mul_nonneg hscale (atom_nonneg _)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · simp
    positivity

private theorem scaledConvolution_tendsto :
    Tendsto (fun n => tailScale n * ∑ j ∈ Ioo 0 n, (radius ^ 2) ^ j * atom j * atom (n - j)) atTop
      (𝓝 ((1 - Real.sqrt (1 - radius ^ 2)) * (1 / (2 * Real.sqrt Real.pi)))) := by
  have hr₀ : 0 ≤ 4 * radius ^ 2 := by positivity
  have hr : 4 * radius ^ 2 < 1 := by
    have hs := (sq_le_sq₀ radius_bounds.1.le (show (0 : ℝ) ≤ 1 / 5 by norm_num)).mpr radius_bounds.2.le
    linarith
  have hbound := (summable_geometric_of_lt_one hr₀ hr).mul_right (1 / 4 : ℝ)
  have he (n : ℕ) : (∑' j, scaledConvTerm n j) =
      tailScale n * ∑ j ∈ Ioo 0 n, (radius ^ 2) ^ j * atom j * atom (n - j) := by
    simp_rw [scaledConvTerm]
    rw [tsum_eq_sum (s := Ioo 0 n) (fun j hj => if_neg hj), mul_sum]
    exact sum_congr rfl (fun j hj => by rw [if_pos hj]; ring)
  have h := tendsto_tsum_of_dominated_convergence hbound scaledConvTerm_tendsto
    (Eventually.of_forall scaledConvTerm_bound)
  simpa only [he, tsum_mul_right, atom_weight_tsum] using h

/-- The sharp leading coefficient of the critical leaf-size weights. -/
theorem smallSchroder_scale_tendsto :
    Tendsto (fun n => tailScale n * ((Nat.smallSchroder n : ℝ) * radius ^ n)) atTop
      (𝓝 (singularCoefficient / (2 * Real.sqrt Real.pi))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg radius)
    (show radius ^ 2 < 1 by linarith [radius_sq_lt_half])
  have hproduct := hp.mul atom_scale_tendsto
  have h := ((atom_scale_tendsto.add hproduct).sub scaledConvolution_tendsto).const_mul (1 / 4 : ℝ)
  have ht : Tendsto (fun n => (1 / 4 : ℝ) * (tailScale n * atom n +
      (radius ^ 2) ^ n * (tailScale n * atom n) -
      tailScale n * ∑ j ∈ Ioo 0 n, (radius ^ 2) ^ j * atom j * atom (n - j))) atTop
        (𝓝 (singularCoefficient / (2 * Real.sqrt Real.pi))) := by
    have he : (1 / 4 : ℝ) * (1 / (2 * Real.sqrt Real.pi) + 0 * (1 / (2 * Real.sqrt Real.pi)) -
        (1 - Real.sqrt (1 - radius ^ 2)) * (1 / (2 * Real.sqrt Real.pi))) =
        singularCoefficient / (2 * Real.sqrt Real.pi) := by unfold singularCoefficient; ring
    simpa only [he, Pi.add_apply, Pi.mul_apply, Pi.sub_apply] using h
  refine ht.congr' (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  linear_combination -(tailScale n / 4) * smallSchroder_size_convolution hn

end SeparableSize

#print axioms SeparableSize.atom_scale_tendsto
#print axioms SeparableSize.centralBinom_scale_tendsto
#print axioms SeparableSize.smallSchroder_scale_tendsto
