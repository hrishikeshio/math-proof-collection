import Mathlib

/-! Uniform localization for a critical convolution with Green weight
asymptotic to a constant divided by the square root of the displacement. -/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace SchroederConvolution

def central (η : ℝ) (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(Nat.floor (η * n) : ℤ)) (Nat.floor (η * n) : ℤ)

private theorem central_abs {η : ℝ} (hη : 0 ≤ η) {n : ℕ} {e : ℤ}
    (he : e ∈ central η n) : |(e : ℝ)| ≤ η * n := by
  have hm := Finset.mem_Icc.mp he
  have hlo : -((Nat.floor (η * n) : ℕ) : ℝ) ≤ (e : ℝ) := by exact_mod_cast hm.1
  have hhi : (e : ℝ) ≤ ((Nat.floor (η * n) : ℕ) : ℝ) := by exact_mod_cast hm.2
  exact (abs_le.mpr ⟨hlo, hhi⟩).trans (Nat.floor_le (mul_nonneg hη (Nat.cast_nonneg n)))

private theorem sqrt_ratio_bound {η n z : ℝ} (hη : 0 ≤ η) (hhalf : η ≤ 1 / 2)
    (hn : 0 < n) (hclose : |n - z| ≤ η * n) :
    n / 2 ≤ z ∧ Real.sqrt n / Real.sqrt z ≤ 2 ∧
      |Real.sqrt n / Real.sqrt z - 1| ≤ 2 * η := by
  have hz : n / 2 ≤ z := by
    have hnz := (le_abs_self (n - z)).trans hclose
    nlinarith [mul_le_mul_of_nonneg_right hhalf hn.le]
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  let a := Real.sqrt n
  let b := Real.sqrt z
  have ha : 0 < a := Real.sqrt_pos.2 hn
  have hb : 0 < b := Real.sqrt_pos.2 hz0
  have hsqA : a ^ 2 = n := Real.sq_sqrt hn.le
  have hsqB : b ^ 2 = z := Real.sq_sqrt hz0.le
  have htwo : a / b ≤ 2 := by
    apply (div_le_iff₀ hb).2
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a + 2 * b by positivity)]
  have hd : 0 < b * (a + b) := by positivity
  have hnz : |a - b| * (a + b) = |n - z| := by
    rw [← abs_of_nonneg (show 0 ≤ a + b by positivity), ← abs_mul]
    congr 1
    nlinarith
  have hr : |a / b - 1| = |n - z| / (b * (a + b)) := by
    have he : a / b - 1 = (a - b) / b := by field_simp [hb.ne']
    rw [he, abs_div, abs_of_pos hb, ← hnz]
    field_simp [hb.ne', show a + b ≠ 0 by positivity]
  refine ⟨hz, htwo, ?_⟩
  change |a / b - 1| ≤ 2 * η
  rw [hr]
  apply (div_le_iff₀ hd).2
  have hden : n / 2 ≤ b * (a + b) := by nlinarith [mul_nonneg ha.le hb.le]
  exact hclose.trans (by nlinarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ 2 * η by positivity)])

/-- The Green asymptotic is uniform throughout a sufficiently narrow fixed
central fraction of the convolution. The fraction may depend on the desired
accuracy but is independent of the size. -/
theorem eventually_uniform_central (G : ℤ → ℝ) (γ : ℝ)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ)) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ e ∈ central η n,
        |Real.sqrt n * G ((n : ℤ) - e) - γ| ≤ δ := by
  intro δ hδ
  let η := min (1 / 4 : ℝ) (δ / (8 * (|γ| + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨η, hη, hη', ?_⟩
  have hδ' : 0 < δ / 4 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hG (δ / 4) hδ'
  filter_upwards [eventually_ge_atTop (2 * (N + 1))] with n hn
  intro e he
  have hAbs := central_abs hη.le he
  let z := (n : ℤ) - e
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hclose : |(n : ℝ) - (z : ℝ)| ≤ η * n := by
    change |(n : ℝ) - (((n : ℤ) - e : ℤ) : ℝ)| ≤ _
    push_cast
    convert hAbs using 1
    ring_nf
  obtain ⟨hlo, hratio, hdiff⟩ := sqrt_ratio_bound hη.le hη'.le hn0 hclose
  have hz0 : 0 < (z : ℝ) := lt_of_lt_of_le (by positivity) hlo
  have hzi : 0 ≤ z := by exact_mod_cast hz0.le
  have hzc : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hzi
  have hNz : N ≤ z.toNat := by
    have hnR : (2 : ℝ) * ((N : ℝ) + 1) ≤ n := by exact_mod_cast hn
    have hNR : (N : ℝ) ≤ z.toNat := by rw [hzc]; linarith
    exact_mod_cast hNR
  have hg := hN z.toNat hNz
  rw [Real.dist_eq, hzc, Int.toNat_of_nonneg hzi] at hg
  have hηgamma : 2 * η * |γ| ≤ δ / 2 := by
    have hmin := min_le_right (1 / 4 : ℝ) (δ / (8 * (|γ| + 1)))
    have hm := (le_div_iff₀ (show 0 < 8 * (|γ| + 1) by positivity)).1 hmin
    nlinarith [mul_nonneg hη.le (abs_nonneg γ)]
  let ratio := Real.sqrt (n : ℝ) / Real.sqrt (z : ℝ)
  have hratio_pos : 0 ≤ ratio := by dsimp [ratio]; positivity
  have hrew : Real.sqrt (n : ℝ) * G z - γ =
      ratio * (Real.sqrt (z : ℝ) * G z - γ) + (ratio - 1) * γ := by
    dsimp [ratio]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hz0)]
    ring
  change |Real.sqrt (n : ℝ) * G z - γ| ≤ δ
  rw [hrew]
  calc
    _ ≤ |ratio * (Real.sqrt (z : ℝ) * G z - γ)| + |(ratio - 1) * γ| := abs_add_le _ _
    _ = ratio * |Real.sqrt (z : ℝ) * G z - γ| + |ratio - 1| * |γ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hratio_pos]
    _ ≤ 2 * (δ / 4) + 2 * η * |γ| := add_le_add
      (mul_le_mul hratio hg.le (abs_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _))
    _ ≤ δ := by linarith

/-- From the truncated mass limit and the small exterior tail, recover the
coefficient of the full convolution. Both inputs use the same normalization;
the Green coefficient is used only through its pointwise asymptotic. -/
theorem normalized_convolution_of_localization (G F : ℤ → ℝ) (p : ℕ) (γ M : ℝ)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ))
    (hF : ∀ e, 0 ≤ F e)
    (hmass : ∀ η : ℝ, 0 < η → η < 1 / 2 → Tendsto (fun n : ℕ =>
      (∑ e ∈ central η n, F e) / (Real.log n) ^ (p + 1)) atTop (𝓝 M))
    (hTail : ∀ η : ℝ, 0 < η → η < 1 / 2 → Tendsto (fun n : ℕ =>
      Real.sqrt n / (Real.log n) ^ (p + 1) *
        ((∑' e : ℤ, G ((n : ℤ) - e) * F e) - ∑ e ∈ central η n, G ((n : ℤ) - e) * F e))
        atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.sqrt n / (Real.log n) ^ (p + 1) *
      ∑' e : ℤ, G ((n : ℤ) - e) * F e) atTop (𝓝 (γ * M)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (4 * (|M| + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η, hη, hηHalf, hUniform⟩ := eventually_uniform_central G γ hG δ hδ
  let mass (n : ℕ) := (∑ e ∈ central η n, F e) / (Real.log n) ^ (p + 1)
  have hMass := hmass η hη hηHalf
  have hOne : ∀ᶠ n : ℕ in atTop, dist (mass n) M < 1 :=
    (Metric.tendsto_nhds.mp hMass) 1 (by norm_num)
  have hSmall : ∀ᶠ n : ℕ in atTop, dist (mass n) M < ε / (4 * (|γ| + 1)) :=
    (Metric.tendsto_nhds.mp hMass) _ (by positivity)
  have hSmallTail := (Metric.tendsto_nhds.mp (hTail η hη hηHalf)) (ε / 4) (by positivity)
  rw [← eventually_atTop]
  filter_upwards [hUniform, hOne, hSmall, hSmallTail, eventually_ge_atTop (2 : ℕ)]
    with n hUniform hOne hSmall hSmallTail hn
  let scale := (Real.log (n : ℝ)) ^ (p + 1)
  have hscale : 0 < scale := by
    exact pow_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) _
  have hone : mass n ≤ |M| + 1 := by
    rw [Real.dist_eq] at hOne
    linarith [le_abs_self (mass n - M), le_abs_self M]
  let near := ∑ e ∈ central η n, G ((n : ℤ) - e) * F e
  let full := ∑' e : ℤ, G ((n : ℤ) - e) * F e
  let b := Real.sqrt (n : ℝ) / scale
  have hExpand : b * near - γ * mass n =
      ∑ e ∈ central η n, (Real.sqrt n * G ((n : ℤ) - e) - γ) * (F e / scale) := by
    simp only [b, near, mass, scale, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hCentral : |b * near - γ * mass n| ≤ ε / 4 := by
    rw [hExpand]
    calc
      _ ≤ ∑ e ∈ central η n, |(Real.sqrt n * G ((n : ℤ) - e) - γ) * (F e / scale)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ central η n, δ * (F e / scale) := by
        refine Finset.sum_le_sum fun e he => ?_
        have hterm : 0 ≤ F e / scale := div_nonneg (hF e) hscale.le
        rw [abs_mul, abs_of_nonneg hterm]
        exact mul_le_mul_of_nonneg_right (hUniform e he) hterm
      _ = δ * mass n := by rw [← Finset.mul_sum, ← Finset.sum_div]
      _ ≤ δ * (|M| + 1) := mul_le_mul_of_nonneg_left hone hδ.le
      _ = ε / 4 := by
        dsimp [δ]
        field_simp [show |M| + 1 ≠ 0 by positivity]
  have hMassError : |γ * mass n - γ * M| ≤ ε / 4 := by
    rw [Real.dist_eq] at hSmall
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left hSmall.le (abs_nonneg γ)).trans ?_
    apply (le_div_iff₀ (show 0 < (4 : ℝ) by norm_num)).2
    calc
      _ = ε * |γ| / (|γ| + 1) := by field_simp [show |γ| + 1 ≠ 0 by positivity]
      _ ≤ ε := by
        apply (div_le_iff₀ (show 0 < |γ| + 1 by positivity)).2
        nlinarith
      _ = _ := by ring
  have hTailError : |b * full - b * near| ≤ ε / 4 := by
    rw [← mul_sub]
    change |b * (full - near)| ≤ ε / 4
    simpa only [Real.dist_eq, sub_zero] using hSmallTail.le
  change dist (b * full) (γ * M) < ε
  rw [Real.dist_eq]
  have hsplit : b * full - γ * M = (b * full - b * near) + (b * near - γ * mass n) +
      (γ * mass n - γ * M) := by ring
  rw [hsplit]
  calc
    _ ≤ |(b * full - b * near) + (b * near - γ * mass n)| + |γ * mass n - γ * M| := abs_add_le _ _
    _ ≤ (|b * full - b * near| + |b * near - γ * mass n|) + |γ * mass n - γ * M| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ < ε := by linarith

end SchroederConvolution

#print axioms SchroederConvolution.eventually_uniform_central
#print axioms SchroederConvolution.normalized_convolution_of_localization
