import SchroederConvolutionExterior

/-! The critical convolution coefficient from the two asymptotic
equivalents, with the middle and far remainders bounded separately. -/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace SchroederConvolution

private theorem exterior_negligible (G F : ℤ → ℝ) (p : ℕ) {Cg Cf η : ℝ}
    (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hη : 0 < η) (hη' : η < 1 / 2)
    (hG : ∀ z, |G z| ≤ Cg * greenEnvelope z) (hF : ∀ e, |F e| ≤ Cf * sourceEnvelope p e) :
    Tendsto (fun n : ℕ => Real.sqrt n / (Real.log n) ^ (p + 1) *
      ((∑' e : ℤ, G ((n : ℤ) - e) * F e) - ∑ e ∈ central η n, G ((n : ℤ) - e) * F e))
      atTop (𝓝 0) := by
  let C := Cg * Cf * (8 * (2 : ℝ) ^ p / η + 16 * tailConstant p)
  let K := C * (2 : ℝ) ^ p
  have hC : 0 ≤ C := by
    unfold C tailConstant
    positivity
  have hLog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hLog
  have hLim : Tendsto (fun n : ℕ => K / Real.log n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul K
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp 1)
  filter_upwards [(Metric.tendsto_nhds.mp hLim) ε hε, eventually_ge_atTop (max N 2)] with n hSmall hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 2).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 2).trans hn
  have hExp : Real.exp 1 ≤ 2 + (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hd : 0 < Real.log (n : ℝ) ^ (p + 1) := pow_pos hlog _
  have hge : (2 : ℝ) + n ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (show (0 : ℝ) ≤ n + 1 by positivity)]
  have hu := Real.log_le_log (show (0 : ℝ) < 2 + n by positivity) hge
  rw [Real.log_pow, Nat.cast_ofNat] at hu
  have hpow := pow_le_pow_left₀ (Real.log_nonneg (show (1 : ℝ) ≤ 2 + n by linarith)) hu p
  rw [mul_pow] at hpow
  let err := (∑' e : ℤ, G ((n : ℤ) - e) * F e) - ∑ e ∈ central η n, G ((n : ℤ) - e) * F e
  have hErr : |err| ≤ C * (Real.log (2 + (n : ℝ))) ^ p / Real.sqrt n :=
    (convolution_exterior_bound G F p n hCg hCf hη hη' (by exact_mod_cast hn0) hExp hG hF).2
  rw [Real.dist_eq, sub_zero] at hSmall ⊢
  change |Real.sqrt n / Real.log (n : ℝ) ^ (p + 1) * err| < ε
  rw [abs_mul, abs_of_pos (div_pos hs hd)]
  calc
    _ ≤ Real.sqrt n / Real.log (n : ℝ) ^ (p + 1) *
        (C * (Real.log (2 + (n : ℝ))) ^ p / Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hErr (div_nonneg hs.le hd.le)
    _ = C * (Real.log (2 + (n : ℝ))) ^ p / Real.log (n : ℝ) ^ (p + 1) := by field_simp
    _ ≤ C * ((2 : ℝ) ^ p * Real.log (n : ℝ) ^ p) / Real.log (n : ℝ) ^ (p + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hd.le
    _ = K / Real.log n := by
      dsimp [K]
      rw [pow_succ]
      field_simp [hlog.ne']
    _ ≤ |K / Real.log n| := le_abs_self _
    _ < ε := hSmall

private theorem even_envelope_of_eventual (H E : ℤ → ℝ) (hH : ∀ e, H (-e) = H e)
    (hE : ∀ e, E (-e) = E e) (hpos : ∀ e, 0 < E e) {K : ℝ} (hK : 0 ≤ K)
    (he : ∀ᶠ n : ℕ in atTop, |H n| ≤ K * E n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, |H e| ≤ C * E e := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let uptake (n : ℕ) := |H n| / E n
  have hU (n : ℕ) : 0 ≤ uptake n := div_nonneg (abs_nonneg _) (hpos n).le
  let C := K + ∑ n ∈ Finset.range N, uptake n
  have hC : 0 ≤ C := add_nonneg hK (Finset.sum_nonneg fun n _ => hU n)
  have ht (n : ℕ) : |H n| ≤ C * E n := by
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hU j)) (hpos n).le)
    · have hs := Finset.single_le_sum (fun j _ => hU j) (Finset.mem_range.mpr (lt_of_not_ge hn))
      exact (div_le_iff₀ (hpos n)).1 (hs.trans (le_add_of_nonneg_left hK))
  refine ⟨C, hC, fun e => ?_⟩
  cases e with
  | ofNat n => exact ht n
  | negSucc n =>
    have hcast : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by
      simp only [Int.negSucc_eq, Int.natCast_succ]
    rw [hcast, hH, hE]
    exact ht (n + 1)

theorem green_global_envelope (G : ℤ → ℝ) (γ : ℝ) (hEven : ∀ e, G (-e) = G e)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, |G e| ≤ C * greenEnvelope e := by
  refine even_envelope_of_eventual G greenEnvelope hEven (fun e => by simp [greenEnvelope])
    (fun e => by unfold greenEnvelope; positivity) (K := 2 * (|γ| + 1)) (by positivity) ?_
  have hBound := (Metric.tendsto_nhds.mp hG) 1 (by norm_num)
  filter_upwards [hBound, eventually_ge_atTop (1 : ℕ)] with n hE hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hs : Real.sqrt (2 + (n : ℝ)) ≤ 2 * Real.sqrt n := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) + n ≤ 4 * n by linarith)
    rwa [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), show Real.sqrt 4 = 2 by norm_num] at h
  rw [Real.dist_eq] at hE
  have hAbs := abs_add_le (Real.sqrt n * G n - γ) γ
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hAbs
  simp only [greenEnvelope, Int.natAbs_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by positivity))).2
  have hp := mul_le_mul_of_nonneg_left hs (abs_nonneg (G n))
  nlinarith only [hp, hAbs, hE]

theorem source_global_envelope (F : ℤ → ℝ) (p : ℕ) (c : ℝ) (hEven : ∀ e, F (-e) = F e)
    (hF : Tendsto (fun n : ℕ => F n / SchroederLogSums.term p n) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, |F e| ≤ C * sourceEnvelope p e := by
  refine even_envelope_of_eventual F (sourceEnvelope p) hEven (fun e => by simp [sourceEnvelope])
    (fun e => by
      unfold sourceEnvelope
      exact div_pos (pow_pos (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) e.natAbs])) _) (by positivity))
    (K := 3 * (|c| + 1)) (by positivity) ?_
  have hBound := (Metric.tendsto_nhds.mp hF) 1 (by norm_num)
  filter_upwards [hBound, eventually_ge_atTop (2 : ℕ)] with n hE hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have ht : 0 < SchroederLogSums.term p n := div_pos (pow_pos hl _) hn0
  rw [Real.dist_eq] at hE
  have hAbs := abs_add_le (F n / SchroederLogSums.term p n - c) c
  rw [sub_add_cancel, abs_div, abs_of_pos ht] at hAbs
  have hh : |F n| ≤ (|c| + 1) * SchroederLogSums.term p n := by
    apply (div_le_iff₀ ht).1
    linarith
  have hlog := pow_le_pow_left₀ hl.le (Real.log_le_log hn0 (by linarith : (n : ℝ) ≤ 2 + n)) p
  have hterm : SchroederLogSums.term p n ≤ 3 * sourceEnvelope p n := by
    simp only [SchroederLogSums.term, sourceEnvelope, Int.natAbs_natCast]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hn0 (by positivity)).2
    have hthree : (2 : ℝ) + n ≤ 3 * n := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ (2 : ℝ) + n by positivity),
      mul_le_mul_of_nonneg_left hthree (pow_nonneg
        (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + n)) p)]
  exact hh.trans ((mul_le_mul_of_nonneg_left hterm (by positivity)).trans_eq (by ring))

/-- Translation of the shifted square-root envelope costs only a constant. -/
theorem greenEnvelope_translate (x y e : ℤ) :
    greenEnvelope (x - e) ≤ Real.sqrt (1 + ((y - x).natAbs : ℝ)) * greenEnvelope (y - e) := by
  have hz : y - e = (y - x) + (x - e) := by ring
  have hsum : ((y - e).natAbs : ℝ) ≤ (y - x).natAbs + (x - e).natAbs := by
    rw [hz]
    exact_mod_cast (Int.natAbs_add_le (y - x) (x - e))
  have hp : (2 : ℝ) + ((y - e).natAbs : ℝ) ≤
      (1 + ((y - x).natAbs : ℝ)) * (2 + ((x - e).natAbs : ℝ)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (y - x).natAbs)
      (Nat.cast_nonneg (α := ℝ) (x - e).natAbs)]
  have hh := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 + ((y - x).natAbs : ℝ))] at hh
  unfold greenEnvelope
  rw [← one_div, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))).2
    (by simpa only [one_mul] using hh)

/-- The equivalent envelopes give convergence of the convolution at every
integer displacement, including the finite core. -/
theorem summable_critical_convolution (G F : ℤ → ℝ) (p : ℕ) (γ c : ℝ)
    (hGEven : ∀ e, G (-e) = G e) (hFEven : ∀ e, F (-e) = F e)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ))
    (hF : Tendsto (fun n : ℕ => F n / SchroederLogSums.term p n) atTop (𝓝 c)) (x : ℤ) :
    Summable (fun e : ℤ => G (x - e) * F e) := by
  obtain ⟨Cg, hCg, hGen⟩ := green_global_envelope G γ hGEven hG
  obtain ⟨Cf, hCf, hFen⟩ := source_global_envelope F p c hFEven hF
  obtain ⟨m, hm⟩ := exists_nat_ge (Real.exp 1)
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hhexp : Real.exp 1 ≤ 2 + (n : ℝ) := by
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast (Nat.le_succ m)
    linarith
  have hS := (convolution_exterior_bound greenEnvelope (sourceEnvelope p) p n
    (Cg := 1) (Cf := 1) (η := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn hhexp (fun e => by simp [abs_of_nonneg (greenEnvelope_nonneg e)])
    (fun e => by simp [abs_of_nonneg (sourceEnvelope_nonneg p e)])).1
  let K := Cg * Cf * Real.sqrt (1 + (((n : ℤ) - x).natAbs : ℝ))
  have hDom (e : ℤ) : |G (x - e) * F e| ≤
      K * |greenEnvelope ((n : ℤ) - e) * sourceEnvelope p e| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (greenEnvelope_nonneg _) (sourceEnvelope_nonneg p _))]
    calc
      _ ≤ (Cg * greenEnvelope (x - e)) * (Cf * sourceEnvelope p e) :=
        mul_le_mul (hGen _) (hFen _) (abs_nonneg _) (mul_nonneg hCg (greenEnvelope_nonneg _))
      _ ≤ (Cg * (Real.sqrt (1 + (((n : ℤ) - x).natAbs : ℝ)) * greenEnvelope ((n : ℤ) - e))) *
          (Cf * sourceEnvelope p e) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (greenEnvelope_translate x n e) hCg)
          (mul_nonneg hCf (sourceEnvelope_nonneg p e))
      _ = _ := by dsimp [K]; ring
  have hAbs := (hS.mul_left K).of_nonneg_of_le (fun e => abs_nonneg (G (x - e) * F e)) hDom
  have hNorm : Summable (fun e : ℤ => ‖G (x - e) * F e‖) :=
    by simpa only [Real.norm_eq_abs] using hAbs
  exact hNorm.of_norm

/-- A critical even source with `log^p(n)/n` decay adds one power of the
logarithm to the even Green convolution, with the exact coefficient. -/
theorem normalized_critical_convolution (G F : ℤ → ℝ) (p : ℕ) (γ c : ℝ)
    (hGEven : ∀ e, G (-e) = G e) (hFEven : ∀ e, F (-e) = F e) (hFNonneg : ∀ e, 0 ≤ F e)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ))
    (hF : Tendsto (fun n : ℕ => F n / SchroederLogSums.term p n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Real.sqrt n / (Real.log n) ^ (p + 1) *
      ∑' e : ℤ, G ((n : ℤ) - e) * F e) atTop (𝓝 (2 * γ * c / (p + 1 : ℝ))) := by
  obtain ⟨Cg, hCg, hGen⟩ := green_global_envelope G γ hGEven hG
  obtain ⟨Cf, hCf, hFen⟩ := source_global_envelope F p c hFEven hF
  have h := normalized_convolution_of_localization G F p γ (2 * c / (p + 1 : ℝ)) hG hFNonneg
    (fun η hη _ => central_mass_limit F p c η hη hFEven hF)
    (fun _ hη hη' => exterior_negligible G F p hCg hCf hη hη' hGen hFen)
  rwa [show γ * (2 * c / (p + 1 : ℝ)) = 2 * γ * c / (p + 1 : ℝ) by ring] at h

end SchroederConvolution

#print axioms SchroederConvolution.normalized_critical_convolution
