import SchroederConvolution
import SchroederLogSums

/-! The central mass of an even logarithmic weight has the coefficient
given by the positive harmonic sum, counted on both sides of zero. -/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace SchroederConvolution

theorem symmetric_sum (F : ℤ → ℝ) (hF : ∀ x, F (-x) = F x) (m : ℕ) :
    (∑ e ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), F e) = 2 * (∑ i ∈ Finset.range (m + 1), F i) - F 0 := by
  let L := Finset.Ico (-(m : ℤ)) 0
  let R := Finset.Ioc (0 : ℤ) m
  let P := Finset.Icc (0 : ℤ) m
  have hNeg : (∑ e ∈ L, F e) = ∑ e ∈ R, F e := by
    refine Finset.sum_bij (fun e _ => -e) ?_ ?_ ?_ ?_
    · intro e he
      have hl := Finset.mem_Ico.mp he
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro e₁ _ e₂ _ h
      omega
    · intro e he
      have hr := Finset.mem_Ioc.mp he
      exact ⟨-e, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro e _
      exact (hF e).symm
  have hUnion : Finset.Icc (-(m : ℤ)) (m : ℤ) = L ∪ P := by
    ext e
    simp only [Finset.mem_Icc, Finset.mem_union, L, P, Finset.mem_Ico]
    omega
  have hdisj : Disjoint L P := Finset.disjoint_left.mpr fun e hL hP =>
    ((Finset.mem_Ico.mp hL).2.not_ge (Finset.mem_Icc.mp hP).1)
  have hP : P = insert 0 R := by
    ext e
    simp only [P, R, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hz : (0 : ℤ) ∉ R := by simp [R]
  have hSumP : (∑ e ∈ P, F e) = ∑ i ∈ Finset.range (m + 1), F i := by
    unfold P
    rw [Int.Icc_eq_finset_map, Finset.sum_map]
    simp [Function.Embedding.trans_apply]
  rw [hUnion, Finset.sum_union hdisj, hNeg, ← hSumP, hP, Finset.sum_insert hz]
  ring

private theorem log_cutoff_ratio (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => Real.log ((Nat.floor (η * n) + 1 : ℕ) : ℝ) / Real.log n)
      atTop (𝓝 1) := by
  have hLog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hLog
  have hl : Tendsto (fun n : ℕ => 1 + Real.log η * (Real.log n)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv.const_mul (Real.log η))
  have hu : Tendsto (fun n : ℕ => 1 + Real.log (η + 1) * (Real.log n)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv.const_mul (Real.log (η + 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hf : η * n ≤ ((Nat.floor (η * n) + 1 : ℕ) : ℝ) := by
      exact (Nat.lt_floor_add_one _).le.trans_eq (Nat.cast_succ _).symm
    have hh := Real.log_le_log (mul_pos hη (zero_lt_one.trans hnR)) hf
    rw [Real.log_mul hη.ne' (zero_lt_one.trans hnR).ne'] at hh
    have hln := Real.log_pos hnR
    have hdiv := div_le_div_of_nonneg_right hh hln.le
    rw [add_div, div_self hln.ne', div_eq_mul_inv] at hdiv
    exact add_comm (Real.log η * (Real.log n)⁻¹) 1 ▸ hdiv
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hf : ((Nat.floor (η * n) + 1 : ℕ) : ℝ) ≤ (η + 1) * n := by
      rw [Nat.cast_succ]
      linarith [Nat.floor_le (mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n))]
    have hh := Real.log_le_log (show (0 : ℝ) < ((Nat.floor (η * n) + 1 : ℕ) : ℝ) by positivity) hf
    rw [Real.log_mul (show (η + 1) ≠ 0 by positivity) (zero_lt_one.trans hnR).ne'] at hh
    have hln := Real.log_pos hnR
    have hdiv := div_le_div_of_nonneg_right hh hln.le
    rw [add_div, div_self hln.ne', div_eq_mul_inv] at hdiv
    exact add_comm (Real.log (η + 1) * (Real.log n)⁻¹) 1 ▸ hdiv

/-- The central interval carries the entire leading harmonic-log mass. -/
theorem central_mass_limit (F : ℤ → ℝ) (p : ℕ) (c η : ℝ) (hη : 0 < η)
    (hEven : ∀ x, F (-x) = F x)
    (hF : Tendsto (fun n : ℕ => F n / SchroederLogSums.term p n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ e ∈ central η n, F e) / (Real.log n) ^ (p + 1)) atTop
      (𝓝 (2 * c / (p + 1 : ℝ))) := by
  let cutoff (n : ℕ) := Nat.floor (η * n) + 1
  have hfloor : Tendsto (fun n : ℕ => Nat.floor (η * n)) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).const_mul_atTop hη)
  have hcut : Tendsto cutoff atTop atTop := (tendsto_add_atTop_nat 1).comp hfloor
  have hmass := (SchroederLogSums.partial_sum_of_equivalent p (fun n => F n) c hF).comp hcut
  have hratio := (log_cutoff_ratio η hη).pow (p + 1)
  rw [one_pow] at hratio
  let positiveSum (n : ℕ) := ∑ i ∈ Finset.range (cutoff n), F i
  have hpos : Tendsto (fun n : ℕ => positiveSum n / (Real.log n) ^ (p + 1)) atTop
      (𝓝 (c / (p + 1 : ℝ))) := by
    have h := hmass.mul hratio
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hcut.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ)] with n hc hn
    have hcutLog := Real.log_pos (show (1 : ℝ) < cutoff n by exact_mod_cast (show 1 < cutoff n by omega))
    have hnLog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
    change positiveSum n / Real.log (cutoff n) ^ (p + 1) *
      (Real.log (cutoff n) / Real.log n) ^ (p + 1) = _
    rw [div_pow]
    field_simp [hcutLog.ne', hnLog.ne']
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => (Real.log n) ^ (p + 1)) atTop atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity)).comp hlog
    refine h.congr (fun n => ?_)
    change (Real.log n) ^ ((p + 1 : ℕ) : ℝ) = (Real.log n) ^ (p + 1)
    rw [Real.rpow_natCast]
  have hzero : Tendsto (fun n : ℕ => F 0 / (Real.log n) ^ (p + 1)) atTop (𝓝 0) := by
    have hInv : Tendsto (fun n : ℕ => ((Real.log n) ^ (p + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hp
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (F 0)
  have hfinal := (hpos.const_mul 2).sub hzero
  rw [sub_zero, ← mul_div_assoc] at hfinal
  refine hfinal.congr (fun n => ?_)
  rw [central, symmetric_sum F hEven, sub_div, mul_div_assoc]

end SchroederConvolution

#print axioms SchroederConvolution.central_mass_limit
