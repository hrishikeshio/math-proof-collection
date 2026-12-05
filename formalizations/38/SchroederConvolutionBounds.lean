import Mathlib

/-! Power-sum estimates used to bound the middle and far parts of the
logarithmic Green convolution. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace SchroederConvolution

theorem sum_inv_sqrt_le (n : ℕ) :
    (∑ k ∈ Finset.range n, (Real.sqrt ((k : ℝ) + 1))⁻¹) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    let a := Real.sqrt (n : ℝ)
    let b := Real.sqrt ((n : ℝ) + 1)
    have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
    have ha2 : a ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hstep : b⁻¹ ≤ 2 * (b - a) := by
      rw [← one_div]
      apply (div_le_iff₀ hb).2
      nlinarith only [ha2, hb2, sq_nonneg (b - a)]
    change (∑ k ∈ Finset.range n, (Real.sqrt ((k : ℝ) + 1))⁻¹) + b⁻¹ ≤ 2 * b
    linarith [ih]

theorem power_tail_le {a : ℝ} (ha : a < -1) {N : ℕ} (hN : 0 < N) :
    (∑' j : ℕ, ((j + N + 1 : ℕ) : ℝ) ^ a) ≤ (N : ℝ) ^ (a + 1) / (-a - 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hanti : AntitoneOn (fun t : ℝ => t ^ a) (Ici (N : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hN'.trans_le hx) hxy (by linarith)
  have hInt := integrableOn_Ioi_rpow_of_lt ha hN'
  have hpos : ∀ t ∈ Ioi (N : ℝ), 0 ≤ t ^ a := fun t ht =>
    Real.rpow_nonneg (hN'.le.trans ht.out.le) _
  have h := AntitoneOn.tsum_comp_add_le_integral N hanti hInt hpos
  rw [integral_Ioi_rpow_of_lt ha hN'] at h
  rw [show -a - 1 = -(a + 1) by ring, div_neg, ← neg_div]
  exact h

def farPower (N : ℕ) (a : ℝ) (e : ℤ) : ℝ :=
  if N < e.natAbs then (e.natAbs : ℝ) ^ a else 0

theorem summable_farPower (N : ℕ) {a : ℝ} (ha : a < -1) : Summable (farPower N a) := by
  have hs : Summable (fun n : ℕ => farPower N a (n : ℤ)) := by
    apply (Real.summable_nat_rpow.mpr ha).of_nonneg_of_le
    · intro n
      unfold farPower
      split <;> positivity
    · intro n
      simp only [farPower, Int.natAbs_natCast]
      split
      · rfl
      · positivity
  exact summable_int_iff_summable_nat_and_neg.2 ⟨hs, by simpa only [farPower, Int.natAbs_neg] using hs⟩

/-- The two-sided integer tail of a power has an explicit integral bound. -/
theorem farPower_tsum_le {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : a < -1) :
    (∑' e : ℤ, farPower N a e) ≤ 2 * ((N : ℝ) ^ (a + 1) / (-a - 1)) := by
  have hS := summable_farPower N ha
  have hEven : (farPower N a).Even := fun e => by simp [farPower]
  have hSN : Summable (fun n : ℕ => farPower N a ((n + 1 : ℕ) : ℤ)) :=
    ((summable_int_iff_summable_nat_and_neg.mp hS).1).comp_injective (add_left_injective 1)
  have hsum := hSN.sum_add_tsum_nat_add N
  have hzero : (∑ j ∈ Finset.range N, farPower N a ((j + 1 : ℕ) : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hle := Finset.mem_range.mp hj
    simp only [farPower, Int.natAbs_natCast, if_neg (show ¬ N < j + 1 by omega)]
  have ht : (∑' j : ℕ, farPower N a ((j + N + 1 : ℕ) : ℤ)) =
      ∑' j : ℕ, ((j + N + 1 : ℕ) : ℝ) ^ a := by
    apply tsum_congr
    intro j
    simp only [farPower, Int.natAbs_natCast, if_pos (show N < j + N + 1 by omega)]
  rw [hzero, zero_add, ht] at hsum
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hS,
    show farPower N a 0 = 0 by simp [farPower], zero_add,
    tsum_pnat_eq_tsum_succ (f := fun j : ℕ => farPower N a (j : ℤ)), ← hsum, two_nsmul, ← two_mul]
  exact mul_le_mul_of_nonneg_left (power_tail_le ha hN) (by norm_num)

/-- A fixed logarithmic power grows at most like a quarter-power of the
ratio of arguments. This keeps the far convolution tail summable with the
correct logarithmic factor at the cutoff. -/
theorem log_pow_ratio_le (p : ℕ) {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    (Real.log y) ^ p ≤ ((4 : ℝ) * (p + 1) + 1) ^ p * (Real.log x) ^ p * (y / x) ^ (1 / 4 : ℝ) := by
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  let u := y / x
  have hu : 1 ≤ u := (le_div_iff₀ hx0).2 (by simpa using hxy)
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  let B := (4 : ℝ) * (p + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  let v := u ^ B⁻¹
  have hv : 1 ≤ v := Real.one_le_rpow hu (inv_nonneg.mpr hB.le)
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hvLog : Real.log u = B * Real.log v := by
    dsimp [v]
    rw [Real.log_rpow hu0, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  have hlogu : Real.log u ≤ B * v := by
    rw [hvLog]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hv0).trans (sub_le_self _ zero_le_one)) hB.le
  have hy : y = x * u := by dsimp [u]; field_simp [hx0.ne']
  have hly : Real.log y ≤ Real.log x * (1 + Real.log u) := by
    rw [hy, Real.log_mul hx0.ne' hu0.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlogx) (Real.log_nonneg hu)]
  have huv : 1 + Real.log u ≤ (B + 1) * v := by linarith
  have hl : Real.log y ≤ Real.log x * ((B + 1) * v) :=
    hly.trans (mul_le_mul_of_nonneg_left huv (zero_le_one.trans hlogx))
  have hylog : 0 ≤ Real.log y := by
    rw [hy, Real.log_mul hx0.ne' hu0.ne']
    exact add_nonneg (zero_le_one.trans hlogx) (Real.log_nonneg hu)
  have hp1 : v ^ p ≤ u ^ (1 / 4 : ℝ) := by
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    apply Real.rpow_le_rpow_of_exponent_le hu
    dsimp [B]
    have h := (div_le_iff₀ (show (0 : ℝ) < 4 * (p + 1) by positivity)).2
      (show (p : ℝ) ≤ (1 / 4 : ℝ) * (4 * (p + 1)) by linarith)
    simpa only [div_eq_inv_mul] using h
  calc
    _ ≤ (Real.log x * ((B + 1) * v)) ^ p := pow_le_pow_left₀ hylog hl _
    _ = (B + 1) ^ p * (Real.log x) ^ p * v ^ p := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp1 (by positivity)

def greenEnvelope (z : ℤ) : ℝ := (Real.sqrt (2 + (z.natAbs : ℝ)))⁻¹

def sourceEnvelope (p : ℕ) (e : ℤ) : ℝ :=
  (Real.log (2 + (e.natAbs : ℝ))) ^ p / (2 + (e.natAbs : ℝ))

def tailConstant (p : ℕ) : ℝ := ((4 : ℝ) * (p + 1) + 1) ^ p

/-- Outside twice the target size, the product is bounded by a summable
`−5/4` power at the cost of a `−1/4` power of the cutoff. -/
theorem far_envelope_product_le (p n : ℕ) (e : ℤ) (hn : Real.exp 1 ≤ 2 + (n : ℝ))
    (he : 2 * n ≤ e.natAbs) :
    greenEnvelope ((n : ℤ) - e) * sourceEnvelope p e ≤
      2 * tailConstant p * (Real.log (2 + (n : ℝ))) ^ p * (2 + (n : ℝ)) ^ (-(1 / 4 : ℝ)) *
        (2 + (e.natAbs : ℝ)) ^ (-(5 / 4 : ℝ)) := by
  let x := (2 : ℝ) + n
  let y := (2 : ℝ) + (e.natAbs : ℝ)
  let z := (2 : ℝ) + (((n : ℤ) - e).natAbs : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hTwo : (2 : ℝ) * n ≤ e.natAbs := by exact_mod_cast he
  have hxy : x ≤ y := by dsimp [x, y]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have htri : (e.natAbs : ℝ) ≤ n + (((n : ℤ) - e).natAbs : ℝ) := by
    have hh := Int.natAbs_sub_le (n : ℤ) ((n : ℤ) - e)
    rw [show (n : ℤ) - ((n : ℤ) - e) = e by omega, Int.natAbs_natCast] at hh
    exact_mod_cast hh
  have hyz : y ≤ 4 * z := by dsimp [y, z]; linarith [Nat.cast_nonneg (α := ℝ) ((n : ℤ) - e).natAbs]
  have hS : Real.sqrt y ≤ 2 * Real.sqrt z := by
    have h := Real.sqrt_le_sqrt hyz
    rwa [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), show Real.sqrt 4 = 2 by norm_num] at h
  have hG : (Real.sqrt z)⁻¹ ≤ 2 / Real.sqrt y := by
    rw [← one_div]
    apply (div_le_div_iff₀ (Real.sqrt_pos.2 hz) (Real.sqrt_pos.2 hy)).2
    simpa only [one_mul] using hS
  have hF := log_pow_ratio_le p hn hxy
  have hNum : 0 ≤ (Real.log y) ^ p / y := by
    apply div_nonneg _ hy.le
    apply pow_nonneg
    exact Real.log_nonneg (by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) e.natAbs])
  change (Real.sqrt z)⁻¹ * ((Real.log y) ^ p / y) ≤ _
  calc
    _ ≤ (2 / Real.sqrt y) * ((tailConstant p * (Real.log x) ^ p * (y / x) ^ (1 / 4 : ℝ)) / y) :=
      mul_le_mul hG (div_le_div_of_nonneg_right hF hy.le) hNum (by positivity)
    _ = _ := by
      change (2 / Real.sqrt y) * ((tailConstant p * (Real.log x) ^ p * (y / x) ^ (1 / 4 : ℝ)) / y) =
        2 * tailConstant p * (Real.log x) ^ p * x ^ (-(1 / 4 : ℝ)) * y ^ (-(5 / 4 : ℝ))
      rw [Real.sqrt_eq_rpow, Real.div_rpow hy.le hx.le, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
      have he' : y ^ (5 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = y ^ (1 / 2 : ℝ) * y := by
        calc
          _ = y ^ ((5 / 4 : ℝ) + 1 / 4) := (Real.rpow_add hy _ _).symm
          _ = y ^ ((1 / 2 : ℝ) + 1) := by norm_num
          _ = _ := by rw [Real.rpow_add hy, Real.rpow_one]
      have hpow : y ^ (1 / 4 : ℝ) / (y ^ (1 / 2 : ℝ) * y) = (y ^ (5 / 4 : ℝ))⁻¹ := by
        rw [← one_div]
        apply (div_eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos hy _).ne' hy.ne')
          (Real.rpow_pos_of_pos hy _).ne').2
        simpa only [one_mul, mul_comm (y ^ (1 / 4 : ℝ))] using he'
      calc
        _ = 2 * tailConstant p * Real.log x ^ p * (x ^ (1 / 4 : ℝ))⁻¹ *
            (y ^ (1 / 4 : ℝ) / (y ^ (1 / 2 : ℝ) * y)) := by
          field_simp [hx.ne', hy.ne', (Real.rpow_pos_of_pos hx _).ne', (Real.rpow_pos_of_pos hy _).ne']
        _ = _ := by rw [hpow]
end SchroederConvolution

#print axioms SchroederConvolution.sum_inv_sqrt_le
#print axioms SchroederConvolution.power_tail_le
#print axioms SchroederConvolution.farPower_tsum_le
#print axioms SchroederConvolution.log_pow_ratio_le
#print axioms SchroederConvolution.far_envelope_product_le
