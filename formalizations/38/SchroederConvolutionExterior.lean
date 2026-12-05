import SchroederConvolutionBounds
import SchroederConvolutionMass

/-! Bounds on the two pieces outside the fixed central window of the
critical logarithmic convolution. -/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace SchroederConvolution

theorem greenEnvelope_nonneg (e : ℤ) : 0 ≤ greenEnvelope e := by
  unfold greenEnvelope
  positivity

theorem sourceEnvelope_nonneg (p : ℕ) (e : ℤ) : 0 ≤ sourceEnvelope p e := by
  unfold sourceEnvelope
  apply div_nonneg _ (by positivity)
  apply pow_nonneg
  exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) e.natAbs])

private theorem green_interval_le (N : ℕ) :
    (∑ e ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), greenEnvelope e) ≤
      4 * Real.sqrt ((N : ℝ) + 1) := by
  rw [symmetric_sum greenEnvelope (fun e => by simp [greenEnvelope]) N]
  have hs : (∑ i ∈ Finset.range (N + 1), greenEnvelope (i : ℤ)) ≤
      ∑ i ∈ Finset.range (N + 1), (Real.sqrt ((i : ℝ) + 1))⁻¹ := by
    apply Finset.sum_le_sum
    intro i _
    simp only [greenEnvelope, Int.natAbs_natCast]
    have hp : 0 < Real.sqrt ((i : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    exact inv_le_inv₀ (Real.sqrt_pos.2 (by positivity)) hp |>.2
      (Real.sqrt_le_sqrt (by ring_nf; norm_num))
  have he := hs.trans (sum_inv_sqrt_le (N + 1))
  rw [Nat.cast_succ] at he
  linarith [greenEnvelope_nonneg 0]

def middle (η : ℝ) (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter (fun e => e ∉ central η n)

/-- The finite middle interval costs at most a square-root factor in its
Green sum. Its source weight is uniformly of logarithmic size over `n`. -/
theorem middle_envelope_sum_le (p n : ℕ) {η : ℝ} (hη : 0 < η) (hn : 0 < n) :
    (∑ e ∈ middle η n, greenEnvelope ((n : ℤ) - e) * sourceEnvelope p e) ≤
      (8 * (2 : ℝ) ^ p / η) * (Real.log (2 + (n : ℝ))) ^ p / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let B := (2 : ℝ) ^ p * (Real.log (2 + (n : ℝ))) ^ p
  have hlog : 0 ≤ Real.log (2 + (n : ℝ)) := by
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hB : 0 ≤ B := mul_nonneg (by positivity) (pow_nonneg hlog _)
  have hSrc (e : ℤ) (he : e ∈ middle η n) : sourceEnvelope p e ≤ B / (η * n) := by
    obtain ⟨hnear, hfar⟩ := Finset.mem_filter.mp he
    have habs : e.natAbs ≤ 2 * n := by
      have hm := Finset.mem_Icc.mp hnear
      have hh := abs_le.mpr hm
      rw [← Int.natCast_natAbs] at hh
      exact_mod_cast hh
    have hLower : η * n < (e.natAbs : ℝ) := by
      have hN : Nat.floor (η * n) < e.natAbs := by
        by_contra! h
        apply hfar
        have hi : (e.natAbs : ℤ) ≤ (Nat.floor (η * n) : ℤ) := by exact_mod_cast h
        rw [Int.natCast_natAbs] at hi
        exact Finset.mem_Icc.mpr (abs_le.mp hi)
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hN)
    have hUpper : 2 + (e.natAbs : ℝ) ≤ (2 + (n : ℝ)) ^ 2 := by
      have hi : (e.natAbs : ℝ) ≤ 2 * n := by exact_mod_cast habs
      nlinarith
    have hlog' := Real.log_le_log (show (0 : ℝ) < 2 + (e.natAbs : ℝ) by positivity) hUpper
    rw [Real.log_pow] at hlog'
    have hPow := pow_le_pow_left₀ (Real.log_nonneg (by
      linarith [Nat.cast_nonneg (α := ℝ) e.natAbs])) hlog' p
    simp only [Nat.cast_ofNat, mul_pow] at hPow
    unfold sourceEnvelope
    exact (div_le_div_of_nonneg_right hPow (by positivity)).trans
      (div_le_div_of_nonneg_left hB (mul_pos hη hn0) (by linarith))
  have hGreen : (∑ e ∈ middle η n, greenEnvelope ((n : ℤ) - e)) ≤ 8 * Real.sqrt n := by
    let g (e : ℤ) := (n : ℤ) - e
    have hinj : Function.Injective g := fun x y e => by dsimp [g] at e; omega
    have hSubset : (middle η n).image g ⊆ Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)) := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
      have hh := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
      exact Finset.mem_Icc.mpr ⟨by dsimp [g]; omega, by dsimp [g]; omega⟩
    have hS : Real.sqrt ((3 : ℝ) * n + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hh := Real.sqrt_le_sqrt (show (3 : ℝ) * n + 1 ≤ 4 * n by linarith)
      rwa [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), show Real.sqrt 4 = 2 by norm_num] at hh
    calc
      _ = ∑ z ∈ (middle η n).image g, greenEnvelope z :=
        (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
      _ ≤ ∑ z ∈ Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)), greenEnvelope z :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubset fun z _ _ => greenEnvelope_nonneg z
      _ ≤ 4 * Real.sqrt ((3 : ℝ) * n + 1) := by exact_mod_cast green_interval_le (3 * n)
      _ ≤ _ := by linarith
  calc
    _ ≤ ∑ e ∈ middle η n, greenEnvelope ((n : ℤ) - e) * (B / (η * n)) :=
      Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hSrc e he) (greenEnvelope_nonneg _)
    _ ≤ (8 * Real.sqrt (n : ℝ)) * (B / (η * n)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hGreen (div_nonneg hB (by positivity))
    _ = _ := by
      have hSqrt : Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
        field_simp [hn0.ne', (Real.sqrt_pos.2 hn0).ne']
        simpa only [pow_two] using Real.sq_sqrt hn0.le
      calc
        _ = (8 * B / η) * (Real.sqrt (n : ℝ) / (n : ℝ)) := by
          field_simp [hη.ne', hn0.ne']
        _ = _ := by rw [hSqrt]; dsimp [B]; ring

def farEnvelope (p n : ℕ) (e : ℤ) : ℝ :=
  if 2 * n < e.natAbs then greenEnvelope ((n : ℤ) - e) * sourceEnvelope p e else 0

theorem far_envelope_sum_le (p n : ℕ) (hn : 0 < n) (hexp : Real.exp 1 ≤ 2 + (n : ℝ)) :
    Summable (farEnvelope p n) ∧
      (∑' e : ℤ, farEnvelope p n e) ≤
        16 * tailConstant p * (Real.log (2 + (n : ℝ))) ^ p / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let B := 2 * tailConstant p * (Real.log (2 + (n : ℝ))) ^ p
  let K := B * (2 + (n : ℝ)) ^ (-(1 / 4 : ℝ))
  have hlog : 0 ≤ Real.log (2 + (n : ℝ)) := by
    exact Real.log_nonneg (by linarith)
  have hB : 0 ≤ B := by
    unfold B tailConstant
    exact mul_nonneg (by positivity) (pow_nonneg hlog _)
  have hK : 0 ≤ K := mul_nonneg hB (Real.rpow_nonneg (by positivity) _)
  have hpoint (e : ℤ) : farEnvelope p n e ≤ K * farPower (2 * n) (-(5 / 4 : ℝ)) e := by
    by_cases he : 2 * n < e.natAbs
    · unfold farEnvelope farPower
      rw [if_pos he, if_pos he]
      refine (far_envelope_product_le p n e hexp he.le).trans ?_
      apply mul_le_mul_of_nonneg_left _ hK
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < e.natAbs by omega))
        (by linarith) (by norm_num)
    · simp [farEnvelope, farPower, he]
  have hdom := (summable_farPower (2 * n) (by norm_num : (-(5 / 4) : ℝ) < -1)).mul_left K
  have hSummable := hdom.of_nonneg_of_le (fun e => by
    unfold farEnvelope
    split
    · exact mul_nonneg (greenEnvelope_nonneg _) (sourceEnvelope_nonneg p _)
    · exact le_rfl) hpoint
  refine ⟨hSummable, ?_⟩
  have hN : 0 < 2 * n := Nat.mul_pos (by decide) hn
  have hpow := farPower_tsum_le hN (by norm_num : (-(5 / 4) : ℝ) < -1)
  have hpow' : (∑' e : ℤ, farPower (2 * n) (-(5 / 4 : ℝ)) e) ≤
      8 * ((2 : ℝ) * n) ^ (-(1 / 4 : ℝ)) := by
    refine hpow.trans_eq ?_
    push_cast
    norm_num [div_eq_mul_inv]
    ring
  have hpowX : (2 + (n : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by norm_num)
  have hpowN : ((2 : ℝ) * n) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by norm_num)
  calc
    _ ≤ ∑' e : ℤ, K * farPower (2 * n) (-(5 / 4 : ℝ)) e := hSummable.tsum_le_tsum hpoint hdom
    _ ≤ K * (8 * ((2 : ℝ) * n) ^ (-(1 / 4 : ℝ))) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hpow' hK
    _ ≤ (B * (n : ℝ) ^ (-(1 / 4 : ℝ))) * (8 * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
      dsimp [K]
      gcongr
    _ = _ := by
      have he : (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = (Real.sqrt n)⁻¹ := by
        rw [← Real.rpow_add hn0, Real.sqrt_eq_rpow, ← Real.rpow_neg hn0.le]
        norm_num
      rw [show (B * (n : ℝ) ^ (-(1 / 4 : ℝ))) * (8 * (n : ℝ) ^ (-(1 / 4 : ℝ))) =
        8 * B * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ))) by ring,
        he, div_eq_mul_inv]
      dsimp only [B]
      ring

private theorem central_subset_middle_interval {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) (n : ℕ) :
    central η n ⊆ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) := by
  intro e he
  have hcut : Nat.floor (η * n) ≤ 2 * n := by
    have h := Nat.floor_le (mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n))
    have h' := mul_le_mul_of_nonneg_right (show η ≤ (2 : ℝ) by linarith) (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast h.trans h'
  have hh := Finset.mem_Icc.mp he
  have hcut' : (Nat.floor (η * n) : ℤ) ≤ 2 * n := by exact_mod_cast hcut
  exact Finset.mem_Icc.mpr ⟨(neg_le_neg hcut').trans hh.1, hh.2.trans hcut'⟩

/-- The two exterior bounds control the complement of the central window
for any Green and source functions with the indicated pointwise envelopes. -/
theorem convolution_exterior_bound (G F : ℤ → ℝ) (p n : ℕ) {Cg Cf η : ℝ}
    (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hη : 0 < η) (hη' : η < 1 / 2)
    (hn : 0 < n) (hexp : Real.exp 1 ≤ 2 + (n : ℝ))
    (hG : ∀ z, |G z| ≤ Cg * greenEnvelope z) (hF : ∀ e, |F e| ≤ Cf * sourceEnvelope p e) :
    Summable (fun e : ℤ => |G ((n : ℤ) - e) * F e|) ∧
    |(∑' e : ℤ, G ((n : ℤ) - e) * F e) - ∑ e ∈ central η n, G ((n : ℤ) - e) * F e| ≤
      (Cg * Cf * (8 * (2 : ℝ) ^ p / η + 16 * tailConstant p)) *
        (Real.log (2 + (n : ℝ))) ^ p / Real.sqrt n := by
  classical
  let w (e : ℤ) := G ((n : ℤ) - e) * F e
  let u (e : ℤ) := if e ∈ central η n then w e else 0
  let v (e : ℤ) := if e ∈ middle η n then w e else 0
  let t (e : ℤ) := if 2 * n < e.natAbs then w e else 0
  have hUZero (e : ℤ) (h : e ∉ central η n) : u e = 0 := if_neg h
  have hVZero (e : ℤ) (h : e ∉ middle η n) : v e = 0 := if_neg h
  have hu : Summable u := summable_of_ne_finset_zero hUZero
  have hv : Summable v := summable_of_ne_finset_zero hVZero
  have hDom (e : ℤ) : |w e| ≤ Cg * Cf * (greenEnvelope ((n : ℤ) - e) * sourceEnvelope p e) := by
    change |G ((n : ℤ) - e) * F e| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (hG _) (hF e) (abs_nonneg _) (mul_nonneg hCg (greenEnvelope_nonneg _))).trans_eq (by ring)
  obtain ⟨hFarS, hFar⟩ := far_envelope_sum_le p n hn hexp
  have htPoint (e : ℤ) : |t e| ≤ Cg * Cf * farEnvelope p n e := by
    by_cases h : 2 * n < e.natAbs
    · simpa [t, farEnvelope, h] using hDom e
    · simp [t, farEnvelope, h]
  have htNorm : Summable (fun e => |t e|) :=
    (hFarS.mul_left (Cg * Cf)).of_nonneg_of_le (fun _ => abs_nonneg _) htPoint
  have ht : Summable t := by
    have he : Summable (fun e => ‖t e‖) := by simpa only [Real.norm_eq_abs] using htNorm
    exact he.of_norm
  have hsum (e : ℤ) : w e = u e + v e + t e := by
    have hIn : e ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ↔ ¬ 2 * n < e.natAbs := by
      rw [not_lt]
      constructor
      · intro h
        have he := abs_le.mpr (Finset.mem_Icc.mp h)
        rw [← Int.natCast_natAbs] at he
        exact_mod_cast he
      · intro h
        have he : (e.natAbs : ℤ) ≤ 2 * (n : ℤ) := by exact_mod_cast h
        rw [Int.natCast_natAbs] at he
        exact Finset.mem_Icc.mpr (abs_le.mp he)
    by_cases hc : e ∈ central η n
    · have hno := hIn.1 (central_subset_middle_interval hη hη' n hc)
      have hm : e ∉ middle η n := fun hm => (Finset.mem_filter.mp hm).2 hc
      simp only [u, v, t, if_pos hc, if_neg hm, if_neg hno, add_zero]
    · by_cases h : 2 * n < e.natAbs
      · have hno : e ∉ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) := fun he => hIn.1 he h
        have hm : e ∉ middle η n := fun hm => hno (Finset.mem_filter.mp hm).1
        simp only [u, v, t, if_neg hc, if_neg hm, if_pos h, zero_add]
      · have hin := hIn.2 h
        have hm : e ∈ middle η n := Finset.mem_filter.mpr ⟨hin, hc⟩
        simp only [u, v, t, if_neg hc, if_pos hm, if_neg h, zero_add, add_zero]
  have hAbsU : Summable (fun e => |u e|) :=
    summable_of_ne_finset_zero (s := central η n) fun e h => by rw [hUZero e h, abs_zero]
  have hAbsV : Summable (fun e => |v e|) :=
    summable_of_ne_finset_zero (s := middle η n) fun e h => by rw [hVZero e h, abs_zero]
  have hAbsW : Summable (fun e => |w e|) :=
    ((hAbsU.add hAbsV).add htNorm).of_nonneg_of_le (fun _ => abs_nonneg _) fun e => by
      rw [hsum e]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine ⟨hAbsW, ?_⟩
  have hUSum : (∑' e, u e) = ∑ e ∈ central η n, w e := by
    rw [tsum_eq_sum hUZero]
    exact Finset.sum_congr rfl fun e he => by simp [u, he]
  have hVSum : (∑' e, v e) = ∑ e ∈ middle η n, w e := by
    rw [tsum_eq_sum hVZero]
    exact Finset.sum_congr rfl fun e he => by simp [v, he]
  have hsplit : (∑' e, w e) - ∑ e ∈ central η n, w e =
      (∑ e ∈ middle η n, w e) + ∑' e, t e := by
    rw [tsum_congr hsum, (hu.add hv).tsum_add ht, hu.tsum_add hv, hUSum, hVSum]
    ring
  have hMid : |∑ e ∈ middle η n, w e| ≤
      Cg * Cf * ((8 * (2 : ℝ) ^ p / η) * Real.log (2 + (n : ℝ)) ^ p / Real.sqrt n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum := Finset.sum_le_sum fun e (_ : e ∈ middle η n) => hDom e
    rw [← Finset.mul_sum] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (middle_envelope_sum_le p n hη hn) (mul_nonneg hCg hCf))
  have hFar' : |∑' e, t e| ≤
      Cg * Cf * (16 * tailConstant p * Real.log (2 + (n : ℝ)) ^ p / Real.sqrt n) := by
    have hNorm : Summable (fun e => ‖t e‖) := by simpa only [Real.norm_eq_abs] using htNorm
    have hs := htNorm.tsum_le_tsum htPoint (hFarS.mul_left (Cg * Cf))
    rw [tsum_mul_left] at hs
    have hAbs : |∑' e, t e| ≤ ∑' e, |t e| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hNorm
    exact hAbs.trans (hs.trans (mul_le_mul_of_nonneg_left hFar (mul_nonneg hCg hCf)))
  change |(∑' e, w e) - ∑ e ∈ central η n, w e| ≤ _
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add hMid hFar')).trans_eq (by ring)

end SchroederConvolution

#print axioms SchroederConvolution.middle_envelope_sum_le
#print axioms SchroederConvolution.far_envelope_sum_le
#print axioms SchroederConvolution.convolution_exterior_bound
