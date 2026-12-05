import SchroederSkewTail
import SchroederWalk
import SchroederPrefixFourier

/-!
# Exact coefficients of the signed skew-step law

The side-list series is (1+2Q-z=(1-Q)^{-1}). Integer Fourier
inversion identifies the positive side-list correlation with every
summable integer law having the marked skew characteristic.
-/

noncomputable section
open Filter
open scoped ComplexConjugate Topology

namespace SchroederSkewTail

open SchroederAtoms (sideSeries characteristic mode)
open SeparableSize (radius radius_bounds tailScale)

private theorem boundary_norm (t : ℝ) :
    ‖(radius : ℂ) * Complex.exp (Complex.I * t)‖ = radius := by
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos radius_bounds.1]

private theorem sideSeries_product (z : ℂ) :
    (1 + 2 * sideSeries z - z) * (1 - sideSeries z) = 1 := by
  have hd : (SchroederAtoms.discriminant z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) =
      SchroederAtoms.discriminant z := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  unfold sideSeries SchroederAtoms.discriminant
  unfold SchroederAtoms.discriminant at hd
  linear_combination -hd / 8

private theorem mode_zero (t : ℝ) : mode 0 t = 1 := by simp [mode]

private theorem mode_one (t : ℝ) : mode 1 t = Complex.exp (Complex.I * t) := by
  simp [mode]

private theorem listCoefficient_characteristic (t : ℝ) :
    HasSum (fun n : ℕ => (listCoefficient n : ℂ) * mode (n : ℤ) t)
      ((1 - sideSeries ((radius : ℂ) * Complex.exp (Complex.I * t)))⁻¹) := by
  let z := (radius : ℂ) * Complex.exp (Complex.I * t)
  let q := sideSeries z
  have hc := (SchroederLaw.singleMass_characteristic t).mul_left (2 * (SchroederAtoms.criticalMass : ℂ))
  have hp := (hc.add (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).sub (hasSum_ite_eq (1 : ℕ) z)
  have hne : (SchroederAtoms.criticalMass : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold SchroederAtoms.criticalMass
    have : 0 < 1 - Real.sqrt 2 / 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    exact this.ne'
  have hv : 2 * (SchroederAtoms.criticalMass : ℂ) * characteristic t + 1 - z =
      (1 - q)⁻¹ := by
    have hM : 2 * (SchroederAtoms.criticalMass : ℂ) * characteristic t = 2 * q := by
      change 2 * (SchroederAtoms.criticalMass : ℂ) * (q / (SchroederAtoms.criticalMass : ℂ)) = _
      field_simp [hne]
    rw [hM, ← one_div, eq_div_iff]
    · linear_combination sideSeries_product z
    · intro h
      have h' := sideSeries_product z
      change (1 + 2 * q - z) * (1 - q) = 1 at h'
      simp [h] at h'
  rw [hv] at hp
  refine hp.congr_fun (fun n => ?_)
  rw [listCoefficient_singleMass]
  push_cast
  by_cases h0 : n = 0
  · subst n
    simp [mode_zero]
  by_cases h1 : n = 1
  · subst n
    simp [mode_one, z]
    ring
  simp [h0, h1]
  ring

private def signedIndex (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private def pairWeight (p : ℕ × ℕ) : ℝ :=
  if p = (0, 0) then 0 else listCoefficient p.1 * listCoefficient p.2

private theorem pairWeight_nonneg (p : ℕ × ℕ) : 0 ≤ pairWeight p := by
  unfold pairWeight
  split
  · exact le_rfl
  · exact mul_nonneg (listCoefficient_nonneg _) (listCoefficient_nonneg _)

private theorem pairWeight_summable : Summable pairWeight := by
  have hs := listCoefficient_hasSum.summable
  have h := hs.mul_of_nonneg hs listCoefficient_nonneg listCoefficient_nonneg
  apply h.of_nonneg_of_le pairWeight_nonneg
  intro p
  unfold pairWeight
  split
  · exact mul_nonneg (listCoefficient_nonneg _) (listCoefficient_nonneg _)
  · exact le_rfl

private theorem pairWeight_mode (t : ℝ) (p : ℕ × ℕ) :
    (pairWeight p : ℂ) * mode (signedIndex p) t =
      ((listCoefficient p.1 : ℂ) * mode (p.1 : ℤ) t) *
        conj ((listCoefficient p.2 : ℂ) * mode (p.2 : ℤ) t) -
      (if p = (0, 0) then 1 else 0) := by
  by_cases h : p = (0, 0)
  · subst p
    simp [pairWeight, listCoefficient, mode_zero]
  have he : mode (p.1 : ℤ) t * conj (mode (p.2 : ℤ) t) = mode (signedIndex p) t := by
    unfold mode signedIndex
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_natCast, map_natCast]
    push_cast
    congr 1
    ring
  simp only [pairWeight, if_neg h, Complex.ofReal_mul, map_mul, Complex.conj_ofReal, sub_zero]
  rw [mul_mul_mul_comm, he]

private theorem pairWeight_characteristic (t : ℝ) :
    HasSum (fun p => (pairWeight p : ℂ) * mode (signedIndex p) t)
      (SchroederWalk.stepCharacteristic t) := by
  let z := (radius : ℂ) * Complex.exp (Complex.I * t)
  let q := sideSeries z
  let a := fun n : ℕ => (listCoefficient n : ℂ) * mode (n : ℤ) t
  let b := fun n : ℕ => conj (a n)
  have ha : Summable (fun n => ‖a n‖) := by
    simpa only [a, norm_mul, SchroederAtoms.norm_mode, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (listCoefficient_nonneg _)] using listCoefficient_hasSum.summable
  have hb : Summable (fun n => ‖b n‖) := by simpa only [b, Complex.norm_conj] using ha
  have hprod := tsum_mul_tsum_of_summable_norm ha hb
  have hA : (∑' n, a n) = (1 - q)⁻¹ := (listCoefficient_characteristic t).tsum_eq
  have hB : (∑' n, b n) = conj ((1 - q)⁻¹) := by
    unfold b
    rw [← Complex.conj_tsum, hA]
  rw [hA, hB] at hprod
  have hs : HasSum (fun p : ℕ × ℕ => a p.1 * b p.2)
      ((1 - q)⁻¹ * conj ((1 - q)⁻¹)) := by
    rw [hprod]
    exact (summable_mul_of_summable_norm ha hb).hasSum
  have h := hs.sub (hasSum_ite_eq ((0, 0) : ℕ × ℕ) (1 : ℂ))
  have hv : (1 - q)⁻¹ * conj ((1 - q)⁻¹) - 1 = SchroederWalk.stepCharacteristic t := by
    rw [map_inv₀, ← mul_inv, Complex.mul_conj', ← Complex.ofReal_pow]
    have he : (SchroederAtoms.criticalMass : ℂ) * characteristic t = q := by
      change (SchroederAtoms.criticalMass : ℂ) * (q / (SchroederAtoms.criticalMass : ℂ)) = _
      have hne : (SchroederAtoms.criticalMass : ℂ) ≠ 0 := by
        apply Complex.ofReal_ne_zero.mpr
        unfold SchroederAtoms.criticalMass
        have : 0 < 1 - Real.sqrt 2 / 2 := by
          nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
        exact this.ne'
      field_simp [hne]
    change ((‖1 - q‖ ^ 2 : ℝ) : ℂ)⁻¹ - 1 =
      ((1 / ‖1 - (SchroederAtoms.criticalMass : ℂ) * characteristic t‖ ^ 2 - 1 : ℝ) : ℂ)
    rw [he]
    simp only [one_div, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one]
  rw [hv] at h
  exact h.congr_fun (pairWeight_mode t)

/-- The signed mass obtained by taking the difference of the two list
sizes and removing the empty pair. -/
def stepCoefficient (k : ℤ) : ℝ :=
  ∑' p : {p : ℕ × ℕ // signedIndex p = k}, pairWeight p

theorem stepCoefficient_nonneg (k : ℤ) : 0 ≤ stepCoefficient k :=
  tsum_nonneg (fun _ => pairWeight_nonneg _)

private theorem signedIndex_swap (p : ℕ × ℕ) : signedIndex p.swap = -signedIndex p := by
  change (p.2 : ℤ) - p.1 = -((p.1 : ℤ) - p.2)
  ring

private theorem pairWeight_swap (p : ℕ × ℕ) : pairWeight p.swap = pairWeight p := by
  obtain ⟨a, b⟩ := p
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [pairWeight, ha, hb, mul_comm]

theorem stepCoefficient_neg (k : ℤ) : stepCoefficient (-k) = stepCoefficient k := by
  let e : {p : ℕ × ℕ // signedIndex p = k} ≃ {p : ℕ × ℕ // signedIndex p = -k} :=
    { toFun := fun p => ⟨p.1.swap, by rw [signedIndex_swap, p.2]⟩
      invFun := fun p => ⟨p.1.swap, by rw [signedIndex_swap, p.2, neg_neg]⟩
      left_inv := fun p => Subtype.ext (Prod.swap_swap p.1)
      right_inv := fun p => Subtype.ext (Prod.swap_swap p.1) }
  unfold stepCoefficient
  rw [← e.tsum_eq]
  exact tsum_congr fun p => pairWeight_swap p.1

theorem stepCoefficient_summable : Summable stepCoefficient := by
  let e := Equiv.sigmaFiberEquiv signedIndex
  have h : Summable (fun p => pairWeight (e p)) := pairWeight_summable.comp_injective e.injective
  exact h.sigma

theorem stepCoefficient_characteristic (t : ℝ) :
    HasSum (fun k : ℤ => (stepCoefficient k : ℂ) * mode k t)
      (SchroederWalk.stepCharacteristic t) := by
  let f := fun p => (pairWeight p : ℂ) * mode (signedIndex p) t
  have hf : HasSum f (SchroederWalk.stepCharacteristic t) := pairWeight_characteristic t
  refine (hf.tsum_fiberwise signedIndex).congr_fun (fun k => ?_)
  change (stepCoefficient k : ℂ) * mode k t = ∑' p : {p : ℕ × ℕ // signedIndex p = k}, f p.1
  have hk (p : {p : ℕ × ℕ // signedIndex p = k}) : f p.1 = (pairWeight p.1 : ℂ) * mode k t := by
    simp only [f, p.2]
  simp_rw [hk, tsum_mul_right, ← Complex.ofReal_tsum]
  rfl

theorem stepCoefficient_eq_correlation {k : ℕ} (hk : 0 < k) :
    stepCoefficient (k : ℤ) = correlation k := by
  let e : ℕ ≃ {p : ℕ × ℕ // signedIndex p = (k : ℤ)} :=
    { toFun := fun j => ⟨(j + k, j), by unfold signedIndex; push_cast; ring⟩
      invFun := fun p => p.1.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, hp⟩
        change (a : ℤ) - b = k at hp
        apply Subtype.ext
        apply Prod.ext
        · change b + k = a
          omega
        · rfl }
  unfold stepCoefficient correlation
  rw [← e.tsum_eq]
  apply tsum_congr
  intro j
  change pairWeight (j + k, j) = listCoefficient j * listCoefficient (j + k)
  have hne : (j + k, j) ≠ ((0, 0) : ℕ × ℕ) := fun h => by
    have hfst := congrArg Prod.fst h
    change j + k = 0 at hfst
    omega
  simp [pairWeight, hne, mul_comm]

/-- The positive skew-step probabilities have sharp order (k^{-3/2})
and the leading coefficient (sqrt{2/pi},c). -/
theorem stepCoefficient_scale_tendsto :
    Tendsto (fun k : ℕ => tailScale k * stepCoefficient (k : ℤ)) atTop
      (𝓝 skewTailCoefficient) := by
  refine correlation_scale_tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
  change tailScale k * correlation k = tailScale k * stepCoefficient (k : ℤ)
  rw [stepCoefficient_eq_correlation (by omega)]

/-- Product of the leading Green and skew-step constants. -/
theorem greenCoefficient_mul_skewTailCoefficient :
    (1 / (4 * SeparableSize.singularCoefficient * Real.sqrt (2 * Real.pi))) *
      skewTailCoefficient = 1 / (4 * Real.pi) := by
  have hR := (sq_le_sq₀ radius_bounds.1.le (show (0 : ℝ) ≤ 1 / 5 by norm_num)).mpr
    radius_bounds.2.le
  have hc : 0 < SeparableSize.singularCoefficient := by
    unfold SeparableSize.singularCoefficient
    exact div_pos (Real.sqrt_pos.2 (by linarith)) (by norm_num)
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  unfold skewTailCoefficient
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num)]
  field_simp [hc.ne', hπ.ne', h₂.ne', Real.pi_pos.ne']
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- Fourier inversion identifies these coefficients with the probabilities
of any absolutely summable integer law for the actual skew characteristic. -/
theorem eq_stepCoefficient_of_characteristic (k : ℤ) (p : ℤ → ℂ)
    (hp : Summable (fun j => ‖p j‖))
    (hc : ∀ t : ℝ, HasSum (fun j => p j * mode j t) (SchroederWalk.stepCharacteristic t)) :
    p k = (stepCoefficient k : ℂ) := by
  have hs : Summable (fun k : ℤ => ‖(stepCoefficient k : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (stepCoefficient_nonneg _)] using
      stepCoefficient_summable
  exact (SchroederAtoms.fourierCoeff_eq_of_hasSum _ k p hp hc).symm.trans
    (SchroederAtoms.fourierCoeff_eq_of_hasSum _ k (fun k => (stepCoefficient k : ℂ)) hs
      stepCoefficient_characteristic)

end SchroederSkewTail

namespace SeparableSource.SchroederChildren

/-- The actual one-skew-root displacement has the side-list coefficient law. -/
theorem actualSkewStep_eq_stepCoefficient (k : ℤ) :
    (rawPrefixOffset false 1 0 k).toReal = SchroederSkewTail.stepCoefficient k := by
  have hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1 :=
    rootRecord_weight_normalized
  have hs := ENNReal.summable_toReal (f := rawPrefixOffset false 1 0)
    (by rw [rawPrefixOffset_normalized hroot]; exact ENNReal.one_ne_top)
  have hnorm : Summable (fun y : ℤ => ‖((rawPrefixOffset false 1 0 y).toReal : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hs
  apply Complex.ofReal_injective
  apply SchroederSkewTail.eq_stepCoefficient_of_characteristic k _ hnorm
  intro t
  simpa [prefixSkewSteps] using rawPrefixOffset_characteristic false 0 t

theorem actualSkewStep_scale_tendsto :
    Filter.Tendsto (fun k : ℕ => SeparableSize.tailScale k * (rawPrefixOffset false 1 0 (k : ℤ)).toReal)
      Filter.atTop (nhds SchroederSkewTail.skewTailCoefficient) := by
  simp_rw [actualSkewStep_eq_stepCoefficient]
  exact SchroederSkewTail.stepCoefficient_scale_tendsto

theorem actualSkewStep_symmetric (k : ℤ) :
    (rawPrefixOffset false 1 0 (-k)).toReal = (rawPrefixOffset false 1 0 k).toReal := by
  simp_rw [actualSkewStep_eq_stepCoefficient]
  exact SchroederSkewTail.stepCoefficient_neg k

end SeparableSource.SchroederChildren

#print axioms SchroederSkewTail.stepCoefficient_scale_tendsto
#print axioms SchroederSkewTail.eq_stepCoefficient_of_characteristic
#print axioms SchroederSkewTail.greenCoefficient_mul_skewTailCoefficient
#print axioms SeparableSource.SchroederChildren.actualSkewStep_scale_tendsto
#print axioms SeparableSource.SchroederChildren.actualSkewStep_symmetric
