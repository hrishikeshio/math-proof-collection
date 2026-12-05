import SchroederCriticalMass

/-!
# Coefficients of the critical Schröder size series

The discriminant of the large Schröder series factors after rescaling by the
critical radius. Its formal square root gives an exact convolution formula
for the scaled small Schröder leaf counts.
-/

noncomputable section

namespace SeparableSize

open Finset PowerSeries

private abbrev PS := PowerSeries ℝ

private def largeSeries : PS := PowerSeries.mk fun n => (Nat.largeSchroder n : ℝ)

private theorem coeff_largeSeries (n : ℕ) :
    coeff n largeSeries = (Nat.largeSchroder n : ℝ) := by
  rw [largeSeries, coeff_mk]

private theorem largeSeries_eq :
    1 + largeSeries * X + largeSeries ^ 2 * X = largeSeries := by
  ext n
  cases n with
  | zero => simp [largeSeries]
  | succ n =>
    change coeff (n + 1) (1 + largeSeries * X + largeSeries ^ 2 * X) =
      coeff (n + 1) largeSeries
    simp only [map_add, coeff_one, n.succ_ne_zero, if_false, zero_add, coeff_succ_mul_X]
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun p => coeff p.1 largeSeries * coeff p.2 largeSeries) n]
    simp only [coeff_largeSeries]
    rw [← Nat.Iio_eq_range (n + 1), Finset.Iio_add_one_eq_Iic]
    exact_mod_cast (Nat.largeSchroder_succ n).symm

private def atomSeries : PS := PowerSeries.mk atom

private theorem coeff_atomSeries (n : ℕ) : coeff n atomSeries = atom n := by
  rw [atomSeries, coeff_mk]

private def quarterCatalan : PS :=
  rescale (1 / 4) (PowerSeries.map (Nat.castRingHom ℝ) catalanSeries)

private theorem quarterCatalan_eq :
    quarterCatalan ^ 2 * (C (1 / 4) * X) + 1 = quarterCatalan := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℝ)) catalanSeries_sq_mul_X_add_one
  simpa [quarterCatalan, rescale_X] using congrArg (rescale (1 / 4 : ℝ)) h

private theorem atomSeries_eq : atomSeries = C (1 / 2) * (quarterCatalan * X) := by
  ext n
  cases n with
  | zero => simp [atomSeries, atom, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [atomSeries, coeff_mk, atom, coeff_C_mul, coeff_succ_mul_X, quarterCatalan,
      coeff_rescale, coeff_map, catalanSeries_coeff, Nat.coe_castRingHom]
    rw [div_pow, one_pow]
    ring

private theorem atom_square_root : (1 - atomSeries) ^ 2 = (1 : PS) - X := by
  have half_sq : (C (1 / 2 : ℝ) : PS) ^ 2 = C (1 / 4) := by
    rw [← map_pow]
    norm_num
  have two_half : (2 : PS) * C (1 / 2) = 1 := by
    norm_cast
    change C (2 : ℝ) * C (1 / 2 : ℝ) = 1
    rw [← map_mul]
    norm_num
  have hsq : atomSeries ^ 2 = X * (quarterCatalan - 1) := by
    calc
      atomSeries ^ 2 = X * (quarterCatalan ^ 2 * (C (1 / 4) * X)) := by
        rw [atomSeries_eq, mul_pow, half_sq]
        ring
      _ = X * (quarterCatalan - 1) := by
        rw [eq_sub_of_add_eq quarterCatalan_eq]
  have htwo : 2 * atomSeries = X * quarterCatalan := by
    rw [atomSeries_eq, ← mul_assoc, two_half]
    ring
  linear_combination hsq - htwo

theorem atomSeries_square_root :
    ((1 : PowerSeries ℝ) - PowerSeries.mk atom) ^ 2 = 1 - X :=
  atom_square_root

private def discriminantRoot : PS := 1 - X - 2 * (largeSeries * X)

private theorem discriminantRoot_sq : discriminantRoot ^ 2 = 1 - 6 * X + X ^ 2 := by
  unfold discriminantRoot
  linear_combination (4 * X) * largeSeries_eq

/-- Formal square root in terms of the large Schröder coefficients. -/
theorem largeSchroder_discriminant :
    ((1 : PowerSeries ℝ) - X - 2 * ((PowerSeries.mk fun n => (Nat.largeSchroder n : ℝ)) * X))^2 =
      1 - 6 * X + X ^ 2 := discriminantRoot_sq

private theorem radius_eq : 1 + radius ^ 2 = 6 * radius := by
  unfold radius
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem discriminantRoot_scaled :
    rescale radius discriminantRoot = (1 - atomSeries) * (1 - rescale (radius ^ 2) atomSeries) := by
  let p : PS := rescale radius discriminantRoot
  let q : PS := (1 - atomSeries) * (1 - rescale (radius ^ 2) atomSeries)
  have hrad : (1 : PS) + C radius ^ 2 = 6 * C radius := by
    simpa only [map_add, map_one, map_pow, map_mul, map_ofNat] using
      congrArg (C (R := ℝ)) radius_eq
  have hp : p ^ 2 = 1 - 6 * (C radius * X) + (C radius * X) ^ 2 := by
    simpa only [p, map_add, map_sub, map_one, map_pow, map_mul, map_ofNat, rescale_X] using
      congrArg (rescale radius) discriminantRoot_sq
  have hq : q ^ 2 = (1 - X) * (1 - C (radius ^ 2) * X) := by
    have h := congrArg (rescale (radius ^ 2)) atom_square_root
    have h' : (1 - rescale (radius ^ 2) atomSeries) ^ 2 = 1 - C (radius ^ 2) * X := by
      simpa only [map_pow, map_sub, map_one, rescale_X] using h
    simp only [q, mul_pow, atom_square_root, h']
  have he : p ^ 2 = q ^ 2 := by
    rw [hp, hq, map_pow]
    linear_combination X * hrad
  have hp0 : coeff 0 p = 1 := by
    simp [p, discriminantRoot, coeff_zero_eq_constantCoeff_apply]
  have hq0 : coeff 0 q = 1 := by
    change coeff 0 ((1 - atomSeries) * (1 - rescale (radius ^ 2) atomSeries)) = 1
    rw [coeff_zero_eq_constantCoeff_apply, map_mul]
    have h0 : constantCoeff atomSeries = 0 := rfl
    have h0' : constantCoeff (rescale (radius ^ 2) atomSeries) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, h0]
    simp [h0, h0']
  have hsum : p + q ≠ 0 := by
    intro h
    have h0 := congrArg (coeff 0) h
    change coeff 0 (p + q) = coeff 0 (0 : PS) at h0
    rw [map_add, map_zero, hp0, hq0] at h0
    norm_num at h0
  have hmul : (p - q) * (p + q) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum)

private theorem coeff_atom_convolution (n : ℕ) :
    coeff n (rescale (radius ^ 2) atomSeries * atomSeries) =
      ∑ j ∈ Finset.Ioo 0 n, (radius ^ 2) ^ j * atom j * atom (n - j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun p => coeff p.1 (rescale (radius ^ 2) atomSeries) * coeff p.2 atomSeries) n]
  simp only [coeff_rescale, coeff_atomSeries]
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Ioo] at hj
    simp only [Finset.mem_range]
    omega
  · intro j hj hji
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ioo] at hji
    have he : j = 0 ∨ j = n := by omega
    rcases he with rfl | rfl <;> simp [atom]

/-- The critical size coefficient is the sum of two Catalan coefficients minus
their convolution. This uses the leaf indexing of Mathlib's `Nat.smallSchroder`. -/
theorem smallSchroder_size_convolution {n : ℕ} (hn : 2 ≤ n) :
    4 * (Nat.smallSchroder n : ℝ) * radius ^ n =
      atom n + (radius ^ 2) ^ n * atom n -
        ∑ j ∈ Finset.Ioo 0 n, (radius ^ 2) ^ j * atom j * atom (n - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : k ≠ 0 := by omega
  have hs : 2 * (Nat.smallSchroder (k + 1) : ℝ) = (Nat.largeSchroder k : ℝ) := by
    exact_mod_cast Nat.two_mul_smallSchroder_succ hk
  have h := congrArg (coeff (k + 1)) discriminantRoot_scaled
  have hlin : coeff (k + 1) (X : PS) = 0 := by
    rw [coeff_X, if_neg (by omega)]
  have htwo : (2 : PS) = C (2 : ℝ) := (map_ofNat (C (R := ℝ)) 2).symm
  have hq : (1 - atomSeries) * (1 - rescale (radius ^ 2) atomSeries) =
      1 - atomSeries - rescale (radius ^ 2) atomSeries +
        rescale (radius ^ 2) atomSeries * atomSeries := by ring
  rw [hq] at h
  simp only [coeff_rescale, discriminantRoot, map_sub, coeff_one, Nat.succ_ne_zero,
    if_false, hlin, htwo, coeff_C_mul, coeff_succ_mul_X, coeff_largeSeries, map_add,
    coeff_atom_convolution, coeff_atomSeries, zero_sub, sub_zero, mul_zero] at h
  rw [← hs] at h
  simp only [Nat.succ_eq_add_one] at ⊢
  linear_combination -h

end SeparableSize

#print axioms SeparableSize.smallSchroder_size_convolution
