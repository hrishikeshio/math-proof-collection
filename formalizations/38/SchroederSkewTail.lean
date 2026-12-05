import SchroederTail
import SchroederLaw

/-!
# The sharp skew-step coefficient

The ordered side-list weights have a simple generating function. Their
autocorrelation is the one-sided coefficient sequence for the skew step.
-/

noncomputable section
open Filter
open scoped Topology

namespace SchroederSkewTail

open SeparableSize (radius radius_bounds tailScale singularCoefficient)
open SchroederAtoms (criticalMass)

/-- Coefficients of the scaled ordered side-list generating function. -/
def listCoefficient : ℕ → ℝ
  | 0 => 1
  | 1 => radius
  | n + 2 => 2 * ((Nat.smallSchroder (n + 2) : ℝ) * radius ^ (n + 2))

theorem listCoefficient_eq {n : ℕ} (hn : 2 ≤ n) :
    listCoefficient n = 2 * ((Nat.smallSchroder n : ℝ) * radius ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rfl

theorem listCoefficient_nonneg (n : ℕ) : 0 ≤ listCoefficient n := by
  match n with
  | 0 => norm_num [listCoefficient]
  | 1 => exact radius_bounds.1.le
  | n + 2 =>
    rw [listCoefficient_eq (by omega)]
    exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg radius_bounds.1.le _))

private theorem mass_ne_zero : criticalMass ≠ 0 := by
  unfold criticalMass
  have : 0 < 1 - Real.sqrt 2 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact this.ne'

theorem listCoefficient_singleMass (n : ℕ) :
    listCoefficient n = 2 * criticalMass * SchroederLaw.singleMass n +
      (if n = 0 then 1 else 0) - (if n = 1 then radius else 0) := by
  have h :
      2 * criticalMass * SchroederLaw.singleMass n =
      2 * ((SchroederLaw.leafCount n : ℝ) * radius ^ n) := by
    change 2 * criticalMass * (((SchroederLaw.leafCount n : ℝ) * radius ^ n) / criticalMass) = _
    field_simp [mass_ne_zero]
  rw [h]
  match n with
  | 0 => norm_num [listCoefficient, SchroederLaw.leafCount]
  | 1 => simp [listCoefficient, SchroederLaw.leafCount]; ring
  | n + 2 => simp [listCoefficient, SchroederLaw.leafCount]

theorem listCoefficient_hasSum : HasSum listCoefficient (Real.sqrt 2) := by
  have h := ((SchroederLaw.singleMass_normalized.mul_left (2 * criticalMass)).add
    (hasSum_ite_eq (0 : ℕ) (1 : ℝ))).sub (hasSum_ite_eq (1 : ℕ) radius)
  have hval : 2 * criticalMass * 1 + 1 - radius = Real.sqrt 2 := by
    unfold radius criticalMass
    ring
  rw [hval] at h
  exact h.congr_fun listCoefficient_singleMass

theorem listCoefficient_scale_tendsto :
    Tendsto (fun n => tailScale n * listCoefficient n) atTop
      (𝓝 (singularCoefficient / Real.sqrt Real.pi)) := by
  have h := SeparableSize.smallSchroder_scale_tendsto.const_mul (2 : ℝ)
  have hval : 2 * (singularCoefficient / (2 * Real.sqrt Real.pi)) =
      singularCoefficient / Real.sqrt Real.pi := by ring
  rw [hval] at h
  refine h.congr' (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  change 2 * (tailScale n * ((Nat.smallSchroder n : ℝ) * radius ^ n)) =
    tailScale n * listCoefficient n
  rw [listCoefficient_eq hn]
  ring

private theorem listCoefficient_shift_tendsto (j : ℕ) :
    Tendsto (fun k => tailScale k * listCoefficient (k + j)) atTop
      (𝓝 (singularCoefficient / Real.sqrt Real.pi)) := by
  have ht : Tendsto (fun n : ℕ => n + j) atTop atTop := (tendsto_add_atTop_iff_nat j).2 tendsto_id
  have h := (SeparableSize.tailScale_add_ratio_tendsto j).mul (listCoefficient_scale_tendsto.comp ht)
  have h' : Tendsto (fun k => (tailScale k / tailScale (k + j)) *
      (tailScale (k + j) * listCoefficient (k + j))) atTop
        (𝓝 (singularCoefficient / Real.sqrt Real.pi)) := by
    simpa only [one_mul, Function.comp_apply] using h
  refine h'.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hn' : 0 < n + j := by omega
  have hne : tailScale (n + j) ≠ 0 := by unfold tailScale; positivity
  rw [← mul_assoc, div_mul_cancel₀ _ hne]

private theorem listCoefficient_scale_bound {n : ℕ} (hn : 2 ≤ n) :
    tailScale n * listCoefficient n ≤ 1 / 2 := by
  have h := (SeparableSize.smallSchroder_size_bounds hn).2
  change tailScale n * ((Nat.smallSchroder n : ℝ) * radius ^ n) ≤ 1 / 4 at h
  rw [listCoefficient_eq hn]
  linarith only [h]

/-- The nonnegative-displacement autocorrelation of the side-size lists.
The zero displacement needs a separate subtraction for the empty pair. -/
def correlation (k : ℕ) : ℝ := ∑' j : ℕ, listCoefficient j * listCoefficient (j + k)

def skewTailCoefficient : ℝ := Real.sqrt (2 / Real.pi) * singularCoefficient

/-- The leading tail constant for positive displacements of the side-list
autocorrelation. -/
theorem correlation_scale_tendsto :
    Tendsto (fun k => tailScale k * correlation k) atTop (𝓝 skewTailCoefficient) := by
  let f := fun k j : ℕ => listCoefficient j * (tailScale k * listCoefficient (k + j))
  have hf (j : ℕ) : Tendsto (fun k => f k j) atTop
      (𝓝 (listCoefficient j * (singularCoefficient / Real.sqrt Real.pi))) :=
    (listCoefficient_shift_tendsto j).const_mul (listCoefficient j)
  have hbound : ∀ᶠ k in atTop, ∀ j : ℕ, ‖f k j‖ ≤ listCoefficient j * (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk j
    have hs : tailScale k ≤ tailScale (k + j) := by
      unfold tailScale
      gcongr <;> omega
    have hk' : 2 ≤ k + j := by omega
    have hn : 0 ≤ f k j := mul_nonneg (listCoefficient_nonneg _) (mul_nonneg
      (by unfold tailScale; positivity) (listCoefficient_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hs (listCoefficient_nonneg _)).trans (listCoefficient_scale_bound hk'))
      (listCoefficient_nonneg _)
  have h := tendsto_tsum_of_dominated_convergence (listCoefficient_hasSum.summable.mul_right (1 / 2 : ℝ)) hf hbound
  have he (k : ℕ) : (∑' j, f k j) = tailScale k * correlation k := by
    rw [correlation, ← tsum_mul_left]
    apply tsum_congr
    intro j
    unfold f
    rw [Nat.add_comm k j]
    ring
  have hval : Real.sqrt 2 * (singularCoefficient / Real.sqrt Real.pi) = skewTailCoefficient := by
    unfold skewTailCoefficient
    rw [Real.sqrt_div (by norm_num)]
    ring
  simpa only [he, tsum_mul_right, listCoefficient_hasSum.tsum_eq, hval] using h

end SchroederSkewTail

#print axioms SchroederSkewTail.listCoefficient_hasSum
#print axioms SchroederSkewTail.correlation_scale_tendsto
