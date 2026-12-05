import Mathlib

/-!
An abstract concentration argument for the limiting constant in manuscript 38.
At time n, `m n y` is the joint mass of survival and the walk ending at y.
This can be applied separately according to the initial sign.

Author: Hrishikesh Huilgolkar.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace SeparableSurvival

/-- An exact estimate in terms of the mass and first moment outside the
concentration window. Both errors are needed when survival tends to zero. -/
theorem terminal_discrepancy {m w : ℤ → ℝ} {L η : ℝ} (bad : Set ℤ)
    [DecidablePred (· ∈ bad)] (hm : ∀ y, 0 ≤ m y) (hw : ∀ y, 0 ≤ w y)
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hmSum : Summable m)
    (hwSum : Summable (fun y => m y * w y))
    (hbulk : ∀ y ∉ bad, |L - w y| ≤ η * w y) :
    |L * (∑' y, m y) - (∑' y, m y * w y)| ≤
      η * (∑' y, m y * w y) + ∑' y, if y ∈ bad then m y * (L + w y) else 0 := by
  let err := fun y => m y * L - m y * w y
  let tail := fun y => if y ∈ bad then m y * (L + w y) else 0
  have hsSum : Summable (fun y => m y * (L + w y)) := by
    simpa only [mul_add] using (hmSum.mul_right L).add hwSum
  have tailSum : Summable tail :=
    Summable.of_nonneg_of_le (fun y => by dsimp [tail]; split_ifs <;> positivity [hm y, hw y])
      (fun y => by dsimp [tail]; split_ifs <;> first | rfl | positivity [hm y, hw y]) hsSum
  have bigSum := (hwSum.mul_left η).add tailSum
  have point (y : ℤ) : ‖err y‖ ≤ η * (m y * w y) + tail y := by
    rw [Real.norm_eq_abs]
    change |m y * L - m y * w y| ≤ η * (m y * w y) + tail y
    rw [← mul_sub, abs_mul, abs_of_nonneg (hm y)]
    dsimp only [tail]
    by_cases hy : y ∈ bad
    · rw [if_pos hy]
      have hb : |L - w y| ≤ L + w y := abs_sub_le_iff.mpr ⟨by linarith [hw y], by linarith⟩
      nlinarith [mul_le_mul_of_nonneg_left hb (hm y), mul_nonneg hη (mul_nonneg (hm y) (hw y))]
    · rw [if_neg hy, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (hbulk y hy) (hm y)]
  have norms := Summable.of_nonneg_of_le (fun y => norm_nonneg (err y)) point bigSum
  have bound := (norm_tsum_le_tsum_norm norms).trans (norms.tsum_le_tsum point bigSum)
  rw [Real.norm_eq_abs] at bound
  simpa only [err, (hmSum.mul_right L).tsum_sub hwSum, tsum_mul_right,
    (hwSum.mul_left η).tsum_add tailSum, tsum_mul_left, tail, mul_comm L] using bound

/-- If the unnormalized terminal harmonic moment is A, and the moments lost
outside arbitrarily sharp concentration windows tend to zero, then the
renormalized survival probability tends to precisely A. -/
theorem survival_limit {m : ℕ → ℤ → ℝ} {w : ℤ → ℝ} {L : ℕ → ℝ} {A : ℝ}
    (hw : ∀ y, 0 ≤ w y) (hm : ∀ n y, 0 ≤ m n y) (hL : ∀ n, 0 ≤ L n)
    (hms : ∀ n, Summable (m n)) (hws : ∀ n, Summable (fun y => m n y * w y))
    (hA : ∀ n, (∑' y, m n y * w y) = A)
    (hcon : ∀ η : ℝ, 0 < η → ∃ bad : ℕ → Set ℤ,
      (∀ n y, y ∉ bad n → |L n - w y| ≤ η * w y) ∧
      Tendsto (fun n => ∑' y, (bad n).indicator (fun z => m n z * (L n + w z)) y) atTop (𝓝 0)) :
    Tendsto (fun n => L n * ∑' y, m n y) atTop (𝓝 A) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hA0 : 0 ≤ A := (hA 0) ▸ tsum_nonneg (fun y => mul_nonneg (hm 0 y) (hw y))
  let η := ε / (2 * (A + 1))
  have heta : 0 < η := div_pos hε (by positivity)
  have heq : η * (2 * (A + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨bad, hbulk, htail⟩ := hcon η heta
  obtain ⟨N, hN⟩ := (htail.eventually_lt_const (half_pos hε)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  have hb := terminal_discrepancy (bad n) (hm n) hw (hL n) heta.le (hms n) (hws n) (hbulk n)
  rw [hA n] at hb
  have ht := hN n hn
  simp only [Set.indicator_apply] at ht
  rw [Real.dist_eq]
  linarith

end SeparableSurvival

#print axioms SeparableSurvival.terminal_discrepancy
#print axioms SeparableSurvival.survival_limit
