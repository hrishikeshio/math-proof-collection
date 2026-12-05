import Mathlib

/-!
# Relative error in the finite-spine comparison

Author: Hrishikesh Huilgolkar.

The estimates below justify combining an absolute error on the initial
record with a conditional error on its continuation. The conditional error
is charged only against the initial records that avoid all early hits.
They also bound a residual hit from joint size-displacement atom bounds.
-/

open Filter
open scoped BigOperators Topology

namespace SeparableTransfer

/-- A pointwise conditional error is multiplied by the eligible early mass. -/
theorem early_safe_transfer {α : Type*} (safe : Finset α)
    (finiteWeight spineWeight finiteAvoid spineAvoid : α → ℝ)
    (ε : ℝ) (hspine : ∀ i ∈ safe, 0 ≤ spineWeight i)
    (havoid : ∀ i ∈ safe, finiteAvoid i ∈ Set.Icc (0 : ℝ) 1)
    (hlate : ∀ i ∈ safe, |finiteAvoid i - spineAvoid i| ≤ ε) :
    |∑ i ∈ safe, (finiteWeight i * finiteAvoid i - spineWeight i * spineAvoid i)| ≤
      (∑ i ∈ safe, |finiteWeight i - spineWeight i|) + ε * ∑ i ∈ safe, spineWeight i := by
  calc
    _ ≤ ∑ i ∈ safe, |finiteWeight i * finiteAvoid i - spineWeight i * spineAvoid i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ safe, (|finiteWeight i - spineWeight i| + ε * spineWeight i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show finiteWeight i * finiteAvoid i - spineWeight i * spineAvoid i =
        (finiteWeight i - spineWeight i) * finiteAvoid i +
          spineWeight i * (finiteAvoid i - spineAvoid i) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (havoid i hi).1, abs_of_nonneg (hspine i hi)]
      exact add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (havoid i hi).2)
        (mul_comm ε (spineWeight i) ▸ mul_le_mul_of_nonneg_left (hlate i hi) (hspine i hi))
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- If both versions omit only a small total mass, that absolute error can
be added to the probability difference after comparison on safe records. -/
theorem with_discarded_mass {finite spine goodFinite goodSpine early late safeMass : ℝ}
    (hf : |finite - goodFinite| ≤ early) (hs : |spine - goodSpine| ≤ early)
    (hg : |goodFinite - goodSpine| ≤ early + late * safeMass) :
    |finite - spine| ≤ 3 * early + late * safeMass := by
  rw [show finite - spine = (finite - goodFinite) + (goodFinite - goodSpine) +
    (goodSpine - spine) by ring]
  have htail : |goodSpine - spine| ≤ early := (abs_sub_comm _ _).trans_le hs
  calc
    _ ≤ (|finite - goodFinite| + |goodFinite - goodSpine|) + |goodSpine - spine| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ ≤ (early + (early + late * safeMass)) + early := add_le_add (add_le_add hf hg) htail
    _ = _ := by ring

/-- The joint atom bound uses both the consumed size and the accumulated
displacement. At each consumed size, the sum of the individual hitting
probabilities is bounded by the expected range of the residual tree. -/
theorem residual_hit_bound {α β : Type*} (sizes : Finset α) (shifts : Finset β)
    (atom hit : α → β → ℝ) (C : ℝ) (rangeBound : α → ℝ)
    (hC : 0 ≤ C) (hatom : ∀ l ∈ sizes, ∀ d ∈ shifts, atom l d ≤ C)
    (hhit : ∀ l ∈ sizes, ∀ d ∈ shifts, 0 ≤ hit l d)
    (hrange : ∀ l ∈ sizes, ∑ d ∈ shifts, hit l d ≤ rangeBound l) :
    (∑ l ∈ sizes, ∑ d ∈ shifts, atom l d * hit l d) ≤ C * ∑ l ∈ sizes, rangeBound l := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  calc
    _ ≤ ∑ d ∈ shifts, C * hit l d :=
      Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_right (hatom l hl d hd) (hhit l hl d hd))
    _ = C * ∑ d ∈ shifts, hit l d := (Finset.mul_sum _ _ _).symm
    _ ≤ C * rangeBound l := mul_le_mul_of_nonneg_left (hrange l hl) hC

/-- After scaling, a bounded early surviving mass times a vanishing
continuation error is negligible. An absolute early error at the same
scale can be combined with it. -/
theorem scaled_error_vanishes {error early late safeMass scale : ℕ → ℝ} {C : ℝ}
    (hscale : ∀ᶠ n in atTop, 0 ≤ scale n)
    (hlate0 : ∀ᶠ n in atTop, 0 ≤ late n)
    (hsafe : ∀ᶠ n in atTop, scale n * safeMass n ≤ C)
    (hbound : ∀ᶠ n in atTop, |error n| ≤ 3 * early n + late n * safeMass n)
    (hearly : Tendsto (fun n => scale n * early n) atTop (𝓝 0))
    (hlate : Tendsto late atTop (𝓝 0)) :
    Tendsto (fun n => scale n * error n) atTop (𝓝 0) := by
  have htop : Tendsto (fun n => 3 * (scale n * early n) + late n * C) atTop (𝓝 0) := by
    simpa using (hearly.const_mul 3).add (hlate.mul_const C)
  have habs : ∀ᶠ n in atTop, |scale n * error n| ≤ 3 * (scale n * early n) + late n * C := by
    filter_upwards [hscale, hlate0, hsafe, hbound] with n hn hln hsn hbn
    rw [abs_mul, abs_of_nonneg hn]
    calc
      scale n * |error n| ≤ scale n * (3 * early n + late n * safeMass n) :=
        mul_le_mul_of_nonneg_left hbn hn
      _ = 3 * (scale n * early n) + late n * (scale n * safeMass n) := by ring
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsn hln)
  have hbottom : Tendsto (fun n => -(3 * (scale n * early n) + late n * C)) atTop (𝓝 0) := by
    simpa only [neg_zero] using htop.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbottom htop
  · filter_upwards [habs] with n hn
    exact (neg_le_neg hn).trans (neg_abs_le _)
  · filter_upwards [habs] with n hn
    exact (le_abs_self _).trans hn

end SeparableTransfer

#print axioms SeparableTransfer.early_safe_transfer
#print axioms SeparableTransfer.with_discarded_mass
#print axioms SeparableTransfer.residual_hit_bound
#print axioms SeparableTransfer.scaled_error_vanishes
