import SchroederSizeSeries

/-!
# Critical size bounds for small Schröder numbers

This verifies the order estimate for the size coefficients used in the
finite-tree comparison for manuscript 38. The square-root size law is a
classical input, also used in Cinna Davis's analysis of separable permutations.
-/

noncomputable section
namespace SeparableSize

/-- The size weight at *each* integer n ≥ 2 lies between explicit multiples
of n to the power −3/2. -/
theorem smallSchroder_size_bounds {n : ℕ} (hn : 2 ≤ n) :
    1/48 ≤ (n:ℝ) * Real.sqrt n * ((Nat.smallSchroder n : ℝ) * radius ^ n) ∧
    (n:ℝ) * Real.sqrt n * ((Nat.smallSchroder n : ℝ) * radius ^ n) ≤ 1/4 := by
  have eqn := smallSchroder_size_convolution hn
  have conv := convolution_bounds n
  have atoms := atom_size_bounds (by omega : 0 < n)
  have hp : 0 ≤ (radius ^ 2)^n * atom n := mul_nonneg (by positivity) (atom_nonneg n)
  have hr : radius ^ 2 ≤ 1 := by
    nlinarith [radius_bounds.1, radius_bounds.2,
      mul_nonneg radius_bounds.1.le (sub_nonneg.mpr radius_bounds.2.le)]
  have hu : (radius ^ 2)^n * atom n ≤ atom n :=
    mul_le_of_le_one_left (atom_nonneg n) (pow_le_one₀ (sq_nonneg _) hr)
  have lo : (1/12:ℝ) * atom n ≤ (Nat.smallSchroder n : ℝ) * radius ^ n := by
    linarith [eqn, conv.2, hp]
  have hi : (Nat.smallSchroder n : ℝ) * radius ^ n ≤ (1/2:ℝ)*atom n := by
    linarith [eqn, conv.1, hu]
  have hw : 0 ≤ (n:ℝ)*Real.sqrt n := by positivity
  constructor
  · nlinarith [atoms.1, mul_le_mul_of_nonneg_left lo hw]
  · nlinarith [atoms.2, mul_le_mul_of_nonneg_left hi hw]

end SeparableSize

#print axioms SeparableSize.smallSchroder_size_bounds
