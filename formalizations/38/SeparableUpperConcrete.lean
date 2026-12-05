import SeparableUpper
import SchroederSizeRatio
import SchroederTreeCount

/-!
The actual Schröder cardinalities and the monotone critical size weights
discharge the finite size-count comparison. The two quantitative infinite-spine
inputs remain the cutoff coverage and the survival bound for the same prefixes.
-/

noncomputable section
open Filter
open scoped Topology

namespace SeparableSource.SchroederChildren

theorem critical_weight_le_count_ratio {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (positive terminal : Bool) :
    criticalRadius ^ (n - m) ≤ (Nat.card (SignedPerm terminal m) : ℝ) /
      (Nat.card (SignedPerm positive n) : ℝ) := by
  have hn := hm.trans hmn
  rw [card_signed_permutations_eq_smallSchroder terminal hm,
    card_signed_permutations_eq_smallSchroder positive hn]
  have hr := SeparableSize.radius_bounds.1
  have hsize := (le_div_iff₀ (SeparableSize.sizeWeight_pos hn)).1
    (SeparableSize.sizeWeight_ratio hm hmn).1
  have hpow : SeparableSize.radius ^ n =
      SeparableSize.radius ^ (n - m) * SeparableSize.radius ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have hpos : (0 : ℝ) < Nat.smallSchroder n := by
    have hp := SeparableSize.sizeWeight_pos hn
    unfold SeparableSize.sizeWeight at hp
    exact pos_of_mul_pos_left hp (pow_nonneg hr.le _)
  apply (le_div_iff₀ hpos).2
  apply le_of_mul_le_mul_right ?_ (pow_pos hr m)
  simp only [one_mul, SeparableSize.sizeWeight, hpow] at hsize
  calc
    criticalRadius ^ (n - m) * (Nat.smallSchroder n : ℝ) * SeparableSize.radius ^ m =
        (Nat.smallSchroder n : ℝ) *
          (SeparableSize.radius ^ (n - m) * SeparableSize.radius ^ m) := by
      change SeparableSize.radius ^ (n - m) * (Nat.smallSchroder n : ℝ) *
        SeparableSize.radius ^ m = _
      ring
    _ ≤ _ := hsize

def CowanPrefixInputs.withSizeRatio {β ε : ℝ} (input : CowanPrefixInputs β ε) :
    CowanUpperInputs β ε where
  toCowanPrefixInputs := input
  ratioConstant := 0
  ratio_nonneg := le_rfl
  countRatio := by
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn positive r hr
    have hs := input.eligible positive n r hr
    have hm : 2 ≤ n - r.sideSize := by omega
    have hdiff : n - (n - r.sideSize) = r.sideSize := by omega
    simpa only [zero_mul, sub_zero, one_mul, hdiff] using
      critical_weight_le_count_ratio hm (Nat.sub_le n r.sideSize) positive r.bottomSign

/-- The only inputs are the quantitative cutoff and survival estimates. The
finite counting, size-ratio transfer, and negation of Cowan's limits are proved. -/
theorem excludes_cowan_of_actual_prefixes {β ε : ℝ} (hβ : 1 < β) (hε : 0 < ε)
    (input : CowanPrefixInputs β ε) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw :=
  excludes_cowan_of_prefix_estimates hβ hε input.withSizeRatio

theorem excludes_cowan_of_actual_three_halves {ε : ℝ} (hε : 0 < ε)
    (input : CowanPrefixInputs (3 / 2 : ℝ) ε) : ¬ PositiveLogLaw ∧ ¬ ExactLogLaw :=
  (excludes_cowan_of_actual_prefixes (by norm_num) hε input).2

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.critical_weight_le_count_ratio
#print axioms SeparableSource.SchroederChildren.excludes_cowan_of_actual_three_halves
