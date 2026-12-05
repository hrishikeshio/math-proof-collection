import MaskEntriesSmall
import MaskEntriesMedium
import MaskEntryEleven
import MaskEntryTwelve

/-! The twelve positive-witness checks discharge the numerical input to
Laudone's Question 4.13. The global folded-fringe upper bound remains a
separate hypothesis. -/

namespace CyclicEndpoints.Fold
open Filter Topology Renewal Certificate

theorem certified_prefix (i : Fin 12) : sample i ≤ h (i.val+1) := by
  fin_cases i <;> first
    | exact coefficient_0
    | exact coefficient_1
    | exact coefficient_2
    | exact coefficient_3
    | exact coefficient_4
    | exact coefficient_5
    | exact coefficient_6
    | exact coefficient_7
    | exact coefficient_8
    | exact coefficient_9
    | exact coefficient_10
    | exact coefficient_11

/-- An unconditional lower bound for final-singleton avoiders at every seed
and scale. Its base per four added sites is strictly greater than three. -/
theorem final_supercritical_lower (s j : ℕ) :
    (3001/1000:ℝ)^j ≤ (3001/1000:ℝ)^12 * (finalBlock (s+4*j)).card := by
  let B : ℝ := 3001/1000
  have bpos : 0<B := by norm_num [B]
  have coeff : 1 ≤ ∑ k ∈ Finset.range 12, (h (k+1):ℝ)/B^(k+1) := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact prefix_supercritical.trans (Finset.sum_le_sum (fun i _ =>
      div_le_div_of_nonneg_right (by exact_mod_cast certified_prefix i) (pow_nonneg bpos.le _)))
  have lower := words_lower h (weights_pos 1 (by decide)) (show 1≤B by norm_num [B]) 12 coeff j
  have inject := (Collar.renewal_splice s j).trans_eq (first_last_equal (s+4*j))
  exact lower.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast inject) (pow_nonneg bpos.le _))

/-- If the global folded-fringe encoding bounds the total number of cyclic
avoiders, both endpoint assertions follow without any further numerical
or structural assumption. -/
theorem question_of_global_fold {A : ℝ} (hA : 0 < A)
    (fold : ∀ m : ℕ, ((total (m+1)).card:ℝ) ≤
      A * ∑ k ∈ Finset.range (m/4+1), fringe k * words h (m/4-k)) :
    (∃ G : ℝ, 0<G ∧
      Tendsto (fun m : ℕ => ((finalBlock m).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G) ∧
      Tendsto (fun m : ℕ => ((total (m+1)).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G)) ∧
    ∃ δ : ℝ, 0<δ ∧ ∀ m, δ ≤ ((finalBlock m).card:ℝ)/(total (m+1)).card :=
  question_of_fold_and_prefix certified_prefix hA fold

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.certified_prefix
#print axioms CyclicEndpoints.Fold.final_supercritical_lower
#print axioms CyclicEndpoints.Fold.question_of_global_fold
