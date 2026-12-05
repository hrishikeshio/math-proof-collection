import EndpointGrowth
import RiseCodes
import SolidCollars

/-! Explicit remaining claims in Laudone Question 4.13. The table and the
upper fold are hypotheses, while the arithmetic certificate, lower encoding
and asymptotic comparison are verified below. -/

namespace CyclicEndpoints.Fold
open scoped BigOperators
open Filter Topology
open Collar Renewal

noncomputable def h (k : ℕ) := Fintype.card (Letters k)

theorem weights_pos (k : ℕ) (hk : 0<k) : 0<h k := Fintype.card_pos_iff.mpr (solid_letter k hk)

theorem words_bounded (j : ℕ) : words h j ≤ 16^j := by
  have lo := renewal_splice 0 j
  have inc := Finset.card_le_card (Finset.filter_subset (fun p : Equiv.Perm (Fin (4*j+1)) =>
    p 0=Fin.last (4*j)) (total (4*j+1)))
  have bound := total_binary_bound (4*j)
  have ans : words h j ≤ 2^(4*j) := (lo.trans_eq (congrArg (fun n => (initial n).card) (Nat.zero_add (4*j)))).trans (inc.trans bound)
  simpa [pow_mul] using ans

def sample : Fin 12 → ℕ := ![1,1,4,7,22,41,113,261,608,1525,3601,8975]

/-- Exact evaluation of the published twelve integers. The next theorem distinguishes
this arithmetic from their realization by disjoint pairs of cut sets. -/
theorem prefix_supercritical :
    1 ≤ ∑ i : Fin 12, (sample i:ℝ) / (3001/1000:ℝ)^(i.val+1) := by
  norm_num [sample,Fin.sum_univ_succ,Fin.val_succ]

noncomputable def fringe (k : ℕ) : ℝ := (1+(k:ℝ)^5)*3^k

theorem fringe_summable : Summable (fun k => fringe k / (3001/1000:ℝ)^k) := by
  let r : ℝ := 3/(3001/1000)
  have hr : ‖r‖<1 := by norm_num [r,Real.norm_eq_abs]
  have H := (summable_geometric_of_norm_lt_one hr).add (summable_pow_mul_geometric_of_norm_lt_one 5 hr)
  apply H.congr
  intro k
  change r^k+(k:ℝ)^5*r^k = _
  dsimp [r,fringe]
  rw [div_pow]
  ring

/-- Both claims of Question 4.13, with exactly the two outstanding inputs
displayed: the lower table for honest finite collars, and the folded-fringe
upper bound for the genuine cyclic permutations. -/
theorem question_of_fold_and_prefix
    (letters : ∀ i : Fin 12, sample i ≤ h (i.val+1))
    {A : ℝ} (hA : 0<A)
    (fold : ∀ m : ℕ, ((total (m+1)).card:ℝ) ≤
      A * ∑ k ∈ Finset.range (m/4+1), fringe k * words h (m/4-k)) :
    (∃ G : ℝ, 0<G ∧
      Tendsto (fun m : ℕ => ((finalBlock m).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G) ∧
      Tendsto (fun m : ℕ => ((total (m+1)).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G)) ∧
    ∃ δ : ℝ, 0<δ ∧ ∀ m, δ ≤ ((finalBlock m).card:ℝ)/(total (m+1)).card := by
  let B : ℝ := 3001/1000
  have hb : 1≤B := by norm_num [B]
  have pos : 0<B := by linarith
  have hg (k) : 0≤fringe k := by dsimp [fringe]; positivity
  have test : 1 ≤ ∑ k ∈ Finset.range 12, (h (k+1):ℝ)/B^(k+1) := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply prefix_supercritical.trans
    exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_right
      (by exact_mod_cast letters i) (pow_nonneg pos.le _))
  have low := words_lower h (weights_pos 1 (by decide)) hb 12 test
  let K := B^12 * ∑' k, fringe k/B^k
  have kpos : 0 < K := by
    apply mul_pos (pow_pos pos _)
    apply Summable.tsum_pos fringe_summable (fun k => div_nonneg (hg k) (pow_nonneg pos.le _)) 0
    norm_num [fringe]
  apply question_4_13_of_encodings h (weights_pos 1 (by decide)) 16 (by decide) words_bounded
    (mul_pos hA kpos) all_sizes_splice
  intro m
  have H := convolution_bound h pos (pow_nonneg pos.le 12) low fringe hg fringe_summable (m/4)
  calc _ ≤ _ := fold m
       _ ≤ A*(K*words h (m/4)) := mul_le_mul_of_nonneg_left H hA.le
       _ = _ := by ring

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.question_of_fold_and_prefix
