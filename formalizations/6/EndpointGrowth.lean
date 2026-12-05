import CyclicEndpoints
import RenewalBounds

/-! The growth and proportion reductions for Question 4.13 of Laudone.
The two combinatorial encoding inequalities appear explicitly as hypotheses.
Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Renewal
open Filter Topology
open scoped BigOperators

variable (h : ℕ → ℕ)

theorem words_upper (loc : ∀ k, h (k+1) ≤ 3^k) (m : ℕ) : words h m ≤ 4^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp
    | succ n =>
      rw [words_succ]
      calc
        _ ≤ ∑ i ∈ Finset.range (n+1), 3^i * 4^(n-i) := by
          exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul (loc i) (ih _ (by omega)))
        _ = 4^(n+1) - 3^(n+1) := by
          simpa using geom_sum₂_mul_of_le (by decide : (3:ℕ) ≤ 4) (n+1)
        _ ≤ _ := Nat.sub_le _ _

theorem words_log_limit_of_upper (one : 0 < h 1) (U : ℕ) (hU : 1≤U) (bound : ∀ n, words h n ≤ U^n) :
    ∃ E : ℝ, Tendsto (fun n : ℕ => Real.log (words h n) / n) atTop (𝓝 E) := by
  let u (n : ℕ) : ℝ := -Real.log (words h n)
  have pos (k : ℕ) : 0 < (words h k:ℝ) := by exact_mod_cast words_pos h one k
  have sub : Subadditive u := by
    intro m n
    change -Real.log _ ≤ -Real.log _ + -Real.log _
    have le : (words h m : ℝ) * words h n ≤ words h (m+n) := by exact_mod_cast words_super h m n
    have H := Real.log_le_log (mul_pos (pos m) (pos n)) le
    rw [Real.log_mul (pos m).ne' (pos n).ne'] at H
    linarith
  have bdd : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨-Real.log U, ?_⟩
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => simpa using Real.log_nonneg (by exact_mod_cast hU : (1:ℝ) ≤ U)
    | succ k =>
      have hk : 0 < ((k+1:ℕ):ℝ) := by positivity
      apply (le_div_iff₀ hk).mpr
      change -Real.log U * _ ≤ -Real.log _
      have g : (words h (k+1):ℝ) ≤ (U:ℝ)^(k+1) := by exact_mod_cast bound (k+1)
      have L := Real.log_le_log (pos _) g
      rw [Real.log_pow] at L
      linarith
  refine ⟨-sub.lim, ?_⟩
  have H := (sub.tendsto_lim bdd).neg
  change Tendsto (fun n : ℕ => -(-Real.log (words h n) / n)) atTop (𝓝 (-sub.lim)) at H
  simpa only [neg_div,neg_neg] using H

theorem words_log_limit (one : 0 < h 1) (loc : ∀ k, h (k+1) ≤ 3^k) :
    ∃ E : ℝ, Tendsto (fun n : ℕ => Real.log (words h n) / n) atTop (𝓝 E) :=
  words_log_limit_of_upper h one 4 (by decide) (words_upper h loc)

private theorem div_four_ratio :
    Tendsto (fun n : ℕ => ((n/4:ℕ):ℝ) / ((n:ℝ)+1)) atTop (𝓝 (1/4:ℝ)) := by
  have base := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have bot : Tendsto (fun n : ℕ => (1/4:ℝ) - 1/((n:ℝ)+1)) atTop (𝓝 (1/4)) := by
    simpa using (tendsto_const_nhds (x := (1/4:ℝ)) (f := atTop)).sub base
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le bot tendsto_const_nhds
  · intro n
    have hN : ((n:ℕ):ℝ) ≤ 4*(n/4:ℕ)+3 := by exact_mod_cast (show n ≤ 4*(n/4)+3 by omega)
    have hp : 0 < (n:ℝ)+1 := by positivity
    field_simp
    linarith
  · intro n
    have hN : 4*((n/4:ℕ):ℝ) ≤ n := by exact_mod_cast (show 4*(n/4) ≤ n by omega)
    have hp : 0 < (n:ℝ)+1 := by positivity
    apply (div_le_iff₀ hp).mpr
    linarith

theorem sandwich_roots {w a : ℕ → ℕ} {E K : ℝ}
    (pos : ∀ n, 0 < w n) (hK : 0 < K)
    (lim : Tendsto (fun n : ℕ => Real.log (w n) / n) atTop (𝓝 E))
    (lo : ∀ n, w (n/4) ≤ a n)
    (hi : ∀ n, (a n : ℝ) ≤ K * w (n/4)) :
    Tendsto (fun n : ℕ => (a n:ℝ) ^ (1/((n:ℝ)+1))) atTop (𝓝 (Real.exp (E/4))) := by
  have grow : Tendsto (fun n : ℕ => n/4) atTop atTop := by
    exact tendsto_atTop.2 (fun k => eventually_atTop.2 ⟨4*k,fun n hn => by omega⟩)
  have scaled : Tendsto (fun n : ℕ => Real.log (w (n/4)) / ((n:ℝ)+1)) atTop (𝓝 (E/4)) := by
    have prod := (lim.comp grow).mul div_four_ratio
    rw [show E/4=E*(1/4) by ring]
    refine prod.congr' (eventually_atTop.2 ⟨4,fun n hn => ?_⟩)
    change Real.log _ / ((n/4:ℕ):ℝ) * (_ / _) = _
    have hp : ((n/4:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n/4 ≠ 0 by omega)
    field_simp
  have tiny : Tendsto (fun n : ℕ => Real.log K / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := Real.log K) (f := atTop)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have pos' (n : ℕ) : 0 < (w n:ℝ) := by exact_mod_cast pos n
  have pa (n : ℕ) : 0 < (a n:ℝ) := by exact_mod_cast ((pos _).trans_le (lo n))
  have logs : Tendsto (fun n : ℕ => Real.log (a n) / ((n:ℝ)+1)) atTop (𝓝 (E/4)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le scaled (by simpa using tiny.add scaled)
    · intro n
      exact div_le_div_of_nonneg_right (Real.log_le_log (pos' _) (by exact_mod_cast lo n)) (by positivity)
    · intro n
      dsimp only
      rw [←add_div,← Real.log_mul hK.ne' (pos' _).ne']
      exact div_le_div_of_nonneg_right (Real.log_le_log (pa n) (hi n)) (by positivity)
  simpa [Function.comp_def,Real.rpow_def_of_pos,pa,div_eq_mul_inv] using (Real.continuous_exp.tendsto _).comp logs

/-- Conditional analytic reduction, with actual one-cycle permutations on both sides:
the splice injection gives the lower inequality and the fold encoding gives the upper one. -/
theorem question_4_13_of_encodings (one : 0 < h 1) (U : ℕ) (hU : 1≤U) (bound : ∀ n, words h n ≤ U^n)
    {K : ℝ} (hK : 0 < K)
    (splice : ∀ m, words h (m/4) ≤ (initial m).card)
    (fold : ∀ m, ((total (m+1)).card:ℝ) ≤ K * words h (m/4)) :
    (∃ G : ℝ, 0 < G ∧
      Tendsto (fun m : ℕ => ((finalBlock m).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G) ∧
      Tendsto (fun m : ℕ => ((total (m+1)).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ m, δ ≤ ((finalBlock m).card:ℝ) / (total (m+1)).card := by
  have lo (m : ℕ) := (splice m).trans_eq (first_last_equal m)
  have inc (m : ℕ) := Finset.card_le_card (Finset.filter_subset
    (fun p : Equiv.Perm (Fin (m+1)) => p (Fin.last m) = 0) (total (m+1)))
  change ∀ m, _ ≤ _ at inc
  have incl (m : ℕ) : (finalBlock m).card ≤ (total (m+1)).card := inc m
  obtain ⟨E,lim⟩ := words_log_limit_of_upper h one U hU bound
  refine ⟨⟨_,Real.exp_pos _,sandwich_roots (words_pos h one) hK lim lo (fun m =>
    (show ((finalBlock m).card:ℝ) ≤ (total (m+1)).card by exact_mod_cast incl m).trans (fold m)),sandwich_roots (words_pos h one) hK lim
      (fun m => (lo m).trans (incl m)) fold⟩,1/K,one_div_pos.mpr hK,?_⟩
  intro m
  have pt : 0 < ((total (m+1)).card:ℝ) := by
    exact_mod_cast (((words_pos h one _).trans_le (lo m)).trans_le (incl m))
  apply (le_div_iff₀ pt).mpr
  have H : ((total (m+1)).card:ℝ) ≤ K*(finalBlock m).card :=
    (fold m).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lo m) hK.le)
  field_simp
  linarith

end CyclicEndpoints.Renewal

#print axioms CyclicEndpoints.Renewal.question_4_13_of_encodings
