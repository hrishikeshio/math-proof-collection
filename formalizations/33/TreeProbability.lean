import GraphSpectrum
import BernoulliPGF
import Mathlib.Probability.Distributions.Poisson.Basic

noncomputable section
namespace CayleyOverlap
open Finset
open scoped Classical BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of trees having exactly k marked edges, divided by the number of all trees. -/
def treeMass (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  (∑ f : V → Option V, if Rooted f ∧ k = overlap G f then (1:ℝ) else 0) / treePolynomial G 1

def poissonMass (m : ℝ) (k : ℕ) : ℝ := Real.exp (-m) * m^k / k.factorial

theorem treeMass_hasSum (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) :
    HasSum (fun k => treeMass G k * z^k) (treePolynomial G z/treePolynomial G 1) := by
  classical
  let N := range (Fintype.card V + 1)
  have ho (f : V → Option V) : overlap G f ∈ N := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Finset.card_filter_le .. |>.trans_eq (Finset.card_univ))
  have hs : HasSum (fun k => treeMass G k*z^k) (∑ k ∈ N, treeMass G k*z^k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      have hl (f) : k ≠ overlap G f := fun h => hk (h ▸ ho f)
      simp [treeMass,hl]
  convert hs using 1
  simp only [treeMass,div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro f _
  by_cases h : Rooted f <;> simp [h,ho f,ite_mul]

theorem poissonMass_hasSum (m z : ℝ) :
    HasSum (fun k => poissonMass m k*z^k) (Real.exp (-(1-z)*m)) := by
  convert! (NormedSpace.expSeries_div_hasSum_exp (m*z)).mul_left (Real.exp (-m)) using 1
  · ext k; simp [poissonMass,mul_pow]; ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]; congr 1; ring

theorem treeMass_mem (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (k : ℕ) :
    0 ≤ treeMass G k ∧ treeMass G k ≤ 1 := by
  have hnon (j) : 0 ≤ treeMass G j := by
    apply div_nonneg _ (treePolynomial_pos G one_pos).le
    apply Finset.sum_nonneg; intro _ _; split_ifs <;> norm_num
  have hsum : HasSum (treeMass G) 1 := by
    simpa [div_self (treePolynomial_pos G one_pos).ne'] using treeMass_hasSum G 1
  refine ⟨hnon _, ?_⟩
  calc
    treeMass G k ≤ ∑' j, treeMass G j := hsum.summable.le_tsum k (fun i _ => hnon i)
    _ = _ := hsum.tsum_eq

theorem poissonMass_mem {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    0 ≤ poissonMass m k ∧ poissonMass m k ≤ 1 := by
  have hn (j) : 0 ≤ poissonMass m j := by unfold poissonMass; positivity
  have hsum : HasSum (poissonMass m) 1 := by simpa using poissonMass_hasSum m 1
  refine ⟨hn _, ?_⟩
  calc
    poissonMass m k ≤ ∑' j, poissonMass m j := hsum.summable.le_tsum k (fun i _ => hn i)
    _ = _ := hsum.tsum_eq

theorem degree_pgf_bound (G : SimpleGraph (Option V)) [DecidableRel G.Adj]
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    |treePolynomial G z / treePolynomial G 1 - Real.exp (-(1-z)*mean G)| ≤
      (1-z)*(((G.maxDegree : ℝ)+1)/population V) := by
  let a := 1-z
  have ha : 0 ≤ a := sub_nonneg.mpr hz1
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hm : 0 ≤ mean G := by unfold mean population; positivity
  have hΔ : 0 ≤ ((G.maxDegree : ℝ)+1)/population V := by unfold population; positivity
  have h := pgf_product_estimate (param G) (param_nonneg G) (param_le_one G) ha ha1
  rw [sum_param] at h
  have hp : ∏ i, (1-a*param G i) = treePolynomial G z / treePolynomial G 1 := by
    rw [treePolynomial_prod]
    apply Finset.prod_congr rfl; intro i _; dsimp [a]; ring
  rw [hp] at h
  change |treePolynomial G z / treePolynomial G 1 - Real.exp (-a*mean G)| ≤ a*_
  simp only [neg_mul]
  rw [abs_sub_comm, abs_of_nonneg h.1]
  have hscale := mul_le_mul_of_nonneg_left (sum_param_sq_le G)
      (mul_nonneg (Real.exp_pos (-(a*mean G))).le (sq_nonneg a))
  have hμ : Real.exp (-(a*mean G))*(a*mean G) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (a*mean G)]
  have hh := mul_le_mul_of_nonneg_right hμ (mul_nonneg ha hΔ)
  nlinarith only [h.2.trans hscale, hh]
end CayleyOverlap
