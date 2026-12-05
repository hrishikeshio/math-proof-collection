import ZeroOverlap
import CoefficientLimit

/-! # Bender and Canfield's degree question for overlap with a uniform labelled tree

Hrishikesh Huilgolkar. In the sequence below the graph at index n has n+1 vertices.
The original assertion concerns each fixed k and allows the Poisson mean to vary.
-/

noncomputable section
namespace CayleyOverlap
open Filter Finset
open scoped Topology BigOperators Classical

abbrev GraphSequence := (n : ℕ) → SimpleGraph (Option (Fin n))

def degreeRatio (G : GraphSequence) (n : ℕ) : ℝ := ((G n).maxDegree : ℝ) / population (Fin n)

/-- On every bounded-mean regime the maximum degree is a vanishing fraction of the vertex count. -/
def boundedMeanCriterion (G : GraphSequence) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, mean (G n) ≤ M → degreeRatio G n < ε

def pointwisePoisson (G : GraphSequence) : Prop :=
  ∀ k : ℕ, Tendsto (fun n => treeMass (G n) k - poissonMass (mean (G n)) k) atTop (𝓝 0)

private theorem inv_population_limit : Tendsto (fun n => 1 / population (Fin n)) atTop (𝓝 0) := by
  simpa [population] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

private theorem pgf_nonnegative_error (G : GraphSequence) (n : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) : treePolynomial (G n) z/treePolynomial (G n) 1 ≤ Real.exp (-(1-z)*mean (G n)) := by
  have h := (pgf_product_estimate (param (G n)) (param_nonneg (G n)) (param_le_one (G n))
    (sub_nonneg.mpr hz1) (by linarith : 1-z ≤ 1)).1
  rw [sum_param] at h
  rw [treePolynomial_prod, neg_mul]
  apply le_trans _ (sub_nonneg.mp h)
  apply le_of_eq
  apply Finset.prod_congr rfl; intro i _; ring

theorem pointwise_of_boundedMeanCriterion (G : GraphSequence) (h : boundedMeanCriterion G) :
    pointwisePoisson G := by
  apply coefficients_of_pgf (fun n k => treeMass (G n) k - poissonMass (mean (G n)) k)
  · intro n k
    have h1 := treeMass_mem (G n) k
    have h2 := poissonMass_mem (m:=mean (G n)) (by unfold mean population; positivity) k
    rw [abs_le]; constructor <;> linarith
  · intro z hz hz1
    have ha : 0 < 1-z := by linarith
    have hb : 1-z ≤ 1 := by linarith
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let M := 2 / ((1-z)*ε)
    have hM : 0 < M := by dsimp [M]; positivity
    filter_upwards [h M (ε/2) (by positivity),
      Metric.tendsto_nhds.mp inv_population_limit (ε/2) (by positivity)] with n hd hi
    rw [Real.dist_eq,sub_zero] at hi ⊢
    rw [abs_of_nonneg (by unfold population; positivity : 0 ≤ 1/population (Fin n))] at hi
    have hpgf : (∑' j, (treeMass (G n) j - poissonMass (mean (G n)) j)*z^j) =
        treePolynomial (G n) z / treePolynomial (G n) 1 - Real.exp (-(1-z)*mean (G n)) := by
      simpa only [sub_mul] using ((treeMass_hasSum (G n) z).sub (poissonMass_hasSum (mean (G n)) z)).tsum_eq
    rw [hpgf]
    by_cases hm : mean (G n) ≤ M
    · apply (degree_pgf_bound (G n) hz.le (by linarith)).trans_lt
      have he : (((G n).maxDegree : ℝ)+1) / population (Fin n) =
          degreeRatio G n + 1/population (Fin n) := by rw [degreeRatio,add_div]
      rw [he]
      have hr : 0 ≤ degreeRatio G n := by unfold degreeRatio population; positivity
      have hi0 : 0 ≤ 1/population (Fin n) := by unfold population; positivity
      exact (mul_le_of_le_one_left (add_nonneg hr hi0) hb).trans_lt (by linarith [hd hm])
    · have hsmall : Real.exp (-(1-z)*mean (G n)) < ε := by
        have hm' : M < mean (G n) := lt_of_not_ge hm
        have hlt : 2 < (1-z)*mean (G n)*ε := by
          dsimp [M] at hm'
          have := (div_lt_iff₀ (mul_pos ha hε)).mp hm'
          nlinarith
        rw [neg_mul, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hε]
        rw [← one_div]
        apply (div_lt_iff₀ hε).mpr ?_ |>.trans_le (Real.add_one_le_exp _)
        nlinarith
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pgf_nonnegative_error G n hz.le (by linarith)))]
      have ht := div_pos (treePolynomial_pos (G n) hz) (treePolynomial_pos (G n) one_pos)
      linarith

theorem boundedMeanCriterion_of_zero (G : GraphSequence)
    (h : Tendsto (fun n => treeMass (G n) 0-poissonMass (mean (G n)) 0) atTop (𝓝 0)) :
    boundedMeanCriterion G := by
  intro M ε hε
  let δ := Real.exp (-M) * (1-Real.exp (-ε^2/4))
  have hc : 0 < 1-Real.exp (-ε^2/4) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hε]))
  have hδ : 0 < δ := mul_pos (Real.exp_pos _) hc
  filter_upwards [Metric.tendsto_nhds.mp h δ hδ] with n hn
  intro hm
  by_contra! hbad
  have hratio : ε^2 ≤ (degreeRatio G n)^2 := by nlinarith [sq_nonneg (degreeRatio G n-ε)]
  have hlow : δ ≤ poissonMass (mean (G n)) 0 - treeMass (G n) 0 := by
    apply le_trans _ (zero_degree_lower_bound (G n))
    apply mul_le_mul (Real.exp_le_exp.mpr (by linarith)) _ hc.le (Real.exp_pos _).le
    unfold degreeRatio at hratio
    have := Real.exp_le_exp.mpr (show -(((G n).maxDegree : ℝ)/population (Fin n))^2/4 ≤ -ε^2/4 by linarith)
    linarith
  rw [Real.dist_eq,sub_zero,abs_sub_comm] at hn
  linarith [le_abs_self (poissonMass (mean (G n)) 0-treeMass (G n) 0)]

theorem pointwisePoisson_iff (G : GraphSequence) : pointwisePoisson G ↔ boundedMeanCriterion G :=
  ⟨fun h => boundedMeanCriterion_of_zero G (h 0), pointwise_of_boundedMeanCriterion G⟩

/-- The original degree bound can be relaxed to every sublinear maximum degree. -/
theorem bender_canfield (G : GraphSequence)
    (hΔ : Tendsto (degreeRatio G) atTop (𝓝 0)) : pointwisePoisson G := by
  apply pointwise_of_boundedMeanCriterion
  intro M ε hε
  filter_upwards [Metric.tendsto_nhds.mp hΔ ε hε] with n hn
  intro _
  rw [Real.dist_eq,sub_zero] at hn
  exact (le_abs_self _).trans_lt hn

#print axioms CayleyOverlap.weighted_matrix_tree
#print axioms CayleyOverlap.treePolynomial_prod
#print axioms CayleyOverlap.treePolynomial_one
#print axioms CayleyOverlap.pointwisePoisson_iff
#print axioms CayleyOverlap.bender_canfield
end CayleyOverlap
