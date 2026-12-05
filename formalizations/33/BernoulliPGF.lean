import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # A real-variable estimate for Poisson-binomial generating functions -/
noncomputable section
namespace CayleyOverlap
open Finset
open scoped BigOperators

private theorem prod_deficit {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ v i) (h1 : ∀ i ∈ s, v i ≤ 1) :
    1 - ∏ i ∈ s, v i ≤ ∑ i ∈ s, (1-v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have he := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hp : ∏ i ∈ s, v i ≤ 1 :=
      Finset.prod_le_one (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hv := h1 j (mem_insert_self ..)
    rw [prod_insert hj, sum_insert hj]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hp)]

theorem pgf_product_estimate {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ Real.exp (-(a * ∑ i, p i)) - ∏ i, (1-a*p i) ∧
      Real.exp (-(a * ∑ i, p i)) - ∏ i, (1-a*p i) ≤
          Real.exp (-(a * ∑ i, p i)) * a^2 * ∑ i, (p i)^2 := by
  classical
  let x := fun i => a*p i
  let v := fun i => (1-x i)*Real.exp (x i)
  have x0 (i) : 0 ≤ x i := mul_nonneg ha (hp i)
  have x1 (i) : x i ≤ 1 := by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left (hp1 i) ha]
  have v0 (i) : 0 ≤ v i := mul_nonneg (sub_nonneg.mpr (x1 i)) (Real.exp_pos _).le
  have v1 (i) : v i ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (x i)) (Real.exp_pos _).le).trans
      (by simp [← Real.exp_add])
  have vd (i) : 1-v i ≤ (x i)^2 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x i)) (sub_nonneg.mpr (x1 i))
    dsimp [v]; nlinarith
  have ve : ∏ i, v i = (∏ i, (1-x i))*Real.exp (a*∑ i, p i) := by
    simp [v,x,Finset.prod_mul_distrib,Finset.mul_sum,Real.exp_sum]
  have id : Real.exp (-(a*∑ i, p i)) * (1-∏ i, v i) =
      Real.exp (-(a*∑ i, p i)) - ∏ i, (1-a*p i) := by
    rw [ve,mul_sub,mul_one, mul_left_comm, ← Real.exp_add]
    simp [x]
  rw [← id]
  constructor
  · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Finset.prod_le_one (fun i _ => v0 i) (fun i _ => v1 i)))
  · have h := (prod_deficit univ v (fun i _ => v0 i) (fun i _ => v1 i)).trans
          (Finset.sum_le_sum (fun i _ => vd i))
    calc
      _ ≤ Real.exp _ * ∑ i, (x i)^2 := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by simp [x, mul_pow, ← Finset.mul_sum, mul_assoc]

end CayleyOverlap
