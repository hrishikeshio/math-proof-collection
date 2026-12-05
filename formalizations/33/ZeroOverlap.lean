import TreeProbability

noncomputable section
namespace CayleyOverlap
open Finset
open scoped Classical BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem factor_zero_upper {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1-p ≤ Real.exp (-p-p^2/4) := by
  have h := Real.one_sub_le_exp_neg (p/2)
  have hsq := mul_self_le_mul_self (show 0 ≤ 1-p/2 by linarith) h
  rw [← Real.exp_add, show -(p/2) + -(p/2) = -p by ring] at hsq
  have hsmall : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hbase : 1-p ≤ Real.exp (-p)*(1-p^2/4) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (sq_nonneg p)]
  calc
    _ ≤ _ := hbase
    _ ≤ Real.exp (-p)*Real.exp (-(p^2/4)) :=
      mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; rfl

theorem maxDegree_sq_le_sum_param_sq (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ((G.maxDegree : ℝ)/population V)^2 ≤ ∑ i, (param G i)^2 := by
  rw [sum_param_sq, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  obtain ⟨i,hi⟩ := G.exists_maximal_degree_vertex
  rw [hi]
  calc
    (G.degree i : ℝ)^2 ≤ (G.degree i : ℝ)^2 + G.degree i := le_add_of_nonneg_right (Nat.cast_nonneg _)
    _ ≤ _ := Finset.single_le_sum (f:=fun j => (G.degree j : ℝ)^2 + G.degree j)
      (fun _ _ => by positivity) (mem_univ i)

theorem treeMass_zero (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    treeMass G 0 = treePolynomial G 0/treePolynomial G 1 := by
  have h := (treeMass_hasSum G 0).tsum_eq
  simpa [zero_pow_eq] using h

theorem zero_degree_lower_bound (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    Real.exp (-mean G) * (1-Real.exp (-((G.maxDegree : ℝ)/population V)^2/4)) ≤
      poissonMass (mean G) 0 - treeMass G 0 := by
  have h := Finset.prod_le_prod (s:=univ) (f:=fun i => 1-param G i)
    (g:=fun i => Real.exp (-param G i-(param G i)^2/4))
    (fun i _ => sub_nonneg.mpr (param_le_one G i))
    (fun i _ => factor_zero_upper (param_nonneg G i) (param_le_one G i))
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    sum_param] at h
  have hzero : treeMass G 0 = ∏ i, (1-param G i) := by
    rw [treeMass_zero, treePolynomial_prod]; simp [sub_eq_add_neg]
  rw [← hzero] at h
  have he : treeMass G 0 ≤ Real.exp (-mean G)*Real.exp (-((G.maxDegree : ℝ)/population V)^2/4) := by
    rw [← Real.exp_add]
    apply h.trans (Real.exp_le_exp.mpr ?_)
    linarith [maxDegree_sq_le_sum_param_sq G]
  simp [poissonMass]
  linarith
end CayleyOverlap
