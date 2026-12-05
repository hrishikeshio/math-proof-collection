import MarkedTree
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Spectral parameters and their degree moments -/
noncomputable section
namespace CayleyOverlap
open Matrix Finset Unitary
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def param (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (i : Option V) : ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues i / population V

def mean (G : SimpleGraph (Option V)) [DecidableRel G.Adj] : ℝ :=
  (2 * (G.edgeFinset.card : ℝ)) / population V

private theorem det_conjugate {S : Type*} [Fintype S] [DecidableEq S]
    (u : unitary (Matrix S S ℝ)) (A : Matrix S S ℝ) :
    (conjStarAlgAut ℝ _ u A).det = A.det := by
  rw [conjStarAlgAut_apply, Matrix.det_mul_comm, ← Matrix.mul_assoc, coe_star_mul_self, one_mul]

private theorem trace_conjugate {S : Type*} [Fintype S] [DecidableEq S]
    (u : unitary (Matrix S S ℝ)) (A : Matrix S S ℝ) :
    (conjStarAlgAut ℝ _ u A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

theorem treePolynomial_prod (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) :
    treePolynomial G z / treePolynomial G 1 = ∏ i, (1 + (z-1)*param G i) := by
  rw [normalized_treePolynomial]
  let h := G.isHermitian_lapMatrix ℝ
  let U := conjStarAlgAut ℝ _ (star h.eigenvectorUnitary)
  rw [← det_conjugate (star h.eigenvectorUnitary)]
  change (U (1 + _)).det = _
  rw [map_add, map_one, map_smul]
  change (1 + _ • conjStarAlgAut ℝ _ (star h.eigenvectorUnitary) (G.lapMatrix ℝ)).det = _
  rw [h.conjStarAlgAut_star_eigenvectorUnitary, ← diagonal_one, ← diagonal_smul, diagonal_add,
    det_diagonal]
  apply Finset.prod_congr rfl; intro i _
  change 1 + ((z-1)/population V)*h.eigenvalues i = 1 + (z-1)*(h.eigenvalues i/population V)
  ring

theorem param_nonneg (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (i : Option V) :
    0 ≤ param G i := by
  apply div_nonneg ((G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i)
  unfold population; positivity

theorem param_le_one (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (i : Option V) :
    param G i ≤ 1 := by
  by_contra! hn
  have hp : 0 < param G i := by linarith
  let z := 1 - (param G i)⁻¹
  have hz : 0 < z := by dsimp [z]; exact sub_pos.mpr ((inv_lt_one₀ hp).mpr hn)
  have hprod := treePolynomial_prod G z
  have hzero : 1 + (z-1)*param G i = 0 := by dsimp [z]; field_simp; ring
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero] at hprod
  exact (div_pos (treePolynomial_pos G hz) (treePolynomial_pos G one_pos)).ne' hprod

theorem sum_param (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ∑ i, param G i = mean G := by
  simp only [param, ← Finset.sum_div, mean]
  congr 1
  calc
    _ = (G.lapMatrix ℝ).trace := ((G.isHermitian_lapMatrix ℝ).trace_eq_sum_eigenvalues).symm
    (G.lapMatrix ℝ).trace = ∑ i, (G.degree i : ℝ) := by
      simp [Matrix.trace, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    _ = _ := by exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem trace_square_spectral (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ((G.lapMatrix ℝ)^2).trace = ∑ i, ((G.isHermitian_lapMatrix ℝ).eigenvalues i)^2 := by
  let h := G.isHermitian_lapMatrix ℝ
  rw [← trace_conjugate (star h.eigenvectorUnitary), map_pow,
      h.conjStarAlgAut_star_eigenvectorUnitary, pow_two, diagonal_mul_diagonal, trace_diagonal]
  apply Finset.sum_congr rfl; intro i _; rw [pow_two]; rfl

private theorem trace_square_degrees (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ((G.lapMatrix ℝ)^2).trace = ∑ i, ((G.degree i : ℝ)^2 + G.degree i) := by
  rw [pow_two]
  apply Finset.sum_congr rfl; intro i _
  change (∑ j, G.lapMatrix ℝ i j * G.lapMatrix ℝ j i) = _
  rw [G.degree_eq_sum_if_adj (R:=ℝ) i]
  have term (j : Option V) : G.lapMatrix ℝ i j * G.lapMatrix ℝ j i =
      (if i=j then (G.degree i : ℝ)^2 else 0) + (if G.Adj i j then 1 else 0) := by
    by_cases h : i=j
    · subst j; simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,pow_two]
    · by_cases he : G.Adj i j <;>
        simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,
          h,Ne.symm h,he,G.adj_comm j i]
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  simp [G.degree_eq_sum_if_adj (R:=ℝ) i]

theorem sum_param_sq (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ∑ i, (param G i)^2 = (∑ i, ((G.degree i : ℝ)^2 + G.degree i)) / (population V)^2 := by
  simp_rw [param, div_pow]
  rw [← Finset.sum_div, ← trace_square_degrees, trace_square_spectral]

theorem sum_param_sq_le (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ∑ i, (param G i)^2 ≤ ((G.maxDegree : ℝ)+1) / population V * mean G := by
  rw [sum_param_sq, mean]
  have hs : (∑ i, (G.degree i : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← hs]
  have hn : 0 < population V := by unfold population; positivity
  rw [div_mul_div_comm, ← pow_two]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have hd : (G.degree i : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree i
  nlinarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) (G.degree i))]

end CayleyOverlap
