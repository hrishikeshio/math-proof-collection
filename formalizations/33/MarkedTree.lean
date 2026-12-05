import RootedTreeDeterminant
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The overlap polynomial for a fixed graph and a uniform labelled tree -/

noncomputable section
namespace CayleyOverlap
open Matrix Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def population (V : Type*) [Fintype V] : ℝ := Fintype.card V + 1

private def allOnes : Matrix V V ℝ := fun _ _ => 1
private def base : Matrix V V ℝ := population V • 1 - allOnes
private def embedding : Matrix (Option V) V ℝ
  | none, _ => -1
  | some i, j => if i=j then 1 else 0

private theorem gram_embedding :
    (embedding : Matrix (Option V) V ℝ).transpose * embedding = 1 + allOnes := by
  ext i j
  simp only [mul_apply, transpose_apply, Fintype.sum_option, embedding, Matrix.add_apply, allOnes,
    one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]
  split_ifs <;> norm_num

omit [DecidableEq V] in
private theorem ones_square : (allOnes : Matrix V V ℝ)*allOnes =
    (Fintype.card V : ℝ) • allOnes := by
  ext i j; simp [allOnes, mul_apply]

private theorem base_gram :
    (base : Matrix V V ℝ)*(1+allOnes) = population V • 1 := by
  rw [base, sub_mul, Matrix.smul_mul, one_mul, mul_add, mul_one, ones_square, smul_add,
    population, add_smul, one_smul]
  module

private theorem lap_row_sum (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (i : Option V) :
    ∑ j, G.lapMatrix ℝ i j = 0 := by
  simpa [mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_const_eq_zero (R := ℝ)) i

private def minor (G : SimpleGraph (Option V)) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (G.lapMatrix ℝ).submatrix some some

private theorem lap_as_extended_minor (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    G.lapMatrix ℝ = embedding * minor G * embedding.transpose := by
  have hr (i : Option V) :
      G.lapMatrix ℝ i none = -(∑ j, G.lapMatrix ℝ i (some j)) := by
    have he := lap_row_sum G i; rw [Fintype.sum_option] at he; linarith
  have hc (j : Option V) :
      G.lapMatrix ℝ none j = -(∑ i, G.lapMatrix ℝ (some i) j) := by
    simpa only [(G.isSymm_lapMatrix ℝ).apply j] using hr j
  have hs (i j : V) : ((embedding : Matrix (Option V) V ℝ) * minor G) (some i) j = G.lapMatrix ℝ (some i) (some j) := by
    simp [mul_apply, embedding, minor, submatrix_apply, ite_mul]
  have hn (j : V) : ((embedding : Matrix (Option V) V ℝ) * minor G) none j = G.lapMatrix ℝ none (some j) := by
    rw [hc]
    simp [mul_apply, embedding, minor, submatrix_apply]
  ext i j
  cases i <;> cases j
  · rw [hr, mul_apply]; simp [transpose_apply, embedding, hn]
  · simp [mul_apply, transpose_apply, embedding, mul_ite]; exact hc _
  · rw [hr, mul_apply]; simp [transpose_apply, embedding, hs]
  · simp [mul_apply, transpose_apply, embedding, mul_ite]; rfl

private theorem base_eq : (reducedLaplacian (fun _ : V => fun _ => 1)) = base := by
  ext i j
  simp [reducedLaplacian, incidenceRow, base, allOnes, population, Matrix.one_apply,
    Finset.sum_sub_distrib]

private theorem marked_minor (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    (reducedLaplacian (fun i j => if G.Adj (some i) j then 1 else 0)) = minor G := by
  ext i j
  simp only [reducedLaplacian, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incidenceRow,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, minor, submatrix_apply, SimpleGraph.lapMatrix,
    SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all [G.degree_eq_sum_if_adj]

def edgeWeight (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) (i : V) (p : Option V) : ℝ :=
  if G.Adj (some i) p then z else 1

private theorem weighted_minor (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) :
    reducedLaplacian (edgeWeight G z) = base + (z-1) • minor G := by
  rw [← base_eq, ← marked_minor]
  ext i j
  simp only [reducedLaplacian, Matrix.add_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  by_cases h : G.Adj (some i) k <;> simp [edgeWeight,h]; ring

def overlap (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (f : V → Option V) : ℕ :=
    (univ.filter (fun i => G.Adj (some i) (f i))).card

/-- These are all labelled trees on `Option V`, oriented toward the fixed vertex `none`.
The polynomial counts one marked edge for each child whose parent is adjacent in `G`. -/
def treePolynomial (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) : ℝ :=
    ∑ f : V → Option V, if Rooted f then z ^ overlap G f else 0

theorem treePolynomial_eq_det (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) :
    treePolynomial G z = (base + (z-1) • minor G).det := by
  rw [← weighted_minor G z, weighted_matrix_tree]
  unfold treePolynomial
  apply Finset.sum_congr rfl; intro f _
  split_ifs
  · simp [edgeWeight, overlap, Finset.prod_ite]
  · rfl

private def baseInverse : Matrix V V ℝ := (population V)⁻¹ • (1 + allOnes)

private theorem base_inv : (base : Matrix V V ℝ)*baseInverse = 1 := by
  rw [baseInverse, Matrix.mul_smul, base_gram, smul_smul, inv_mul_cancel₀, one_smul]
  unfold population; positivity

theorem normalized_treePolynomial (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) :
    treePolynomial G z / treePolynomial G 1 = (1 + ((z-1)/population V) • G.lapMatrix ℝ).det := by
  have hb0 := congrArg Matrix.det (base_inv (V:=V))
  rw [det_mul, det_one] at hb0
  have hb : (base : Matrix V V ℝ).det ≠ 0 := by intro h; rw [h,zero_mul] at hb0; norm_num at hb0
  have hi : (baseInverse : Matrix V V ℝ).det = (base : Matrix V V ℝ).det⁻¹ := by
    field_simp; linarith
  rw [treePolynomial_eq_det, treePolynomial_eq_det, sub_self, zero_smul, add_zero,
    div_eq_mul_inv, ← hi, ← det_mul, add_mul, base_inv, lap_as_extended_minor G]
  have he : ((z-1)/population V) • (embedding * minor G * embedding.transpose) =
      embedding * (((z-1)/population V) • (minor G * embedding.transpose)) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  rw [he, det_one_add_mul_comm embedding]
  apply congrArg Matrix.det
  congr 1
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, gram_embedding,
    baseInverse, Matrix.mul_smul, smul_smul, div_eq_mul_inv]

theorem treePolynomial_one (G : SimpleGraph (Option V)) [DecidableRel G.Adj] [Nonempty V] :
    treePolynomial G 1 = population V ^ (Fintype.card V - 1) := by
  have hJ : (1 + (allOnes : Matrix V V ℝ)).det = population V := by
    have h : (allOnes : Matrix V V ℝ) =
        replicateCol Unit (fun _ : V => (1 : ℝ)) * replicateRow Unit (fun _ : V => (1 : ℝ)) := by
      ext i j; simp [allOnes, mul_apply]
    rw [h, det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct,population,add_comm]
  have hn : population V ≠ 0 := by unfold population; positivity
  have hh := congrArg Matrix.det (base_gram (V:=V))
  rw [det_mul, hJ, det_smul, det_one, mul_one] at hh
  rw [treePolynomial_eq_det, sub_self, zero_smul, add_zero]
  apply mul_right_cancel₀ hn
  rw [hh, ← pow_succ, Nat.sub_add_cancel (Fintype.card_pos : 0 < Fintype.card V)]

theorem treePolynomial_pos (G : SimpleGraph (Option V)) [DecidableRel G.Adj] {z : ℝ}
    (hz : 0 < z) : 0 < treePolynomial G z := by
  classical
  apply Finset.sum_pos'
  · intro f _; split_ifs <;> positivity
  · let f : V → Option V := fun _ => none
    have hf : Rooted f := fun i => Acc.intro i fun _ h => by cases h
    exact ⟨f, mem_univ _, by simp [hf, pow_pos hz]⟩

end CayleyOverlap
