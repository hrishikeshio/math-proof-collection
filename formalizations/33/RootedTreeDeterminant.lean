import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Weighted spanning trees from a parent map

Hrishikesh Huilgolkar. The extra vertex `none` is the distinguished root.
A choice of one parent for each other vertex is a rooted labelled tree when
following the parent arrows terminates. Determinant multilinearity gives the
weighted generating polynomial without assuming the matrix-tree theorem.
-/

noncomputable section
namespace CayleyOverlap
open Matrix Finset
open scoped BigOperators Classical

variable {V : Type*}

def parentRel (f : V → Option V) (j i : V) : Prop := f i = some j
def Rooted (f : V → Option V) : Prop := ∀ i, Acc (parentRel f) i

private theorem acc_iff_parent (f : V → Option V) {i j : V} (h : f i = some j) :
    Acc (parentRel f) i ↔ Acc (parentRel f) j := by
  constructor
  · intro hi; exact hi.inv h
  · intro hj
    constructor
    intro k hk
    have hkj : some k = some j := hk.symm.trans h
    exact Option.some.inj hkj ▸ hj

private theorem no_self (f : V → Option V) {i : V} (hi : Acc (parentRel f) i) :
    f i ≠ some i := by
  induction hi with
  | intro i _ ih => exact fun h => ih i h h

variable [Fintype V] [DecidableEq V]

def incidenceRow (i : V) (p : Option V) (j : V) : ℝ :=
  (if i=j then 1 else 0) - (if p=some j then 1 else 0)

def parentMatrix (f : V → Option V) : Matrix V V ℝ := fun i => incidenceRow i (f i)

private theorem det_of_rooted {f : V → Option V} (hf : Rooted f) : (parentMatrix f).det = 1 := by
  classical
  rw [← det_transpose, det_apply']
  refine (sum_eq_single 1 ?_ ?_).trans ?_
  · intro σ _ hσ
    have hz : ∃ i, parentMatrix f i (σ i) = 0 := by
      by_contra! hn
      apply hσ
      apply Equiv.ext
      intro i
      change σ i = i
      induction hf i with
      | intro i _ ih =>
        by_contra hne
        have hij : i ≠ σ i := Ne.symm hne
        have hp : f i = some (σ i) := by
          by_contra hbad
          exact hn i (by simp [parentMatrix, incidenceRow, hij, hbad])
        exact hne (σ.injective (ih (σ i) hp))
    obtain ⟨i,hi⟩ := hz
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ i) (f := fun j => (parentMatrix f).transpose (σ j) j) hi
  · simp
  · simp [parentMatrix, incidenceRow, no_self f (hf _)]

private theorem det_of_not_rooted {f : V → Option V} (hf : ¬Rooted f) : (parentMatrix f).det = 0 := by
  classical
  let v : V → ℝ := fun i => if Acc (parentRel f) i then 0 else 1
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := not_forall.mp hf
    intro hz
    have he := congrFun hz i
    simp [v,hi] at he
  · ext i
    change (∑ j, ((if i=j then (1:ℝ) else 0) - (if f i=some j then 1 else 0))*v j) = 0
    simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
    rw [sum_sub_distrib]
    simp only [sum_ite_eq, mem_univ, if_true]
    cases hi : f i with
    | none =>
      have ha : Acc (parentRel f) i := Acc.intro i fun j hj => by
        have : none = some j := hi.symm.trans hj
        contradiction
      simp [v,ha]
    | some k =>
      simp [v, acc_iff_parent f hi]

theorem parentMatrix_det (f : V → Option V) : (parentMatrix f).det =
    if Rooted f then 1 else 0 := by
  classical
  split_ifs with h
  · exact det_of_rooted h
  · exact det_of_not_rooted h

def reducedLaplacian (w : V → Option V → ℝ) : Matrix V V ℝ :=
  fun i => ∑ j : Option V, w i j • incidenceRow i j

/-- Weighted matrix-tree formula for an arbitrary root and arbitrary weights. -/
theorem weighted_matrix_tree (w : V → Option V → ℝ) :
    (reducedLaplacian w).det =
      ∑ f : V → Option V, if Rooted f then ∏ i, w i (f i) else 0 := by
  classical
  let D := (Matrix.detRowAlternating : (V → ℝ) [⋀^V]→ₗ[ℝ] ℝ).toMultilinearMap
  change D (fun i => ∑ j : Option V, w i j • incidenceRow i j) = _
  rw [D.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [D.map_smul_univ]
  change (∏ i, w i (f i)) * (parentMatrix f).det = _
  rw [parentMatrix_det]
  split_ifs <;> simp

end CayleyOverlap
