import Mathlib

/-! A first-exit determinant for a finite graded directed graph. An unrestricted
path kernel supplies the entries; a linearity argument at the last row enforces
absorption at the boundary. Hrishikesh Huilgolkar. -/

namespace FirstExit
open Matrix
open scoped BigOperators Matrix

variable {S : Type*} [DecidableEq S] (B : Finset S) (t : S) (K : S → S → ℤ)
abbrev Index := ↥B ⊕ Unit

def row (s : S) : Index B → ℤ := Sum.elim (fun i => K s i.val) (fun _ => K s t)

def upper : Matrix B B ℤ := Matrix.of (fun i j => K i.val j.val)
def lastColumn : Matrix B Unit ℤ := Matrix.of (fun i _ => K i.val t)
def base : Matrix (Index B) (Index B) ℤ :=
  Matrix.fromBlocks (upper B K) (lastColumn B t K) 0 1

noncomputable def determinant (s : S) : ℤ :=
  ((base B t K).updateRow (.inr ()) (row B t K s)).det

theorem on_boundary {s : S} (hs : s ∈ B) : determinant B t K s = 0 := by
  classical
  let i : ↥B := ⟨s,hs⟩
  have he : row B t K s = base B t K (.inl i) := by funext j; cases j <;> rfl
  rw [determinant,he]
  exact Matrix.det_updateRow_eq_zero (by simp)

theorem triangular (grade : S → ℕ) (diagonal : ∀ s, K s s = 1)
    (zero : ∀ s u, s ≠ u → grade u ≤ grade s → K s u = 0) :
    (upper B K).det = 1 := by
  classical
  let g : ↥B → ℕ := fun i => grade i.val
  have tri : (upper B K).BlockTriangular g := by
    intro i j h
    apply zero _ _ _ h.le
    intro he
    have h' : i = j := Subtype.ext he
    subst j
    exact (lt_irrefl _) h
  rw [tri.det]
  apply Finset.prod_eq_one
  intro k _
  have e : (upper B K).toSquareBlock g k = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      exact diagonal i.val.val
    · rw [Matrix.one_apply_ne hij]
      apply zero
      · intro hh
        exact hij (Subtype.ext (Subtype.ext hh))
      · exact le_of_eq (j.property.trans i.property.symm)
  rw [e, Matrix.det_one]

theorem at_terminal (grade : S → ℕ) (diagonal : ∀ s, K s s = 1)
    (zero : ∀ s u, s ≠ u → grade u ≤ grade s → K s u = 0)
    (last : ∀ b ∈ B, K t b = 0) : determinant B t K t = 1 := by
  classical
  have he : row B t K t = base B t K (.inr ()) := by
    funext j
    cases j with
    | inl j => exact last _ j.property
    | inr j => cases j; exact (diagonal t).trans (by simp [base])
  rw [determinant, he, Matrix.updateRow_eq_self, base, Matrix.det_fromBlocks_zero₂₁,
    triangular B K grade diagonal zero, Matrix.det_one, mul_one]

theorem step {I : Type*} (choices : Finset I) (next : I → S) (s : S)
    (split : ∀ u, u ∈ B ∨ u = t → K s u = ∑ i ∈ choices, K (next i) u) :
    determinant B t K s = ∑ i ∈ choices, determinant B t K (next i) := by
  classical
  have hr : row B t K s = ∑ i ∈ choices, row B t K (next i) := by
    funext j
    rw [Finset.sum_apply]
    cases j with
    | inl j => exact split _ (.inl j.property)
    | inr j => exact split _ (.inr rfl)
  simp only [determinant, ← Matrix.cramer_transpose_apply]
  rw [hr, map_sum, Finset.sum_apply]

end FirstExit

