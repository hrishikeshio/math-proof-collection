import AitkenChains
import TableauResidual

/-! The Aitken skew-tableau determinant counts actual orders of the cells
between two partition stages of the admissible-tableaux problem.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.Residual
open FirstExitFormula Aitken
open scoped BigOperators

variable {w : ℕ}

/-- After negation and an index shift, removing a box from left-to-right
residual heights becomes an upward unit step in a strict chamber. -/
def shifted (r : Fin w → ℕ) (i : Fin w) : ℤ :=
  -(r i : ℤ) - (i.val : ℤ)

theorem shifted_strict_iff {r : Fin w → ℕ} :
    StrictAnti (shifted r) ↔ Monotone r := by
  refine ⟨?_, ?_⟩
  · intro h
    cases w with
    | zero => intro i; exact i.elim0
    | succ n =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have he := h (Fin.castSucc_lt_succ (i := i))
      simp only [shifted, Fin.val_castSucc, Fin.val_succ] at he
      omega
  · intro h i j hij
    have hh := h hij.le
    have hi : i.val < j.val := hij
    simp only [shifted]
    omega

theorem shifted_lower (r : Fin w → ℕ) (j : Fin w) (hp : 0 < r j) :
    shifted (lower r j) = raise (shifted r) j := by
  funext i
  by_cases he : i = j
  · subst i
    rw [raise, Function.update_self]
    simp only [shifted, lower_self]
    omega
  · rw [raise, Function.update_of_ne he]
    simp only [shifted, lower_other _ he]

theorem shifted_injective : Function.Injective (@shifted w) := by
  intro a b h
  funext i
  have hi := congrFun h i
  simp only [shifted] at hi
  omega

private theorem chain_zero_beyond {x y : Fin w → ℤ} (n : ℕ)
    {j : Fin w} (hj : x j < y j) : chains x n y = 0 := by
  classical
  induction n generalizing y with
  | zero =>
    rw [chains, if_neg]
    intro h
    rw [h] at hj
    exact lt_irrefl _ hj
  | succ n ih =>
    rw [chains]
    apply Finset.sum_eq_zero
    intro r _
    split
    · apply ih
      by_cases hr : j = r
      · subst r
        simp only [raise, Function.update_self]
        omega
      · simpa only [raise, Function.update_of_ne hr]
    · rfl

private theorem chains_step_within {a b : Fin w → ℕ} (hab : b ≤ a) (hma : Monotone a) (n : ℕ) :
    chains (shifted b) (n+1) (shifted a) =
      ∑ j ∈ Finset.univ.filter (fun j => eligible a j ∧ b j < a j),
        chains (shifted b) n (shifted (lower a j)) := by
  classical
  rw [chains, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hgt : b j < a j
  · have hp : 0 < a j := by omega
    have he : StrictAnti (raise (shifted a) j) ↔ eligible a j := by
      rw [← shifted_lower _ _ hp, shifted_strict_iff]
      exact ⟨eligible_of_mono_lower hp, eligible_mono_lower hma⟩
    simp [he, hgt, shifted_lower _ _ hp]
  · have hEq : a j = b j := by
      have hj : b j ≤ a j := hab j
      omega
    have hlt : shifted b j < raise (shifted a) j j := by
      simp [raise, shifted, hEq]
    simp [hgt, chain_zero_beyond n hlt]

private theorem total_le {a b : Fin w → ℕ} (h : a ≤ b) :
    (∑ i, a i) ≤ ∑ i, b i :=
  Finset.sum_le_sum fun i _ => h i

private theorem eq_of_total_eq {a b : Fin w → ℕ} (h : a ≤ b)
    (he : (∑ i, a i) = ∑ i, b i) : a = b := by
  funext j
  refine (h j).antisymm ?_
  by_contra! hh
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => h i) ⟨j, Finset.mem_univ _, hh⟩
  exact (ne_of_lt hlt) he

/-- Paths in a strict chamber enumerate exactly the legal placements between
the two given residual partitions of the prescribed shape. -/
theorem orders_eq_chains {h a b : Fin w → ℕ} (hh : Antitone h)
    (ha : a ≤ h) (hab : b ≤ a) (hma : Monotone a) (hmb : Monotone b) :
    (labelOrders (tableauBefore h) (cells h a \ cells h b)).card =
      chains (shifted b) ((∑ i, a i) - ∑ i, b i) (shifted a) := by
  classical
  generalize hn : (∑ i, a i) - (∑ i, b i) = n
  induction n generalizing a with
  | zero =>
    have he : a = b := (eq_of_total_eq hab (by have := total_le hab; omega)).symm
    subst a
    simp [chains, orders_empty]
  | succ n ih =>
    have hne : (cells h a \ cells h b).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      rw [cells_subset_iff ha]
      intro hab'
      obtain rfl : a = b := le_antisymm hab' hab
      omega
    rw [orders_recur _ _ hne, sum_steps hh ha (valid_of_mono h hmb)
      (fun s => (labelOrders (tableauBefore h) s).card),
      chains_step_within hab hma n]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨_, he, hj'⟩ := Finset.mem_filter.mp hj
    have hl := lower_le a j
    have hlb : b ≤ lower a j := by
      intro k
      by_cases hk : k = j
      · subst k
        change b j ≤ lower a j j
        rw [lower_self]
        omega
      · simpa [lower_other _ hk] using hab k
    have hn' : (∑ i, lower a j i) - (∑ i, b i) = n := by
      have := total_lower a j he.1
      omega
    exact ih (hl.trans ha) hlb (eligible_mono_lower hma he) hn'

/-- Aitken's factorial determinant, with the residuals read right to left
as partition parts. Trailing zero parts can be retained. -/
def skewMatrix (a b : Fin w → ℕ) : Matrix (Fin w) (Fin w) ℚ :=
  fun i j => invFactorial ((a i.rev : ℤ) - (b j.rev : ℤ) - (i.val : ℤ) + (j.val : ℤ))

def skewWeight (a b : Fin w → ℕ) : ℚ :=
  (((∑ i, a i) - ∑ i, b i).factorial : ℚ) * (skewMatrix a b).det

theorem skewMatrix_det (a b : Fin w → ℕ) :
    (skewMatrix a b).det = (tableauMatrix (shifted b) (shifted a)).det := by
  have he : skewMatrix a b =
      Matrix.reindex Fin.revPerm Fin.revPerm (tableauMatrix (shifted b) (shifted a)).transpose := by
    ext i j
    simp only [skewMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, Fin.revPerm_symm, Fin.revPerm_apply, tableauMatrix, shifted]
    congr 1
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega
  rw [he, Matrix.det_reindex_self, Matrix.det_transpose]

theorem orders_eq_aitken {h a b : Fin w → ℕ} (hh : Antitone h)
    (ha : a ≤ h) (hab : b ≤ a) (hma : Monotone a) (hmb : Monotone b) :
    ((labelOrders (tableauBefore h) (cells h a \ cells h b)).card : ℚ) = skewWeight a b := by
  have hs :
      (∑ i, shifted b i) - (∑ i, shifted a i) = (((∑ i, a i) - ∑ i, b i : ℕ) : ℤ) := by
    have hle := total_le hab
    simp [shifted, Finset.sum_sub_distrib, Nat.cast_sub hle]
    ring
  rw [orders_eq_chains hh ha hab hma hmb, aitken_chains _ _ _
    (shifted_strict_iff.mpr hmb) (shifted_strict_iff.mpr hma) hs, skewWeight, skewMatrix_det]

#print axioms orders_eq_aitken
end AdmissibleTableaux.Residual
