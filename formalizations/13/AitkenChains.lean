import Mathlib

/-! The determinant for the skew-tableau factors in manuscript 13.
Hrishikesh Huilgolkar, with AI assistance. The factorial determinant for
standard skew tableaux is Aitken's classical formula. -/
namespace AdmissibleTableaux.Aitken
open Finset Matrix
variable {p : ℕ}

def invFactorial (z : ℤ) : ℚ := if 0 ≤ z then 1/(z.toNat.factorial:ℚ) else 0

private theorem invFactorial_pred (z : ℤ) :
    invFactorial (z-1) = (z:ℚ)*invFactorial z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => norm_num [invFactorial]
    | succ n =>
      have h : ((n+1:ℕ):ℤ)-1 = n := by omega
      change invFactorial (((n+1:ℕ):ℤ)-1) = (((n+1:ℕ):ℤ):ℚ)*invFactorial ((n+1:ℕ):ℤ)
      rw [h]
      simp [invFactorial,Nat.factorial_succ]
      rw [if_pos (by omega)]
      field_simp
  | negSucc n =>
    simp [invFactorial]

def tableauMatrix (x y : Fin p → ℤ) : Matrix (Fin p) (Fin p) ℚ :=
  fun i j => invFactorial (x i-y j)

def raise (y : Fin p → ℤ) (r : Fin p) : Fin p → ℤ := Function.update y r (y r+1)

private theorem entry (x y : Fin p → ℤ) (r i j : Fin p) :
    tableauMatrix x (raise y r) i j =
    (if j = r then ((x i-y j:ℤ):ℚ) else 1)*tableauMatrix x y i j := by
  by_cases h : j=r
  · subst j
    simp only [tableauMatrix,raise,Function.update_self,if_true]
    rw [show x i-(y r+1)=x i-y r-1 by omega,invFactorial_pred]
  · simp [h,tableauMatrix,raise,Function.update_of_ne]

/-- Summing the neighboring determinants multiplies the current one by the
total number of remaining unit steps. -/
theorem determinant_step (x y : Fin p → ℤ) :
    (∑ r, (tableauMatrix x (raise y r)).det) =
      ((∑ i, (x i:ℚ))-(∑ i, (y i:ℚ)))*(tableauMatrix x y).det := by
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [entry,Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq',Finset.mem_univ,if_true, Int.cast_sub]
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Equiv.sum_comp σ (fun i => (x i:ℚ))]
  ring

#print axioms determinant_step

private theorem raise_sum (y : Fin p → ℤ) (r : Fin p) :
    (∑ i, raise y r i) = (∑ i, y i)+1 := by
  have h (i : Fin p) : raise y r i = y i+(if i=r then 1 else 0) := by
    by_cases hi : i=r <;> simp [raise,Function.update,hi]
  simp [h,Finset.sum_add_distrib]

private theorem bad_step {y : Fin p → ℤ} (hy : StrictAnti y) (r : Fin p)
    (h : ¬ StrictAnti (raise y r)) : ∃ i, i ≠ r ∧ raise y r i = raise y r r := by
  change ¬ ∀ ⦃i j : Fin p⦄, i < j → raise y r j < raise y r i at h
  push Not at h
  obtain ⟨i,j,hij,hh⟩ := h
  have h0 := hy hij
  by_cases hj : j=r
  · subst j
    refine ⟨i,ne_of_lt hij,?_⟩
    simp [raise,ne_of_lt hij] at hh ⊢
    omega
  · by_cases hi : i=r
    · subst i
      simp [raise,hj] at hh
      omega
    · simp [raise,hi,hj] at hh
      omega

private theorem blocked {x y : Fin p → ℤ} (hy : StrictAnti y) (r : Fin p)
    (h : ¬StrictAnti (raise y r)) : (tableauMatrix x (raise y r)).det = 0 := by
  obtain ⟨i,hir,he⟩ := bad_step hy r h
  exact Matrix.det_zero_of_column_eq hir (fun _ => by simp only [tableauMatrix,he])

private theorem diagonal (x : Fin p → ℤ) (hx : StrictAnti x) : (tableauMatrix x x).det=1 := by
  have hh : (tableauMatrix x x).IsUpperTriangular := by
    intro i j hij
    have hl : x i < x j := hx hij
    exact if_neg (show ¬0 ≤ x i-x j by omega)
  rw [Matrix.det_of_isUpperTriangular hh]
  simp [tableauMatrix,invFactorial]

private theorem unequal_zero {x y : Fin p → ℤ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hs : (∑ i, x i) = ∑ i, y i) (hne : x ≠ y) : (tableauMatrix x y).det=0 := by
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have bad : ∃ i : Fin p, x (σ i) < y i := by
    by_contra! h
    have eqs : ∀ i, x (σ i) = y i := by
      intro i
      by_contra hi
      have hh := Finset.sum_lt_sum (s:=Finset.univ) (fun t _ => h t)
        ⟨i,mem_univ _,lt_of_le_of_ne (h i) (Ne.symm hi)⟩
      rw [Equiv.sum_comp σ,hs] at hh
      exact lt_irrefl _ hh
    have hmono : StrictMono σ := by
      intro i j hij
      have hh := hy hij
      rw [←eqs i,←eqs j] at hh
      exact hx.lt_iff_gt.mp hh
    have he := hmono.eq_id
    apply hne
    funext i
    simpa only [show σ i = i from congrFun he i] using eqs i
  obtain ⟨i,hi⟩ := bad
  have hp : (∏ j, tableauMatrix x y (σ j) j)=0 := Finset.prod_eq_zero (mem_univ i)
    (if_neg (show ¬0 ≤ x (σ i)-y i by omega))
  rw [hp,mul_zero]

/-- Number of saturated chains of upwards unit steps inside the strict chamber.
Subtracting the row index identifies these walks with skew-tableau corner chains. -/
noncomputable def chains (x : Fin p → ℤ) : ℕ → (Fin p → ℤ) → ℕ
  | 0, y => if y=x then 1 else 0
  | n+1, y => ∑ r, if StrictAnti (raise y r) then chains x n (raise y r) else 0

theorem aitken_chains (x y : Fin p → ℤ) (n : ℕ) (hx : StrictAnti x) (hy : StrictAnti y)
    (hs : (∑ i, x i)-(∑ i, y i)=n) :
    (chains x n y:ℚ) = n.factorial * (tableauMatrix x y).det := by
  classical
  induction n generalizing y with
  | zero =>
    by_cases hxy : y=x
    · subst y; simp [chains,diagonal _ hx]
    · have hh : (∑ i, x i)=∑ i,y i := by omega
      simp [chains,hxy,unequal_zero hx hy hh (Ne.symm hxy)]
  | succ n ih =>
    have he (r : Fin p) : ((if StrictAnti (raise y r) then chains x n (raise y r) else 0 : ℕ):ℚ) =
        n.factorial*(tableauMatrix x (raise y r)).det := by
      by_cases hr : StrictAnti (raise y r)
      · rw [if_pos hr]
        exact ih _ hr (by rw [raise_sum]; omega)
      · simp [hr,blocked hy r hr]
    have hr : (∑ i, (x i:ℚ))-(∑ i, (y i:ℚ))=(n:ℚ)+1 := by exact_mod_cast hs
    simp only [chains,Nat.cast_sum,he,←Finset.mul_sum,determinant_step,hr,Nat.factorial_succ]
    push_cast
    ring

#print axioms aitken_chains
end AdmissibleTableaux.Aitken
