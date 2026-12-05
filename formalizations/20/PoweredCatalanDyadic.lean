import Mathlib

/-!
# Dyadic sums for the powered Catalan production rule

Hrishikesh Huilgolkar. Source question: https://mathoverflow.net/q/445425 .
The formal theorem identifies the original binary recurrence with the weighted-walk
production rule for every length. Its interpretation as avoidance of the vincular pattern
1-23-4 uses Callan's published bijection (https://arxiv.org/abs/1008.2375).
-/

namespace PoweredCatalanDyadic

open Finset

/-- The value of a remaining binary word when the current height is h. -/
def value (w h : ℕ) : ℕ :=
  if hw : w = 0 then 1
  else if w % 2 = 0 then value (w / 2) (h + 1)
  else ∑ i ∈ range (h + 1), (i + 1) * value (w / 2) i
termination_by w
decreasing_by all_goals omega

@[simp] theorem value_zero (h : ℕ) : value 0 h = 1 := by
  rw [value]
  simp

theorem value_even (w h : ℕ) : value (2*w) h = value w (h+1) := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [value]
    simp [hw]

theorem value_odd (w h : ℕ) :
    value (2*w+1) h = ∑ i ∈ range (h+1), (i+1)*value w i := by
  rw [value]
  simp [show (2*w+1)/2 = w by omega, show (2*w+1)%2 = 1 by omega]

theorem value_shift (k w h : ℕ) : value (2^k*w) h = value w (h+k) := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [show 2^(k+1)*w = 2*(2^k*w) by ring, value_even, ih]
    congr 1
    omega

/-- Number whose original definition uses the two-adic valuation of its argument. -/
def binary (n : ℕ) : ℕ := value n 0

@[simp] theorem binary_zero : binary 0 = 1 := value_zero 0

theorem binary_recurrence (k w : ℕ) :
    binary (2^k*(2*w+1)) = ∑ i ∈ range (k+1), (i+1)*binary (2^i*w) := by
  simp [binary, value_shift, value_odd]

/-- A rise to h+1 has weight one; a move to i ≤ h has i+1 choices. -/
def walks : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, h => walks n (h+1) + ∑ i ∈ range (h+1), (i+1)*walks n i

private theorem split (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ range (2*m), f k =
      (∑ k ∈ range m, f (2*k)) + ∑ k ∈ range m, f (2*k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega, sum_range_succ, sum_range_succ, ih]
    rw [sum_range_succ, sum_range_succ (f := fun k => f (2*k+1))]
    omega

theorem dyadic_all_heights (n h : ℕ) :
    ∑ w ∈ range (2^n), value w h = walks n h := by
  induction n generalizing h with
  | zero => simp [walks]
  | succ n ih =>
    rw [show 2^(n+1) = 2*(2^n) by ring, split]
    simp_rw [value_even, value_odd]
    rw [sum_comm (s := range (2^n)) (t := range (h+1))]
    simp_rw [← mul_sum, ih]
    rfl

theorem dyadic_powered_catalan (n : ℕ) :
    ∑ w ∈ range (2^n), binary w = walks n 0 := dyadic_all_heights n 0

/-- The same conclusion for any presentation of the original sequence. -/
theorem source_recurrence_implies_dyadic_sum (b : ℕ → ℕ) (b0 : b 0 = 1)
    (step : ∀ k t, b (2^k*(2*t+1)) = ∑ i ∈ range (k+1), (i+1)*b (2^i*t))
    (n h : ℕ) :
    ∑ w ∈ range (2^n), b (2^h*w) = walks n h := by
  induction n generalizing h with
  | zero => simp [walks, b0]
  | succ n ih =>
    rw [show 2^(n+1) = 2*(2^n) by ring, split]
    simp_rw [show ∀ t, 2^h*(2*t) = 2^(h+1)*t by intro t; ring, step]
    rw [sum_comm (s := range (2^n)) (t := range (h+1))]
    simp_rw [← mul_sum, ih]
    rfl

/-- Constructive production histories. A down-step to i selects a color in Fin (i+1). -/
def History : ℕ → ℕ → Type
  | 0, _ => Unit
  | n+1, h =>
    History n (h+1) ⊕ (Σ i : Fin (h+1), Fin (i.val+1) × History n i.val)

instance historyFintype (n h : ℕ) : Fintype (History n h) := by
  induction n generalizing h with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI (k : ℕ) := ih k
    unfold History
    infer_instance

theorem history_card (n h : ℕ) : Fintype.card (History n h) = walks n h := by
  induction n generalizing h with
  | zero => change Fintype.card Unit = 1; simp
  | succ n ih =>
    rw [show Fintype.card (History (n+1) h) =
        Fintype.card (History n (h+1) ⊕ (Σ i : Fin (h+1), Fin (i.val+1) × History n i.val)) from
      Fintype.card_congr (Equiv.refl _)]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, ih]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i+1)*walks n i) (h+1)]
    rfl

/-- At initial height zero, dyadic block sums are cardinalities of powered Catalan histories. -/
theorem source_dyadic_count (n : ℕ) :
    (∑ w ∈ range (2^n), binary w) = Fintype.card (History n 0) := by
  rw [history_card, dyadic_powered_catalan]

/-- The entry in row h, column j of the zero-indexed production matrix. -/
def weight (h j : ℕ) : ℕ :=
  (if j = h+1 then 1 else 0) + (if j ≤ h then j+1 else 0)

/-- Forward counts; index j here is Callan's column j+1, and n is his row n+1. -/
def row : ℕ → ℕ → ℕ
  | 0,j => if j=0 then 1 else 0
  | n+1,j => ∑ h ∈ range (n+1), row n h * weight h j

private theorem cut (f : ℕ → ℕ) (h N : ℕ) (hb : h < N) :
    (∑ j ∈ range N, if j ≤ h then f j else 0) = ∑ j ∈ range (h+1), f j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp
  omega

private theorem step_weight (v : ℕ → ℕ) (h N : ℕ) (hh : h+1 < N) :
    ∑ j ∈ range N, weight h j * v j =
      v (h+1) + ∑ j ∈ range (h+1), (j+1)*v j := by
  simp only [weight, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  rw [sum_ite_eq', if_pos (mem_range.mpr hh), cut _ _ _ (by omega)]
  rw [sum_add_distrib]

theorem forward_backward (n m : ℕ) :
    ∑ h ∈ range (n+1), row n h * walks m h = walks (n+m) 0 := by
  induction n generalizing m with
  | zero => simp [row]
  | succ n ih =>
    calc
      _ = ∑ j ∈ range (n+2), ∑ h ∈ range (n+1),
          row n h * (weight h j * walks m j) := by
            simp only [row, sum_mul, mul_assoc]
      _ = ∑ h ∈ range (n+1), ∑ j ∈ range (n+2),
          row n h * (weight h j * walks m j) := sum_comm
      _ = ∑ h ∈ range (n+1), row n h * walks (m+1) h := by
        apply sum_congr rfl
        intro h hh
        rw [← mul_sum, step_weight]
        · rfl
        · have := mem_range.mp hh; omega
      _ = _ := by rw [ih]; congr 1; omega

/-- The explicit last-step recurrence from the question, with zero-based row/column labels. -/
theorem row_recurrence (n j : ℕ) :
    row (n+1) j =
      (if 0 < j ∧ j ≤ n+1 then row n (j-1) else 0) +
        (j+1) * ∑ h ∈ range (n+1), if j ≤ h then row n h else 0 := by
  simp only [row, weight, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
  congr 1
  · cases j with
    | zero => simp
    | succ j =>
      simp
  · rw [mul_sum]
    apply sum_congr rfl
    intro h _
    split_ifs <;> simp [add_mul, mul_comm]

/-- The binary sum is exactly the row sum of the recurrence stated in MO 445425. -/
theorem dyadic_eq_callan_row (n : ℕ) :
    (∑ k ∈ range (2^n), binary k) = ∑ j ∈ range (n+1), row n j := by
  rw [dyadic_powered_catalan]
  simpa [walks] using (forward_backward n 0).symm

/-- Both sides of the original conjecture specified solely by their independent source
recurrences. The right-hand table starts in row 1, column 1 (indices 0,0 below). -/
theorem question_445425 (b : ℕ → ℕ) (u : ℕ → ℕ → ℕ)
    (b0 : b 0 = 1)
    (bs : ∀ k t, b (2^k*(2*t+1)) = ∑ i ∈ range (k+1), (i+1)*b (2^i*t))
    (u0 : ∀ j, u 0 j = if j=0 then 1 else 0)
    (us : ∀ n j, u (n+1) j =
      (if 0 < j ∧ j ≤ n+1 then u n (j-1) else 0) +
        (j+1) * ∑ h ∈ range (n+1), if j ≤ h then u n h else 0)
    (n : ℕ) :
    (∑ k ∈ range (2^n), b k) = ∑ j ∈ range (n+1), u n j := by
  have agree (m j : ℕ) : u m j = row m j := by
    induction m generalizing j with
    | zero => exact u0 j
    | succ m ih => rw [us, row_recurrence]; simp_rw [ih]
  simp_rw [agree]
  calc
    _ = walks n 0 := by simpa using source_recurrence_implies_dyadic_sum b b0 bs n 0
    _ = _ := by simpa [walks] using (forward_backward n 0).symm

/-- Only the middle two positions of a forbidden increasing quartet must be adjacent. -/
def Avoids {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n, i < j ∧ k.val = j.val+1 ∧ k < l ∧
      π i < π j ∧ π j < π k ∧ π k < π l

/-- An equivalent local test for a permutation, independent of the recurrences. -/
theorem avoids_iff_extremal_ascents {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Avoids π ↔ ∀ j k : Fin n, k.val = j.val+1 → π j < π k →
      (∀ i : Fin n, i < j → π j ≤ π i) ∨ (∀ l : Fin n, k < l → π l ≤ π k) := by
  constructor
  · intro h j k hjk hπ
    by_cases left : ∀ i : Fin n, i < j → π j ≤ π i
    · exact Or.inl left
    · push Not at left
      obtain ⟨i,hij,hi⟩ := left
      right
      intro l hkl
      by_contra! hl
      exact h ⟨i,j,k,l,hij,hjk,hkl,hi,hπ,hl⟩
  · intro h ⟨i,j,k,l,hij,hjk,hkl,hi,hπ,hl⟩
    rcases h j k hjk hπ with left | right
    · exact (not_lt_of_ge (left i hij)) hi
    · exact (not_lt_of_ge (right l hkl)) hl

noncomputable def avoidanceCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => Avoids π)).card

/-- This named proposition is the external Callan enumeration, so its status is visible
in the hypotheses of the permutation-count corollary. -/
def CallanEnumeration : Prop :=
  ∀ n : ℕ, avoidanceCount (n+1) = ∑ j ∈ range (n+1), row n j

theorem permutation_form_of_question (callan : CallanEnumeration) (n : ℕ) :
    (∑ k ∈ range (2^n), binary k) = avoidanceCount (n+1) :=
  (dyadic_eq_callan_row n).trans (callan n).symm

#print axioms question_445425
#print axioms dyadic_eq_callan_row
#print axioms source_dyadic_count
#print axioms permutation_form_of_question

end PoweredCatalanDyadic
