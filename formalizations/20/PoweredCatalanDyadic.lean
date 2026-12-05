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

/-- Marks are indexed by positions. Their values give Rubey's subset of labels. -/
def RunStart {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∀ i : Fin n, i.val+1=j.val → π j < π i

def Marked {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  RunStart π j ∧ ∃ l : Fin n, j < l ∧ π j < π l

def RightMaximum {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∀ l : Fin n, j < l → π l ≤ π j

theorem unmarked_start {n : ℕ} {π : Equiv.Perm (Fin n)} {j : Fin n}
    (hstart : RunStart π j) (h : ¬ Marked π j) : RightMaximum π j := by
  intro l hl
  exact le_of_not_gt (fun hgt => h ⟨hstart,l,hl,hgt⟩)

theorem starts_or_preceded_by_ascent {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    RunStart π j ∨ ∃ i : Fin n, i.val+1=j.val ∧ π i < π j := by
  by_cases hs : RunStart π j
  · exact Or.inl hs
  · unfold RunStart at hs
    push Not at hs
    obtain ⟨i,hij,hle⟩ := hs
    exact Or.inr ⟨i,hij,lt_of_le_of_ne hle fun he => by
      have := congrArg Fin.val (π.injective he)
      omega⟩

theorem unmarked_ascent_ends_at_maximum {n : ℕ} {π : Equiv.Perm (Fin n)}
    (ha : Avoids π) {j k : Fin n} (hjk : k.val=j.val+1) (hπ : π j < π k)
    (hu : ¬ Marked π j) : RightMaximum π k := by
  rcases starts_or_preceded_by_ascent π j with hs | ⟨i,hij,hi⟩
  · exact False.elim (hu ⟨hs,k,show j.val < k.val by omega,hπ⟩)
  · rcases (avoids_iff_extremal_ascents π).mp ha j k hjk hπ with he | he
    · exact False.elim (not_lt_of_ge (he i (show i.val < j.val by omega)) hi)
    · exact he

theorem adjacent_unmarked_end_at_maximum {n : ℕ} {π : Equiv.Perm (Fin n)}
    (ha : Avoids π) {j k : Fin n} (hjk : k.val=j.val+1)
    (hj : ¬ Marked π j) (hk : ¬ Marked π k) : RightMaximum π k := by
  rcases lt_trichotomy (π j) (π k) with h | h | h
  · exact unmarked_ascent_ends_at_maximum ha hjk h hj
  · have := congrArg Fin.val (π.injective h)
    omega
  · apply unmarked_start _ hk
    intro i hi
    have hpos : i=j := Fin.ext (by omega)
    rwa [hpos]

theorem unmarked_first_is_largest {n : ℕ} (π : Equiv.Perm (Fin (n+1)))
    (h : ¬ Marked π 0) : π 0=Fin.last n := by
  have hm := unmarked_start (π:=π) (j:=0) (by intro i hi; simp at hi) h
  let p := π.symm (Fin.last n)
  have hp : π p = Fin.last n := π.apply_symm_apply _
  by_cases hz : p=0
  · rwa [hz] at hp
  · exact le_antisymm (Fin.le_last _) (hp ▸ hm p (Fin.pos_iff_ne_zero.mpr hz))

theorem empty_marked_iff_decreasing {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∀ j, ¬ Marked π j) ↔ StrictAnti π := by
  constructor
  · intro hu
    have hr (d : ℕ) : ∀ j : Fin n, j.val=d → RightMaximum π j := by
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro j hd
        apply unmarked_start _ (hu j)
        intro i hij
        have hlt : i<j := by change i.val < j.val; omega
        exact lt_of_le_of_ne (ih i.val (by omega) i rfl j hlt)
          (fun he => hlt.ne (π.injective he).symm)
    intro j k hjk
    exact lt_of_le_of_ne (hr j.val j rfl k hjk) (fun he => hjk.ne (π.injective he).symm)
  · rintro h j ⟨_,l,hjl,hπ⟩
    exact (not_lt_of_ge (h hjl).le) hπ

/-- Prepending the largest card keeps the old relative order. -/
def frontMax {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases (Fin.last n) (fun j => (π j).castSucc)
  invFun := Fin.lastCases 0 (fun j => (π.symm j).succ)
  left_inv j := by
    cases j using Fin.cases <;> simp
  right_inv j := by
    cases j using Fin.lastCases <;> simp

@[simp] theorem frontMax_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    frontMax π 0 = Fin.last n := rfl

@[simp] theorem frontMax_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    frontMax π j.succ = (π j).castSucc := rfl

theorem frontMax_runStart {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    RunStart (frontMax π) j.succ ↔ RunStart π j := by
  constructor
  · intro h i hi
    exact h i.succ (by simp; omega)
  · intro h i
    refine Fin.cases (fun _ => Fin.castSucc_lt_last _) (fun k hk => ?_) i
    exact h k (by simp at hk; omega)

theorem frontMax_marked {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    Marked (frontMax π) j.succ ↔ Marked π j := by
  unfold Marked
  rw [frontMax_runStart]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨l,hl,hπ⟩
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x:=l)
      (fun hz => (Fin.not_lt_zero _ (hz ▸ hl)))
    exact ⟨k,Fin.succ_lt_succ_iff.mp hl,hπ⟩
  · rintro ⟨k,hk,hπ⟩
    exact ⟨k.succ,Fin.succ_lt_succ_iff.mpr hk,hπ⟩

theorem frontMax_avoids {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Avoids (frontMax π) ↔ Avoids π := by
  constructor
  · rintro h ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
    exact h ⟨i.succ,j.succ,k.succ,l.succ,Fin.succ_lt_succ_iff.mpr hij,
      by simp; omega,Fin.succ_lt_succ_iff.mpr hkl,hi,hj,hk⟩
  · rintro h ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
    have hpos : i≠0 := by
      rintro rfl
      exact not_lt_of_ge (Fin.le_last _) hi
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hpos
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x:=j)
      (fun hz => Fin.not_lt_zero _ (hz ▸ hij))
    have hposk : k≠0 := by intro hk0; subst k; simp at hjk
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hposk
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x:=l)
      (fun hz => Fin.not_lt_zero _ (hz ▸ hkl))
    exact h ⟨i,j,k,l,Fin.succ_lt_succ_iff.mp hij,by simp at hjk; omega,
      Fin.succ_lt_succ_iff.mp hkl,hi,hj,hk⟩

theorem empty_marked_iff_reverse {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∀ j, ¬ Marked π j) ↔ π=Fin.revPerm := by
  rw [empty_marked_iff_decreasing]
  constructor
  · intro h
    have hid := (Fin.rev_strictAnti.comp h).eq_id
    apply Equiv.ext
    intro i
    have hi := congrFun hid i
    change (π i).rev=i at hi
    simpa using congrArg Fin.rev hi
  · rintro rfl
    exact Fin.rev_strictAnti

theorem frontMax_injective (n : ℕ) : Function.Injective (@frontMax n) := by
  intro π σ he
  apply Equiv.ext
  intro i
  exact Fin.ext (congrArg (fun g : Equiv.Perm (Fin (n+1)) => (g i.succ).val) he)

theorem exists_unique_frontMax {n : ℕ} (ρ : Equiv.Perm (Fin (n+1))) (hρ : ρ 0=Fin.last n) :
    ∃! π : Equiv.Perm (Fin n), frontMax π=ρ := by
  have small (j : Fin n) : (ρ j.succ).val < n := by
    have hne : ρ j.succ ≠ Fin.last n :=
      fun he => j.succ_ne_zero (ρ.injective (he.trans hρ.symm))
    have hlt := lt_of_le_of_ne (Fin.le_last _) hne
    exact hlt
  let lower (j : Fin n) : Fin n := ⟨(ρ j.succ).val,small j⟩
  have hinj : Function.Injective lower := by
    intro i j he
    have hh : ρ i.succ=ρ j.succ := Fin.ext (congrArg (fun v : Fin n => v.val) he)
    exact Fin.succ_injective _ (ρ.injective hh)
  let π := Equiv.ofBijective lower (Finite.injective_iff_bijective.mp hinj)
  have hex : frontMax π=ρ := by
    apply Equiv.ext
    intro j
    cases j using Fin.cases with
    | zero => exact hρ.symm
    | succ j => exact Fin.ext rfl
  exact ⟨π,hex,fun σ hσ => frontMax_injective n (hσ.trans hex.symm)⟩

noncomputable def markedValues {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => Marked π (π.symm v)

@[simp] theorem mem_markedValues {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    v ∈ markedValues π ↔ Marked π (π.symm v) := by classical simp [markedValues]

theorem markedValues_frontMax {n : ℕ} (π : Equiv.Perm (Fin n)) :
    markedValues (frontMax π) = (markedValues π).map Fin.castSuccEmb := by
  ext v
  cases v using Fin.lastCases with
  | last =>
    rw [mem_markedValues]
    have hi : (frontMax π).symm (Fin.last n)=0 := (frontMax π).injective (by simp)
    rw [hi]
    have hnot : ¬ Marked (frontMax π) 0 := by
      rintro ⟨_,l,_,hl⟩
      exact not_lt_of_ge (Fin.le_last _) hl
    simp [hnot,Finset.mem_map]
  | cast j =>
    have hi : (frontMax π).symm j.castSucc=(π.symm j).succ :=
      (frontMax π).injective (by simp)
    simp [Finset.mem_map,hi,frontMax_marked]

theorem empty_marked_count (n : ℕ) :
    Nat.card {π : Equiv.Perm (Fin n) // Avoids π ∧ markedValues π=∅}=1 := by
  have eqq (π : Equiv.Perm (Fin n)) : markedValues π=∅ ↔ π=Fin.revPerm := by
    rw [← empty_marked_iff_reverse,Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h j hj
      apply h (π j)
      simpa using hj
    · intro h v hv
      exact h _ ((mem_markedValues π v).mp hv)
  let ρ : Equiv.Perm (Fin n) := Fin.revPerm
  have hgood : Avoids ρ := by
    rintro ⟨i,j,_,_,hij,_,_,hi,_,_⟩
    exact (not_lt_of_ge (Fin.rev_strictAnti hij).le) hi
  let e : {π : Equiv.Perm (Fin n) // Avoids π ∧ markedValues π=∅} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨ρ,hgood,(eqq ρ).mpr rfl⟩
      left_inv := fun π => Subtype.ext ((eqq π.val).mp π.property.2).symm
      right_inv := fun _ => rfl }
  simpa using Nat.card_congr e

abbrev MarkClass {n : ℕ} (S : Finset (Fin n)) :=
  {π : Equiv.Perm (Fin n) // Avoids π ∧ markedValues π=S}

abbrev LeadingLargest {n : ℕ} (S : Finset (Fin n)) :=
  {ρ : Equiv.Perm (Fin (n+1)) // Avoids ρ ∧ markedValues ρ=S.map Fin.castSuccEmb ∧
    ρ 0=Fin.last n}

/-- The first term in the deletion recurrence preserves the exact set of marked
labels. Both sides count actual permutations. -/
noncomputable def frontMaxEquiv {n : ℕ} (S : Finset (Fin n)) :
    MarkClass S ≃ LeadingLargest S := by
  let f : MarkClass S → LeadingLargest S := fun π =>
    ⟨frontMax π.val,(frontMax_avoids π.val).mpr π.property.1,
      by rw [markedValues_frontMax,π.property.2],rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (frontMax_injective n (congrArg Subtype.val he))
  · intro ρ
    obtain ⟨π,hπ,_⟩ := exists_unique_frontMax ρ.val ρ.property.2.2
    have ha : Avoids π := (frontMax_avoids π).mp (hπ ▸ ρ.property.1)
    have hm : (markedValues π).map Fin.castSuccEmb = S.map Fin.castSuccEmb := by
      rw [←markedValues_frontMax,hπ,ρ.property.2.1]
    refine ⟨⟨π,ha,?_⟩,Subtype.ext hπ⟩
    exact Finset.map_injective Fin.castSuccEmb hm

theorem leading_largest_count {n : ℕ} (S : Finset (Fin n)) :
    Nat.card (LeadingLargest S)=Nat.card (MarkClass S) := (Nat.card_congr (frontMaxEquiv S)).symm

#print axioms question_445425
#print axioms dyadic_eq_callan_row
#print axioms source_dyadic_count
#print axioms permutation_form_of_question
#print axioms empty_marked_count
#print axioms leading_largest_count

end PoweredCatalanDyadic
