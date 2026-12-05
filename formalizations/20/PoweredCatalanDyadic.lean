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

/-- Insert the specified value at the specified place and relabel the other
positions and values in increasing order. -/
def insertCard {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) where
  toFun := p.insertNth v (fun i => v.succAbove (π i))
  invFun := v.insertNth p (fun i => p.succAbove (π.symm i))
  left_inv i := by
    by_cases hi : i=p
    · subst i
      simp
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      simp
  right_inv i := by
    by_cases hi : i=v
    · subst i
      simp
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      simp

@[simp] theorem insertCard_at {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
    insertCard p v π p=v := by simp [insertCard]

@[simp] theorem insertCard_other {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    insertCard p v π (p.succAbove j)=v.succAbove (π j) := by simp [insertCard]

theorem insertCard_order {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    insertCard p v π (p.succAbove i) < insertCard p v π (p.succAbove j) ↔ π i < π j := by
  simp [Fin.succAbove_lt_succAbove_iff]

theorem insertCard_injective {n : ℕ} (p v : Fin (n+1)) :
    Function.Injective (insertCard p v) := by
  intro π σ he
  apply Equiv.ext
  intro j
  have hh := congrArg (fun g : Equiv.Perm (Fin (n+1)) => g (p.succAbove j)) he
  simpa using hh

theorem exists_unique_delete {n : ℕ} (p : Fin (n+1)) (ρ : Equiv.Perm (Fin (n+1))) :
    ∃! π : Equiv.Perm (Fin n), insertCard p (ρ p) π=ρ := by
  classical
  let v := ρ p
  have other (j : Fin n) : ρ (p.succAbove j) ≠ v :=
    fun he => Fin.succAbove_ne p j (ρ.injective he)
  let lower (j : Fin n) := (Fin.exists_succAbove_eq (other j)).choose
  have lift (j : Fin n) : v.succAbove (lower j)=ρ (p.succAbove j) :=
    (Fin.exists_succAbove_eq (other j)).choose_spec
  have hinj : Function.Injective lower := by
    intro i j he
    have hs := congrArg v.succAbove he
    rw [lift,lift] at hs
    exact p.succAbove_right_injective (ρ.injective hs)
  let π := Equiv.ofBijective lower (Finite.injective_iff_bijective.mp hinj)
  have hex : insertCard p v π=ρ := by
    apply Equiv.ext
    intro i
    by_cases hi : i=p
    · subst i
      exact insertCard_at p v π
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      rw [insertCard_other]
      exact lift j
  exact ⟨π,hex,fun σ hσ => insertCard_injective p v (hσ.trans hex.symm)⟩

/-- Witnesses record the old four chosen positions as well as the adjacency
between the two middle positions. -/
def Witness {n : ℕ} (π : Equiv.Perm (Fin n)) (i j k l : Fin n) : Prop :=
  i<j ∧ k.val=j.val+1 ∧ k<l ∧ π i<π j ∧ π j<π k ∧ π k<π l

theorem adjacent_before_skipping {n : ℕ} {p : Fin (n+1)} {j k : Fin n}
    (h : (p.succAbove k).val=(p.succAbove j).val+1) : k.val=j.val+1 := by
  have hjk : j<k := Fin.succAbove_lt_succAbove_iff.mp (show
    (p.succAbove j).val < (p.succAbove k).val by omega)
  change j.val<k.val at hjk
  by_cases hj : j.castSucc < p <;> by_cases hk : k.castSucc < p <;>
    simp only [Fin.succAbove,hj,hk,if_true,if_false,Fin.val_castSucc,Fin.val_succ] at h
  all_goals simp only [Fin.lt_def,Fin.val_castSucc] at hj hk
  all_goals omega

theorem projected_witness {n : ℕ} {p v : Fin (n+1)} {π : Equiv.Perm (Fin n)}
    {i j k l : Fin n} (hw : Witness (insertCard p v π) (p.succAbove i) (p.succAbove j)
        (p.succAbove k) (p.succAbove l)) : Witness π i j k l := by
  obtain ⟨hij,hjk,hkl,hi,hj,hk⟩ := hw
  exact ⟨Fin.succAbove_lt_succAbove_iff.mp hij,adjacent_before_skipping hjk,
    Fin.succAbove_lt_succAbove_iff.mp hkl,(insertCard_order p v π i j).mp hi,
    (insertCard_order p v π j k).mp hj,(insertCard_order p v π k l).mp hk⟩

theorem insertion_witness_meets_card {n : ℕ} {π : Equiv.Perm (Fin n)} (ha : Avoids π)
    (p v : Fin (n+1)) {i j k l : Fin (n+1)} (hw : Witness (insertCard p v π) i j k l) :
    i=p ∨ j=p ∨ k=p ∨ l=p := by
  by_contra! hs
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hs.1
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hs.2.1
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hs.2.2.1
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hs.2.2.2
  exact ha ⟨i,j,k,l,projected_witness hw⟩

theorem avoids_insertCard_iff {n : ℕ} {π : Equiv.Perm (Fin n)} (ha : Avoids π)
    (p v : Fin (n+1)) :
    Avoids (insertCard p v π) ↔
      ∀ i j k l, (i=p ∨ j=p ∨ k=p ∨ l=p) → ¬ Witness (insertCard p v π) i j k l := by
  constructor
  · intro h i j k l _ hw
    exact h ⟨i,j,k,l,hw⟩
  · rintro h ⟨i,j,k,l,hw⟩
    exact h i j k l (insertion_witness_meets_card ha p v hw) hw

/-- Sufficient conditions for the marked-card insertion in the first case of
the recurrence. A larger card is still present later. A predecessor, when
present, descends to the new card. If the new card starts an ascent, that
ascent cannot be the middle of a forbidden quartet. -/
theorem avoids_marked_insertion {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (p v : Fin (n+1))
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (later : ∃ z, p < z ∧ v < insertCard p v π z)
    (before : ∀ j : Fin (n+1), j.val+1=p.val → v < insertCard p v π j)
    (after : p=0 ∨ ∀ k : Fin (n+1), k.val=p.val+1 →
      v < insertCard p v π k → RightMaximum (insertCard p v π) k) :
    Avoids (insertCard p v π) := by
  rintro ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
  have hjk' : j<k := by change j.val<k.val; omega
  have hw : Witness (insertCard p v π) i j k l := ⟨hij,hjk,hkl,hi,hj,hk⟩
  rcases insertion_witness_meets_card ha p v hw with rfl | rfl | rfl | rfl
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hij.ne.symm
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (lt_trans hij hjk').ne.symm
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (lt_trans (lt_trans hij hjk') hkl).ne.symm
    have hu := high j (by simpa using hi)
    have hm := unmarked_ascent_ends_at_maximum ha (adjacent_before_skipping hjk)
      ((insertCard_order _ _ _ _ _).mp hj) hu
    exact (not_lt_of_ge (hm l (Fin.succAbove_lt_succAbove_iff.mp hkl)))
      ((insertCard_order _ _ _ _ _).mp hk)
  · rcases after with h0 | ht
    · exact Fin.not_lt_zero i (h0 ▸ hij)
    · exact not_lt_of_ge (ht k hjk (by simpa using hj) l hkl) hk
  · exact not_lt_of_ge (before j hjk.symm).le (by simpa using hj)
  · obtain ⟨z,hz,hvz⟩ := later
    have hw' : Witness (insertCard l v π) i j k z :=
      ⟨hij,hjk,lt_trans hkl hz,hi,hj,lt_trans hk (by simpa using hvz)⟩
    rcases insertion_witness_meets_card ha l v hw' with h | h | h | h
    · exact (lt_trans (lt_trans hij hjk') hkl).ne h
    · exact (lt_trans hjk' hkl).ne h
    · exact hkl.ne h
    · exact hz.ne' h

theorem old_larger_later {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (later : ∃ z, p < z ∧ v < insertCard p v π z) (j : Fin n) :
    (∃ l, p.succAbove j < l ∧ insertCard p v π (p.succAbove j) < insertCard p v π l) ↔
      ∃ l, j<l ∧ π j<π l := by
  constructor
  · rintro ⟨l,hl,hv⟩
    have aux (t : Fin (n+1)) (ht : t≠p) (hjt : p.succAbove j<t)
        (hπ : insertCard p v π (p.succAbove j) < insertCard p v π t) :
        ∃ t, j<t ∧ π j<π t := by
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ht
      exact ⟨k,Fin.succAbove_lt_succAbove_iff.mp hjt,(insertCard_order p v π j k).mp hπ⟩
    by_cases hp : l=p
    · subst l
      obtain ⟨z,hz,hvz⟩ := later
      exact aux z hz.ne' (lt_trans hl hz) (lt_trans hv (by simpa using hvz))
    · exact aux l hp hl hv
  · rintro ⟨l,hl,hv⟩
    exact ⟨p.succAbove l,Fin.succAbove_lt_succAbove_iff.mpr hl,(insertCard_order p v π j l).mpr hv⟩

theorem adjacency_across_gap {n : ℕ} (p : Fin (n+1)) {i j : Fin n}
    (hij : i.val+1=j.val) :
    (p.succAbove i).val+1=(p.succAbove j).val ∨
      ((p.succAbove i).val+1=p.val ∧ p.val+1=(p.succAbove j).val) := by
  by_cases hi : i.castSucc<p <;> by_cases hj : j.castSucc<p <;>
    simp only [Fin.succAbove,hi,hj,if_true,if_false,Fin.val_castSucc,Fin.val_succ]
  all_goals simp only [Fin.lt_def,Fin.val_castSucc] at hi hj
  all_goals omega

theorem runStart_off_gap {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (j : Fin n) (hgap : p.val+1≠(p.succAbove j).val) :
    RunStart (insertCard p v π) (p.succAbove j) ↔ RunStart π j := by
  constructor
  · intro h i hij
    rcases adjacency_across_gap p hij with hh | hh
    · exact (insertCard_order p v π j i).mp (h _ hh)
    · exact False.elim (hgap hh.2)
  · intro h k hkj
    have hne : k≠p := fun he => hgap (he ▸ hkj)
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hne
    exact (insertCard_order p v π j i).mpr (h i (adjacent_before_skipping hkj.symm).symm)

theorem marked_off_gap {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (later : ∃ z, p < z ∧ v < insertCard p v π z) (j : Fin n)
    (hgap : p.val+1≠(p.succAbove j).val) :
    Marked (insertCard p v π) (p.succAbove j) ↔ Marked π j :=
  and_congr (runStart_off_gap π p v j hgap) (old_larger_later π p v later j)

theorem across_deleted_position {n : ℕ} (p : Fin (n+1)) {i j : Fin n}
    (hi : (p.succAbove i).val+1=p.val) (hj : p.val+1=(p.succAbove j).val) :
    i.val+1=j.val := by
  by_cases hl : i.castSucc<p <;> by_cases hr : j.castSucc<p <;>
    simp only [Fin.succAbove,hl,hr,if_true,if_false,Fin.val_castSucc,Fin.val_succ] at hi hj
  all_goals simp only [Fin.lt_def,Fin.val_castSucc] at hl hr
  all_goals omega

theorem high_successor_is_maximum {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (p v : Fin (n+1)) (hp : p≠0)
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (before : ∀ j : Fin (n+1), j.val+1=p.val → v < insertCard p v π j)
    (j : Fin n) (gap : p.val+1=(p.succAbove j).val) (big : v < v.succAbove (π j)) :
    RightMaximum π j := by
  have hpos : 0<p.val := Fin.pos_iff_ne_zero.mpr hp
  let q : Fin (n+1) := ⟨p.val-1,by have := p.isLt; omega⟩
  have hq : q.val+1=p.val := by dsimp [q]; omega
  have hne : q≠p := by intro h; have := congrArg Fin.val h; omega
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hne
  have hb : (p.succAbove i).val+1=p.val := hi ▸ hq
  have hu := high i (by simpa using before (p.succAbove i) hb)
  exact adjacent_unmarked_end_at_maximum ha (across_deleted_position p hb gap).symm hu (high j big)

/-- Inserting a new marked value after a higher value preserves the marks of
all existing labels if the higher labels were all unmarked. At the front
the old first value must be below the inserted value. -/
theorem marked_existing_after_insertion {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (p v : Fin (n+1))
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (later : ∃ z, p < z ∧ v < insertCard p v π z)
    (before : ∀ j : Fin (n+1), j.val+1=p.val → v < insertCard p v π j)
    (front : p=0 → ∀ j : Fin n, (p.succAbove j).val=1 → v.succAbove (π j)<v)
    (j : Fin n) : Marked (insertCard p v π) (p.succAbove j) ↔ Marked π j := by
  by_cases gap : p.val+1=(p.succAbove j).val
  · rcases lt_or_gt_of_ne (Fin.succAbove_ne v (π j)) with low | big
    · have new_start : RunStart (insertCard p v π) (p.succAbove j) := by
        intro x hx
        have he : x=p := Fin.ext (by omega)
        simpa [he] using low
      have old_start : RunStart π j := by
        intro i hi
        rcases adjacency_across_gap p hi with direct | via
        · have he : p.succAbove i=p := Fin.ext (by omega)
          exact False.elim (Fin.succAbove_ne p i he)
        · exact (insertCard_order p v π j i).mp (lt_trans (by simpa using low)
            (before _ via.1))
      exact and_congr (iff_of_true new_start old_start) (old_larger_later π p v later j)
    · have hp : p≠0 := by
        intro h
        exact big.not_gt (front h j (by simpa [h] using gap.symm))
      have hm := high_successor_is_maximum π ha p v hp high before j gap big
      constructor
      · rintro ⟨_,hn⟩
        obtain ⟨l,hl,hπ⟩ := (old_larger_later π p v later j).mp hn
        exact False.elim ((not_lt_of_ge (hm l hl)) hπ)
      · exact fun h => False.elim ((high j big) h)
  · exact marked_off_gap π p v later j gap

theorem inserted_is_marked {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (later : ∃ z, p < z ∧ v < insertCard p v π z)
    (before : ∀ j : Fin (n+1), j.val+1=p.val → v < insertCard p v π j) :
    Marked (insertCard p v π) p := by
  constructor
  · intro j hj
    simpa using before j hj
  · simpa using later

theorem ordinary_gap_insertion {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (p v : Fin (n+1))
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (later : ∃ z, p < z ∧ v < insertCard p v π z)
    (before : ∀ j : Fin (n+1), j.val+1=p.val → v < insertCard p v π j)
    (front : p=0 → ∀ j : Fin n, (p.succAbove j).val=1 → v.succAbove (π j)<v) :
    Avoids (insertCard p v π) ∧
      markedValues (insertCard p v π)=insert v ((markedValues π).map v.succAboveEmb) := by
  constructor
  · apply avoids_marked_insertion π ha p v high later before
    by_cases hp : p=0
    · exact Or.inl hp
    · right
      intro k hk hv
      have hne : k≠p := by intro h; have := congrArg Fin.val h; omega
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hne
      have hm := high_successor_is_maximum π ha p v hp high before j hk.symm (by simpa using hv)
      intro l hl
      by_contra! hb
      obtain ⟨u,hu,hπ⟩ := (old_larger_later π p v later j).mp ⟨l,hl,hb⟩
      exact (not_lt_of_ge (hm u hu)) hπ
  · ext y
    by_cases hy : y=v
    · subst y
      have hinv : (insertCard p v π).symm v=p := (insertCard p v π).injective (by simp)
      simp [hinv,inserted_is_marked π p v later before]
    · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hy
      have hinv : (insertCard p v π).symm (v.succAbove u)=p.succAbove (π.symm u) :=
        (insertCard p v π).injective (by simp)
      simp [hinv,hy,Finset.mem_map,marked_existing_after_insertion π ha p v high later before front]

/-- Start of the word or the gap immediately following a high card other
than the last high card in positional order. -/
def gaps {n : ℕ} (H : Finset (Fin n)) (hn : H.Nonempty) : Finset (Fin (n+1)) :=
  insert 0 ((H.erase (H.max' hn)).map (Fin.succEmb n))

theorem gap_count {n : ℕ} (H : Finset (Fin n)) (hn : H.Nonempty) : (gaps H hn).card=H.card := by
  have hz : (0 : Fin (n+1)) ∉ (H.erase (H.max' hn)).map (Fin.succEmb n) := by
    simp [Finset.mem_map]
  rw [gaps,Finset.card_insert_of_notMem hz,Finset.card_map,
    Finset.card_erase_of_mem (H.max'_mem hn)]
  have := Finset.card_pos.mpr hn
  omega

def highSites {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) : Finset (Fin n) :=
  Finset.univ.filter fun j => v < v.succAbove (π j)

theorem gap_cases {n : ℕ} {H : Finset (Fin n)} {hn : H.Nonempty} {p : Fin (n+1)}
    (hp : p∈gaps H hn) : p=0 ∨ ∃ i∈H, p=i.succ ∧ ∃ j∈H, i<j := by
  rw [gaps,Finset.mem_insert,Finset.mem_map] at hp
  rcases hp with h | ⟨i,hi,rfl⟩
  · exact Or.inl h
  · have hh := Finset.mem_erase.mp hi
    exact Or.inr ⟨i,hh.2,rfl,H.max' hn,H.max'_mem hn,lt_of_le_of_ne (H.le_max' i hh.2) hh.1⟩

theorem insertCard_decodes {n : ℕ} {p q v : Fin (n+1)} {π σ : Equiv.Perm (Fin n)}
    (he : insertCard p v π=insertCard q v σ) : p=q ∧ π=σ := by
  have hval : insertCard p v π p = insertCard p v π q := by
    calc
      _ = v := insertCard_at p v π
      _ = insertCard q v σ q := (insertCard_at q v σ).symm
      _ = _ := by rw [he]
  have hp := (insertCard p v π).injective hval
  subst q
  exact ⟨rfl,insertCard_injective p v he⟩

theorem insertion_from_gap {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (v : Fin (n+1)) (hn : (highSites π v).Nonempty)
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (first_low : ∀ j : Fin n, j.val=0 → v.succAbove (π j)<v)
    (p : Fin (n+1)) (hp : p∈gaps (highSites π v) hn) :
    Avoids (insertCard p v π) ∧
      markedValues (insertCard p v π)=insert v ((markedValues π).map v.succAboveEmb) := by
  apply ordinary_gap_insertion π ha p v high
  · rcases gap_cases hp with rfl | ⟨i,_,rfl,j,hj,hij⟩
    · obtain ⟨j,hj⟩ := hn
      refine ⟨(0 : Fin (n+1)).succAbove j,by simp,?_⟩
      rw [insertCard_other]
      exact (Finset.mem_filter.mp hj).2
    · refine ⟨i.succ.succAbove j,?_,?_⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val+1 ≤ j.val; exact hij)]
        exact Fin.succ_lt_succ_iff.mpr hij
      · simpa [highSites] using hj
  · rcases gap_cases hp with rfl | ⟨i,hi,rfl,_⟩
    · intro j hj
      simp at hj
    · intro j hj
      have hj' : j=i.castSucc := Fin.ext (by simp at hj ⊢; omega)
      have hplace : i.succ.succAbove i=i.castSucc := Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
      rw [hj',← hplace,insertCard_other]
      exact (Finset.mem_filter.mp hi).2
  · intro hz j hj
    subst p
    exact first_low j (by simpa using hj)

theorem highSite_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) (j : Fin n) :
    j∈highSites π v ↔ v.val≤(π j).val := by
  simp only [highSites,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : (π j).castSucc<v
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    change (π j).val<v.val at h
    change v.val<(π j).val ↔ _
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change ¬ (π j).val<v.val at h
    change v.val<(π j).val+1 ↔ _
    omega

theorem count_high_sites {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) :
    (highSites π v).card=n-v.val := by
  let up (k : Fin (n-v.val)) : Fin n := ⟨v.val+k.val,by have := k.isLt; omega⟩
  let e : {i : Fin n // i∈highSites π v} ≃ Fin (n-v.val) :=
    { toFun := fun i => ⟨(π i.val).val-v.val,by
        have hh := (highSite_iff π v i.val).mp i.property
        have := (π i.val).isLt
        omega⟩
      invFun := fun k => ⟨π.symm (up k),by rw [highSite_iff,π.apply_symm_apply]; exact Nat.le_add_right _ _⟩
      left_inv := fun i => by
        apply Subtype.ext
        apply π.injective
        rw [π.apply_symm_apply]
        apply Fin.ext
        change v.val+((π i.val).val-v.val)=(π i.val).val
        have := (highSite_iff π v i.val).mp i.property
        omega
      right_inv := fun k => by
        apply Fin.ext
        change (π (π.symm (up k))).val-v.val=k.val
        rw [π.apply_symm_apply]
        dsimp [up]
        omega }
  simpa using Fintype.card_congr e

/-- For each avoider starting below the new mark there are exactly n−v
different permitted choices in the first construction. -/
theorem first_family_choices {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (v : Fin (n+1)) (hn : (highSites π v).Nonempty)
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (first_low : ∀ j : Fin n, j.val=0 → v.succAbove (π j)<v) :
    n-v.val ≤ Nat.card (MarkClass (insert v ((markedValues π).map v.succAboveEmb))) := by
  let G := gaps (highSites π v) hn
  let f (p : G) : MarkClass (insert v ((markedValues π).map v.succAboveEmb)) :=
    ⟨insertCard p.val v π,insertion_from_gap π ha v hn high first_low p.val p.property⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (insertCard_decodes (congrArg Subtype.val he)).1
  have hc : Nat.card G=n-v.val := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe, gap_count, count_high_sites]
  exact hc ▸ Nat.card_le_card_of_injective f hf

theorem prepend_avoids_of_high_ascents {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (v : Fin (n+1))
    (hhigh : ∀ j k : Fin n, v < v.succAbove (π j) → k.val=j.val+1 → π j<π k → RightMaximum π k) :
    Avoids (insertCard 0 v π) := by
  rintro ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
  have hjk' : j<k := by change j.val<k.val; omega
  have hw : Witness (insertCard 0 v π) i j k l := ⟨hij,hjk,hkl,hi,hj,hk⟩
  have hj0 : j≠0 := fun h => Fin.not_lt_zero _ (h ▸ hij)
  have hk0 : k≠0 := fun h => Fin.not_lt_zero _ (h ▸ hjk')
  have hl0 : l≠0 := fun h => Fin.not_lt_zero _ (h ▸ hkl)
  rcases insertion_witness_meets_card ha 0 v hw with rfl | h | h | h
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj0
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hk0
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hl0
    have hm := hhigh j k (by simpa only [insertCard_at,insertCard_other] using hi)
      (adjacent_before_skipping hjk) ((insertCard_order 0 v π j k).mp hj)
    exact (not_lt_of_ge (hm l (Fin.succAbove_lt_succAbove_iff.mp hkl))) ((insertCard_order _ _ _ _ _).mp hk)
  · exact hj0 h
  · exact hk0 h
  · exact hl0 h

theorem prepend_high_avoids {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (v : Fin (n+1)) (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j) :
    Avoids (insertCard 0 v π) :=
  prepend_avoids_of_high_ascents π ha v
    (fun j _ hj hjk hπ => unmarked_ascent_ends_at_maximum ha hjk hπ (high j hj))

theorem prepend_larger_later {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) (j : Fin n) :
    (∃ l, j.succ < l ∧ insertCard 0 v π j.succ < insertCard 0 v π l) ↔
      ∃ l, j<l ∧ π j<π l := by
  constructor
  · rintro ⟨l,hl,hπ⟩
    have hne : l≠0 := fun h => Fin.not_lt_zero _ (h ▸ hl)
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
    exact ⟨k,Fin.succ_lt_succ_iff.mp hl,(insertCard_order 0 v π j k).mp (by simpa using hπ)⟩
  · rintro ⟨k,hk,hπ⟩
    exact ⟨k.succ,Fin.succ_lt_succ_iff.mpr hk,by simpa using (insertCard_order 0 v π j k).mpr hπ⟩

theorem marked_after_prepending_high {n : ℕ} (π : Equiv.Perm (Fin n))
    (v : Fin (n+1)) (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (j : Fin n) :
    Marked (insertCard 0 v π) j.succ ↔ Marked π j := by
  by_cases first : j.val=0
  · have old_start : RunStart π j := by intro i hi; omega
    constructor
    · rintro ⟨_,hw⟩
      exact ⟨old_start,(prepend_larger_later π v j).mp hw⟩
    · intro h
      have hlow : v.succAbove (π j)<v := by
        apply lt_of_le_of_ne (le_of_not_gt (fun hgt => high j hgt h)) (Fin.succAbove_ne _ _)
      refine ⟨?_,(prepend_larger_later π v j).mpr h.2⟩
      intro i hi
      have hi0 : i=0 := by
        apply Fin.ext
        change i.val=0
        change i.val+1=j.val+1 at hi
        omega
      rw [hi0,insertCard_at]
      rw [show insertCard 0 v π j.succ=v.succAbove (π j) by simpa using insertCard_other (0:Fin (n+1)) v π j]
      exact hlow
  · have hg : (0:Fin (n+1)).val+1≠((0:Fin (n+1)).succAbove j).val := by simp [first]
    have hstart := runStart_off_gap π 0 v j hg
    exact and_congr (by simpa using hstart) (prepend_larger_later π v j)

@[simp] theorem prepend_at_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) (j : Fin n) :
    insertCard 0 v π j.succ = v.succAbove (π j) := by
  simpa using insertCard_other (0:Fin (n+1)) v π j

theorem prepend_rightMaximum {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) (j : Fin n)
    (hm : RightMaximum π j) : RightMaximum (insertCard 0 v π) j.succ := by
  intro l hl
  by_contra! hh
  obtain ⟨k,hk,hv⟩ := (prepend_larger_later π v j).mp ⟨l,hl,hh⟩
  exact (not_lt_of_ge (hm k hk)) hv

theorem threshold_above_gap {n : ℕ} (v : Fin (n+1)) (j : Fin n) :
    v < v.succAbove j ↔ v.val≤j.val := by
  by_cases hj : j.castSucc < v
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    change j.val < v.val at hj
    change v.val < j.val ↔ v.val ≤ j.val
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hj)]
    change ¬ j.val < v.val at hj
    change v.val < j.val+1 ↔ v.val ≤ j.val
    omega

theorem threshold_preserved {n : ℕ} (v : Fin (n+2)) (x : Fin (n+1))
    (hx : v.val≤x.val) (t : Fin n) :
    v.val≤(x.succAbove t).val ↔ v.val≤t.val := by
  by_cases h : t.castSucc < x
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change ¬ t.val<x.val at h
    change v.val≤t.val+1 ↔ v.val≤t.val
    omega

/-- In the exceptional case the input begins with its largest card. It is
uniquely of the form frontMax τ. Replace that largest first value by the
chosen high value x, preserve the relative order of the suffix, and prepend v. -/
def highPrefix {n : ℕ} (v : Fin (n+2)) (x : Fin (n+1)) (τ : Equiv.Perm (Fin n)) :=
  insertCard 0 v (insertCard 0 x τ)

theorem highPrefix_avoids {n : ℕ} (τ : Equiv.Perm (Fin n)) (ha : Avoids τ)
    (v : Fin (n+2)) (x : Fin (n+1)) (hx : v.val≤x.val)
    (high : ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i) :
    Avoids (highPrefix v x τ) := by
  have highx (i : Fin n) (hi : x < x.succAbove (τ i)) : ¬ Marked τ i :=
    high i (le_trans hx ((threshold_above_gap x _).mp hi))
  apply prepend_avoids_of_high_ascents _ (prepend_high_avoids τ ha x highx) v
  intro j k hj hjk hπ
  have hjk' : j<k := by change j.val<k.val; omega
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x:=k)
    (fun hz => Fin.not_lt_zero _ (hz ▸ hjk'))
  apply prepend_rightMaximum
  by_cases h0 : j=0
  · subst j
    have hfirst : k.val=0 := by change k.val+1=0+1 at hjk; omega
    apply unmarked_start (by intro i hi; omega)
    exact highx k (by simpa using hπ)
  · obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h0
    have hu : ¬ Marked τ i := by
      apply high i
      apply (threshold_preserved v x hx (τ i)).mp
      exact (threshold_above_gap v _).mp (by simpa using hj)
    apply unmarked_ascent_ends_at_maximum ha _ _ hu
    · change k.val+1=(i.val+1)+1 at hjk
      omega
    · simpa [Fin.succAbove_lt_succAbove_iff] using hπ

theorem highPrefix_marked {n : ℕ} (τ : Equiv.Perm (Fin n))
    (v : Fin (n+2)) (x : Fin (n+1)) (hx : v.val≤x.val)
    (high : ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i) :
    Marked (highPrefix v x τ) 0 ∧ ¬ Marked (highPrefix v x τ) (0 : Fin (n+1)).succ ∧
    ∀ i : Fin n, Marked (highPrefix v x τ) i.succ.succ ↔ Marked τ i := by
  have hval : v<v.succAbove x := (threshold_above_gap v x).mpr hx
  constructor
  · refine ⟨(by intro i hi; simp at hi),(0:Fin (n+1)).succ,Fin.succ_pos _,?_⟩
    change insertCard 0 v (insertCard 0 x τ) 0 <
      insertCard 0 v (insertCard 0 x τ) (0 : Fin (n+1)).succ
    rw [insertCard_at,prepend_at_succ,insertCard_at]
    exact hval
  constructor
  · rintro ⟨hs,_⟩
    have h := hs 0 rfl
    simp [highPrefix] at h
    exact hval.not_gt h
  · intro i
    have highx (j : Fin n) (hj : x < x.succAbove (τ j)) : ¬ Marked τ j :=
      high j (le_trans hx ((threshold_above_gap x _).mp hj))
    have hg : (0:Fin (n+2)).val+1≠((0:Fin (n+2)).succAbove i.succ).val := by simp
    have hrun := runStart_off_gap (insertCard 0 x τ) 0 v i.succ hg
    exact (and_congr (by simpa [highPrefix] using hrun) (prepend_larger_later (insertCard 0 x τ) v i.succ)).trans
      (marked_after_prepending_high τ x highx i)

theorem highPrefix_decodes {n : ℕ} {v : Fin (n+2)} {x y : Fin (n+1)}
    {τ σ : Equiv.Perm (Fin n)} (h : highPrefix v x τ=highPrefix v y σ) :
    x=y ∧ τ=σ := by
  have hinner := insertCard_injective 0 v h
  have hxy := congrArg (fun π : Equiv.Perm (Fin (n+1)) => π 0) hinner
  simp only [insertCard_at] at hxy
  subst y
  exact ⟨rfl,insertCard_injective 0 x hinner⟩

theorem highPrefix_markedValues {n : ℕ} (τ : Equiv.Perm (Fin n))
    (v : Fin (n+2)) (x : Fin (n+1)) (hx : v.val≤x.val)
    (high : ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i) :
    markedValues (highPrefix v x τ) =
      insert v ((markedValues τ).map (x.succAboveEmb.trans v.succAboveEmb)) := by
  have hm := highPrefix_marked τ v x hx high
  let ρ := highPrefix v x τ
  have first : ρ 0=v := insertCard_at _ _ _
  have initial : v∈markedValues ρ := by
    have h0 : ρ.symm v=0 := ρ.injective ((ρ.apply_symm_apply v).trans first.symm)
    rw [mem_markedValues,h0]
    exact hm.1
  have later (i : Fin n) : ρ i.succ.succ = v.succAbove (x.succAbove (τ i)) := by
    change insertCard 0 v (insertCard 0 x τ) i.succ.succ=_
    rw [prepend_at_succ,prepend_at_succ]
  ext w
  rw [Finset.mem_insert,Finset.mem_map]
  constructor
  · intro hw
    obtain ⟨j,rfl⟩ := ρ.surjective w
    have hj : Marked ρ j := by simpa [ρ] using (mem_markedValues ρ (ρ j)).mp hw
    cases j using Fin.cases with
    | zero => exact Or.inl first
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (hm.2.1 hj).elim
      | succ i =>
        refine Or.inr ⟨τ i,(mem_markedValues τ _).mpr ?_,(later i).symm⟩
        simpa using (hm.2.2 i).mp hj
  · rintro (rfl | ⟨u,hu,rfl⟩)
    · exact initial
    · let i := τ.symm u
      have hu' : τ i=u := τ.apply_symm_apply u
      have hv : (x.succAboveEmb.trans v.succAboveEmb) u=ρ i.succ.succ := by
        rw [later,hu']
        rfl
      rw [hv,mem_markedValues]
      simpa [ρ] using (hm.2.2 i).mpr ((mem_markedValues τ u).mp hu)

theorem highPrefix_target {n : ℕ} (τ : Equiv.Perm (Fin n))
    (v : Fin (n+2)) (x : Fin (n+1)) (hx : v.val≤x.val)
    (high : ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i) :
    markedValues (highPrefix v x τ)=insert v ((markedValues (frontMax τ)).map v.succAboveEmb) := by
  rw [highPrefix_markedValues τ v x hx high,markedValues_frontMax,Finset.map_map]
  congr 1
  have agree (u : Fin n) (hu : u∈markedValues τ) :
      (x.succAboveEmb.trans v.succAboveEmb) u =
        (Fin.castSuccEmb.trans v.succAboveEmb) u := by
    have hmark := (mem_markedValues τ u).mp hu
    have hlow : u.val < v.val := by
      by_contra! h
      exact high (τ.symm u) (by simpa using h) hmark
    change v.succAbove (x.succAbove u)=v.succAbove u.castSucc
    rw [Fin.succAbove_of_castSucc_lt _ _ (show u.val<x.val by omega)]
  ext w
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨u,hu,(agree u hu).symm⟩
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨u,hu,agree u hu⟩

/-- Each old permutation with the largest card first gives the same number
of distinct extensions as each old permutation starting below the new mark. -/
theorem second_family_choices {n : ℕ} (τ : Equiv.Perm (Fin n)) (ha : Avoids τ)
    (v : Fin (n+2)) (high : ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i) :
    n+1-v.val ≤ Nat.card (MarkClass (insert v ((markedValues (frontMax τ)).map v.succAboveEmb))) := by
  let H := highSites (Equiv.refl (Fin (n+1))) v
  have high_rank (x : H) : v.val≤x.val.val :=
    (highSite_iff (Equiv.refl _) v x.val).mp x.property
  let f (x : H) : MarkClass (insert v ((markedValues (frontMax τ)).map v.succAboveEmb)) :=
    ⟨highPrefix v x.val τ,highPrefix_avoids τ ha v x.val (high_rank x) high,
      highPrefix_target τ v x.val (high_rank x) high⟩
  have hinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (highPrefix_decodes (congrArg Subtype.val h)).1
  have hc : Nat.card H=n+1-v.val := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,count_high_sites]
  exact hc ▸ Nat.card_le_card_of_injective f hinj

theorem remove_initial_preserves_avoidance {n : ℕ} (π : Equiv.Perm (Fin n))
    (v : Fin (n+1)) (ha : Avoids (insertCard 0 v π)) : Avoids π := by
  rintro ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
  apply ha
  refine ⟨i.succ,j.succ,k.succ,l.succ,Fin.succ_lt_succ_iff.mpr hij,?_,
    Fin.succ_lt_succ_iff.mpr hkl,?_,?_,?_⟩
  · change k.val+1=j.val+1+1
    omega
  · simpa only [prepend_at_succ,Fin.succAbove_lt_succAbove_iff] using hi
  · simpa only [prepend_at_succ,Fin.succAbove_lt_succAbove_iff] using hj
  · simpa only [prepend_at_succ,Fin.succAbove_lt_succAbove_iff] using hk

theorem highPrefix_inverse {n : ℕ} (τ : Equiv.Perm (Fin n))
    (v : Fin (n+2)) (x : Fin (n+1)) (hx : v.val≤x.val)
    (ha : Avoids (highPrefix v x τ))
    (high : ∀ j, v < highPrefix v x τ j → ¬ Marked (highPrefix v x τ) j) :
    Avoids τ ∧ ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i := by
  constructor
  · exact remove_initial_preserves_avoidance τ x
      (remove_initial_preserves_avoidance (insertCard 0 x τ) v ha)
  · intro i hlarge hm
    let ρ := highPrefix v x τ
    have second : v < ρ (0 : Fin (n+1)).succ := by
      change v < insertCard 0 v (insertCard 0 x τ) (0 : Fin (n+1)).succ
      rw [prepend_at_succ,insertCard_at]
      exact (threshold_above_gap v x).mpr hx
    have ith : v < ρ i.succ.succ := by
      change v < insertCard 0 v (insertCard 0 x τ) i.succ.succ
      rw [prepend_at_succ,prepend_at_succ]
      exact (threshold_above_gap v _).mpr ((threshold_preserved v x hx _).mpr hlarge)
    have witness := (prepend_larger_later τ x i).mpr hm.2
    have later := (prepend_larger_later (insertCard 0 x τ) v i.succ).mpr witness
    by_cases first : i.val=0
    · have hm' : RightMaximum ρ i.succ.succ :=
        adjacent_unmarked_end_at_maximum ha (by change i.val+1+1=1+1; omega)
          (high _ second) (high _ ith)
      obtain ⟨l,hl,hπ⟩ := later
      exact (not_lt_of_ge (hm' _ hl)) hπ
    · have gap1 : (0:Fin (n+1)).val+1 ≠ ((0:Fin (n+1)).succAbove i).val := by simp [first]
      have middle : RunStart (insertCard 0 x τ) i.succ := by
        simpa using (runStart_off_gap τ 0 x i gap1).mpr hm.1
      have gap2 : (0:Fin (n+2)).val+1 ≠ ((0:Fin (n+2)).succAbove i.succ).val := by simp
      have hstart : RunStart ρ i.succ.succ := by
        simpa [ρ,highPrefix] using (runStart_off_gap (insertCard 0 x τ) 0 v i.succ gap2).mpr middle
      exact high _ ith ⟨hstart,later⟩

/-- Removing the marked value only joins its former neighbors. If the right
neighbor is high, a prior smaller value forces it to be a right maximum. -/
theorem deletion_safe_successor {n : ℕ} (ρ : Equiv.Perm (Fin n))
    (ha : Avoids ρ) (p : Fin n) (earlier : ∃ i<p, ρ i<ρ p) :
    ∀ j : Fin n, p.val+1=j.val → ρ p<ρ j → RightMaximum ρ j := by
  intro j hj hπ
  obtain ⟨i,hi,hl⟩ := earlier
  rcases (avoids_iff_extremal_ascents ρ).mp ha p j hj.symm hπ with left | right
  · exact ((not_lt_of_ge (left i hi)) hl).elim
  · exact right

theorem deletion_avoids {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (ha : Avoids (insertCard p v π)) (hm : Marked (insertCard p v π) p)
    (safe : ∀ j : Fin (n+1), p.val+1=j.val → v < insertCard p v π j →
      RightMaximum (insertCard p v π) j) : Avoids π := by
  rintro ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
  have hj' := (insertCard_order p v π j k).mpr hj
  have hk' := (insertCard_order p v π k l).mpr hk
  have hkl' : p.succAbove k < p.succAbove l := Fin.succAbove_lt_succAbove_iff.mpr hkl
  rcases adjacency_across_gap p hjk.symm with straight | split
  · apply ha
    exact ⟨_,_,_,_,Fin.succAbove_lt_succAbove_iff.mpr hij,straight.symm,hkl',
      (insertCard_order p v π i j).mpr hi,hj',hk'⟩
  · have hpre : v < insertCard p v π (p.succAbove j) := by simpa using hm.1 _ split.1
    exact (not_lt_of_ge (safe _ split.2 (lt_trans hpre hj') _ hkl')) hk'

theorem deletion_marks {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (hm : Marked (insertCard p v π) p)
    (safe : ∀ j : Fin (n+1), p.val+1=j.val → v < insertCard p v π j →
      RightMaximum (insertCard p v π) j) (j : Fin n) :
    Marked (insertCard p v π) (p.succAbove j) ↔ Marked π j := by
  have later : ∃ z, p<z ∧ v < insertCard p v π z := by simpa using hm.2
  by_cases gap : p.val+1=(p.succAbove j).val
  · rcases lt_or_gt_of_ne (Fin.succAbove_ne v (π j)) with low | high
    · have hs : RunStart (insertCard p v π) (p.succAbove j) := by
        intro i hi
        have he : i=p := Fin.ext (by omega)
        simpa [he] using low
      have ho : RunStart π j := by
        intro i hi
        rcases adjacency_across_gap p hi with hd | hpieces
        · exact ((Fin.succAbove_ne p i) (Fin.ext (by omega))).elim
        · apply (insertCard_order p v π j i).mp
          apply lt_trans (b:=v) (by simpa using low)
          simpa using hm.1 _ hpieces.1
      exact and_congr (iff_of_true hs ho) (old_larger_later π p v later j)
    · have hmaximum := safe _ gap (by simpa using high)
      have hnone : ¬ ∃ l, p.succAbove j < l ∧
          insertCard p v π (p.succAbove j) < insertCard p v π l := by
        rintro ⟨l,hl,hπ⟩
        exact (not_lt_of_ge (hmaximum l hl)) hπ
      constructor
      · exact fun h => (hnone h.2).elim
      · exact fun h => (hnone ((old_larger_later π p v later j).mpr h.2)).elim
  · exact marked_off_gap π p v later j gap

theorem marked_gap_index {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (hm : Marked (insertCard p v π) p) :
    ∃ hn : (highSites π v).Nonempty, p∈gaps (highSites π v) hn := by
  obtain ⟨z,hz,hπ⟩ := hm.2
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hz.ne'
  have hj : j∈highSites π v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hπ⟩
  let H := highSites π v
  have hn : H.Nonempty := ⟨j,hj⟩
  refine ⟨hn,?_⟩
  by_cases hp : p=0
  · rw [hp]
    exact Finset.mem_insert_self _ _
  · obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hp
    have he : i.succ.succAbove i=i.castSucc := Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
    have hi : i∈H := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hbefore := hm.1 i.castSucc rfl
      rw [← he,insertCard_other,insertCard_at] at hbefore
      exact hbefore
    have hlt : i<j := Fin.succAbove_lt_succAbove_iff.mp
      (show i.succ.succAbove i < i.succ.succAbove j by rw [he]; exact lt_trans Fin.castSucc_lt_succ hz)
    have hne : i≠H.max' hn := (lt_of_lt_of_le hlt (H.le_max' j hj)).ne
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i,Finset.mem_erase.mpr ⟨hne,hi⟩,rfl⟩)

/-- The first letter or the first letter after a removed initial mark is low
in the ordinary insertion case. This condition distinguishes its output
from the exceptional high-prefix construction. -/
def OrdinaryFront {n : ℕ} (ρ : Equiv.Perm (Fin (n+1))) (p v : Fin (n+1)) : Prop :=
  ρ 0<v ∨ p=0 ∧ ∀ j : Fin (n+1), j.val=1 → ρ j<v

theorem ordinary_deletion_safe {n : ℕ} (ρ : Equiv.Perm (Fin (n+1))) (p v : Fin (n+1))
    (hp : ρ p=v) (ha : Avoids ρ) (hf : OrdinaryFront ρ p v) :
    ∀ j : Fin (n+1), p.val+1=j.val → v < ρ j → RightMaximum ρ j := by
  intro j hj hbig
  rcases hf with low | ⟨rfl,first⟩
  · have hn : p≠0 := by intro he; rw [he] at hp; exact low.ne hp
    apply deletion_safe_successor ρ ha p ⟨0,Fin.pos_iff_ne_zero.mpr hn,by simpa [hp] using low⟩
    · exact hj
    · rwa [hp]
  · exact (hbig.not_gt (first j (by simpa using hj.symm))).elim

theorem markedValues_after_deletion {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (hm : Marked (insertCard p v π) p)
    (safe : ∀ j : Fin (n+1), p.val+1=j.val → v < insertCard p v π j →
      RightMaximum (insertCard p v π) j) :
    markedValues (insertCard p v π)=insert v ((markedValues π).map v.succAboveEmb) := by
  ext y
  by_cases hy : y=v
  · subst y
    have hinv : (insertCard p v π).symm v=p := (insertCard p v π).injective (by simp)
    simp [hinv,hm]
  · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hy
    have hinv : (insertCard p v π).symm (v.succAbove u)=p.succAbove (π.symm u) :=
      (insertCard p v π).injective (by simp)
    simp [hinv,hy,Finset.mem_map,deletion_marks π p v hm safe]

theorem ordinary_inverse {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (ha : Avoids (insertCard p v π)) (hm : Marked (insertCard p v π) p)
    (hf : OrdinaryFront (insertCard p v π) p v)
    (hh : ∀ j, v < insertCard p v π j → ¬ Marked (insertCard p v π) j) :
    Avoids π ∧
    (∀ j, v < v.succAbove (π j) → ¬ Marked π j) ∧
    (∀ j : Fin n, j.val=0 → v.succAbove (π j)<v) ∧
    (∃ hn : (highSites π v).Nonempty, p∈gaps (highSites π v) hn) ∧
      markedValues (insertCard p v π)=insert v ((markedValues π).map v.succAboveEmb) := by
  have safe := ordinary_deletion_safe (insertCard p v π) p v (insertCard_at _ _ _) ha hf
  refine ⟨deletion_avoids π p v ha hm safe,?_,?_,marked_gap_index π p v hm,
    markedValues_after_deletion π p v hm safe⟩
  · intro j hj hmark
    exact hh _ (by simpa using hj) ((deletion_marks π p v hm safe j).mpr hmark)
  · intro j hj
    rcases hf with low | ⟨rfl,first⟩
    · have hp : p≠0 := by intro he; subst p; simp at low
      have hpos := Fin.pos_iff_ne_zero.mpr hp
      have he : p.succAbove j=0 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (show j.val<p.val by omega)]
        exact Fin.ext hj
      rw [← he,insertCard_other] at low
      exact low
    · have hpos : ((0:Fin (n+1)).succAbove j).val=1 := by simp [hj]
      simpa using first _ hpos

theorem ordinary_front_of_insertion {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (low : ∀ j : Fin n, j.val=0 → v.succAbove (π j)<v) :
    OrdinaryFront (insertCard p v π) p v := by
  by_cases hp : p=0
  · subst p
    refine Or.inr ⟨rfl,?_⟩
    intro j hj
    have hn : j≠0 := by intro he; simp [he] at hj
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hn
    rw [prepend_at_succ]
    apply low
    change i.val+1=1 at hj
    omega
  · left
    have hn : 0<n := by
      have hpos := Fin.pos_iff_ne_zero.mpr hp
      have := p.isLt
      omega
    let zeroSite : Fin n := ⟨0,hn⟩
    have hpos : p.succAbove zeroSite=0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (show 0<p.val from Fin.pos_iff_ne_zero.mpr hp)]
      rfl
    rw [← hpos,insertCard_other]
    exact low zeroSite rfl

theorem ordinary_highPrefix_disjoint {n : ℕ} (π : Equiv.Perm (Fin (n+1)))
    (p v : Fin (n+2)) (x : Fin (n+1)) (τ : Equiv.Perm (Fin n))
    (low : ∀ j : Fin (n+1), j.val=0 → v.succAbove (π j)<v)
    (hx : v.val≤x.val) : insertCard p v π ≠ highPrefix v x τ := by
  intro he
  rcases ordinary_front_of_insertion π p v low with first | ⟨_,second⟩
  · rw [he] at first
    simp [highPrefix] at first
  · have h := second (0 : Fin (n+1)).succ rfl
    rw [he] at h
    change insertCard 0 v (insertCard 0 x τ) (0 : Fin (n+1)).succ < v at h
    rw [prepend_at_succ,insertCard_at] at h
    exact ((threshold_above_gap v x).mpr hx).not_gt h

#print axioms question_445425
#print axioms dyadic_eq_callan_row
#print axioms source_dyadic_count
#print axioms permutation_form_of_question
#print axioms empty_marked_count
#print axioms leading_largest_count
#print axioms ordinary_gap_insertion
#print axioms insertion_from_gap
#print axioms first_family_choices
#print axioms highPrefix_avoids
#print axioms highPrefix_decodes
#print axioms highPrefix_markedValues
#print axioms second_family_choices
#print axioms highPrefix_inverse
#print axioms deletion_avoids
#print axioms deletion_marks
#print axioms marked_gap_index
#print axioms ordinary_deletion_safe
#print axioms ordinary_inverse
#print axioms ordinary_highPrefix_disjoint

end PoweredCatalanDyadic
