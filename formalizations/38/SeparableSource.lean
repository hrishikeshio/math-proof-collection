import Mathlib

/-!
# The probability in Cowan's conjectures 11 and 12

Author: Hrishikesh Huilgolkar.

This file classifies the root cuts of the actual pattern-avoiding
permutations and constructs their least-cut expressions. It proves exact
equal weighting of the two root signs. The signed square-log estimates
remain hypotheses in the final limit theorem.
-/

open Filter
open scoped Topology

namespace SeparableSource

def WordAvoids {n : ℕ} {α : Type*} [LT α] (f : Fin n → α) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    ¬ (f k < f i ∧ f i < f l ∧ f l < f j) ∧
    ¬ (f j < f l ∧ f l < f i ∧ f i < f k)

def Separable {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop := WordAvoids π

def miss {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℤ) : Prop :=
  ∀ i, (π i : ℤ) - (i : ℤ) ≠ d

def WordCut {n : ℕ} {α : Type*} [LT α] (f : Fin n → α) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < n ∧ ∀ i j : Fin n, i.val < k → k ≤ j.val → f i < f j

/-- A proper direct cut separates low values from high values. -/
def DirectCut {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop := WordCut π

/-- A proper skew cut separates high values from low values. -/
def SkewCut {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  WordCut (fun i => OrderDual.toDual (π i))

def complement {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  π.trans Fin.revPerm

@[simp] theorem complement_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    complement π i = (π i).rev := rfl

@[simp] theorem complement_complement {n : ℕ} (π : Equiv.Perm (Fin n)) :
    complement (complement π) = π := by
  ext i
  simp

@[simp] theorem separable_complement {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Separable (complement π) ↔ Separable π := by
  unfold Separable WordAvoids
  simp only [complement_apply, Fin.rev_lt_rev]
  constructor
  · intro h i j k l hij hjk hkl
    obtain ⟨h₁, h₂⟩ := h i j k l hij hjk hkl
    exact ⟨fun hp => h₂ ⟨hp.2.2, hp.2.1, hp.1⟩, fun hp => h₁ ⟨hp.2.2, hp.2.1, hp.1⟩⟩
  · intro h i j k l hij hjk hkl
    obtain ⟨h₁, h₂⟩ := h i j k l hij hjk hkl
    exact ⟨fun hp => h₂ ⟨hp.2.2, hp.2.1, hp.1⟩, fun hp => h₁ ⟨hp.2.2, hp.2.1, hp.1⟩⟩

@[simp] theorem directCut_complement {n : ℕ} (π : Equiv.Perm (Fin n)) :
    DirectCut (complement π) ↔ SkewCut π := by
  simp only [DirectCut, SkewCut, WordCut, complement_apply, Fin.rev_lt_rev]
  rfl

@[simp] theorem skewCut_complement {n : ℕ} (π : Equiv.Perm (Fin n)) :
    SkewCut (complement π) ↔ DirectCut π := by
  simpa only [complement_complement] using (directCut_complement (complement π)).symm

theorem cuts_disjoint {n : ℕ} (π : Equiv.Perm (Fin n)) : DirectCut π → ¬ SkewCut π := by
  rintro ⟨k, hk₀, hkn, hk⟩ ⟨l, hl₀, hln, hl⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨n - 1, by omega⟩
  have hd := hk i j (by dsimp [i]; omega) (by dsimp [j]; omega)
  have hs := hl i j (by dsimp [i]; omega) (by dsimp [j]; omega)
  exact (lt_asymm hd) hs

/-- Value complement is a bijection between the two possible root classes. -/
def rootSignEquiv (n : ℕ) :
    {π : Equiv.Perm (Fin n) // Separable π ∧ DirectCut π} ≃
    {π : Equiv.Perm (Fin n) // Separable π ∧ SkewCut π} where
  toFun π := ⟨complement π.1, (separable_complement π.1).2 π.2.1,
    (skewCut_complement π.1).2 π.2.2⟩
  invFun π := ⟨complement π.1, (separable_complement π.1).2 π.2.1,
    (directCut_complement π.1).2 π.2.2⟩
  left_inv π := Subtype.ext (complement_complement π.1)
  right_inv π := Subtype.ext (complement_complement π.1)

theorem card_root_sign_eq (n : ℕ) :
    Nat.card {π : Equiv.Perm (Fin n) // Separable π ∧ DirectCut π} =
      Nat.card {π : Equiv.Perm (Fin n) // Separable π ∧ SkewCut π} :=
  Nat.card_congr (rootSignEquiv n)

private theorem wordAvoids_dual {n : ℕ} {α : Type*} [LT α] {f : Fin n → α}
    (h : WordAvoids f) : WordAvoids (fun i => OrderDual.toDual (f i)) := by
  intro i j k l hij hjk hkl
  obtain ⟨h₁, h₂⟩ := h i j k l hij hjk hkl
  exact ⟨fun hp => h₂ ⟨hp.2.2, hp.2.1, hp.1⟩, fun hp => h₁ ⟨hp.2.2, hp.2.1, hp.1⟩⟩

/-- A proper ascending cut of the word with the last entry removed forces
one of the two cuts in the full word. If the old cut fails, a high entry
before a low one would complete the pattern 3142 with the final entry. -/
private theorem extend_word_cut {n : ℕ} {α : Type*} [LinearOrder α]
    {f : Fin (n + 1) → α} (hf : Function.Injective f) (ha : WordAvoids f)
    (hc : WordCut (fun i : Fin n => f i.castSucc)) :
    WordCut f ∨ WordCut (fun i => OrderDual.toDual (f i)) := by
  classical
  obtain ⟨k, hk₀, hkn, hc⟩ := hc
  let last : Fin (n + 1) := Fin.last n
  have cross (i j : Fin (n + 1)) (hi : i.val < k) (hj : k ≤ j.val) (hjn : j.val < n) :
      f i < f j :=
    hc ⟨i.val, hi.trans hkn⟩ ⟨j.val, hjn⟩ hi hj
  have last_of_ge {i : Fin (n + 1)} (hi : n ≤ i.val) : i = last := by
    apply Fin.ext
    have := i.isLt
    change i.val = n
    omega
  by_cases fits : ∀ i : Fin (n + 1), i.val < k → f i < f last
  · left
    refine ⟨k, hk₀, by omega, fun i j hi hj => ?_⟩
    by_cases h : j.val < n
    · exact cross i j hi hj h
    · rw [last_of_ge (by omega : n ≤ j.val)]
      exact fits i hi
  · push Not at fits
    obtain ⟨a, hak, hal⟩ := fits
    have ha_last : a ≠ last := by
      intro h
      subst a
      change n < k at hak
      omega
    have high_a : f last < f a := lt_of_le_of_ne hal (fun e => ha_last (hf e).symm)
    have low_position (i : Fin (n + 1)) (hi : f i < f last) : i.val < k := by
      have hn : i.val < n := by
        by_contra! h
        exact (lt_irrefl _) ((last_of_ge h) ▸ hi)
      by_contra! h
      exact (lt_asymm (high_a.trans (cross a i hak h hn))) hi
    have no_high_before_low (i j : Fin (n + 1)) (hij : i < j)
        (hi : f last < f i) (hj : f j < f last) : False := by
      let b : Fin (n + 1) := ⟨k, by omega⟩
      have hjk := low_position j hj
      have hijk : i.val < k := (show i.val < j.val from hij).trans hjk
      have hbl : b < last := hkn
      exact (ha i j b last hij hjk hbl).2 ⟨hj, hi, cross i b hijk le_rfl hkn⟩
    by_cases hl : ∃ i : Fin (n + 1), f i < f last
    · left
      let highs := Finset.univ.filter fun i : Fin (n + 1) => f last < f i
      have hne : highs.Nonempty := ⟨a, by simp [highs, high_a]⟩
      let b := highs.min' hne
      have hb : f last < f b := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hn : b.val < n := by
        by_contra! hh
        exact (lt_irrefl _) ((last_of_ge hh) ▸ hb)
      have hb₀ : 0 < b.val := by
        obtain ⟨i, hi⟩ := hl
        have hbi : ¬ b < i := fun e => no_high_before_low b i e hb hi
        have hne : i ≠ b := fun e => (lt_asymm hb) (e ▸ hi)
        have hit : i < b := lt_of_le_of_ne (le_of_not_gt hbi) hne
        exact lt_of_le_of_lt (Nat.zero_le i.val) hit
      refine ⟨b.val, hb₀, by omega, fun i j hi hj => ?_⟩
      have hi_last : f i < f last := by
        by_contra! h
        have hi_n : i.val < n := hi.trans hn
        have hne : i ≠ last := by
          intro e
          subst i
          exact (lt_irrefl n) hi_n
        have hi_high : f last < f i := lt_of_le_of_ne h (fun e => hne (hf e).symm)
        exact (not_le_of_gt hi) (Finset.min'_le highs i (by simp [highs, hi_high]))
      have hlast_j : f last ≤ f j := by
        by_contra! h
        rcases eq_or_lt_of_le (show b ≤ j from hj) with e | e
        · exact (lt_asymm hb) (e.symm ▸ h)
        · exact no_high_before_low b j e hb h
      exact hi_last.trans_le hlast_j
    · right
      push Not at hl
      refine ⟨n, by omega, by omega, fun i j hi hj => ?_⟩
      rw [last_of_ge hj]
      exact lt_of_le_of_ne (hl i) (fun e => by
        have he := congrArg Fin.val (hf e)
        change i.val = n at he
        omega)

/-- A word of distinct values avoiding 2413 and 3142 has a proper direct
or skew cut as soon as it has at least two entries. -/
theorem word_has_cut {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    (hf : Function.Injective f) (ha : WordAvoids f) (hn : 2 ≤ n) :
    WordCut f ∨ WordCut (fun i => OrderDual.toDual (f i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hsmall : n < 2
    · have he : n = 1 := by omega
      subst n
      let i : Fin 2 := 0
      let j : Fin 2 := 1
      have hne : f i ≠ f j := fun h => (show i ≠ j by decide) (hf h)
      have endpoints (x y : Fin 2) (hx : x.val < 1) (hy : 1 ≤ y.val) : x = i ∧ y = j := by
        constructor <;> apply Fin.ext
        · change x.val = 0
          omega
        · change y.val = 1
          have := y.isLt
          omega
      rcases lt_or_gt_of_ne hne with h | h
      · left
        refine ⟨1, by decide, by decide, fun x y hx hy => ?_⟩
        obtain ⟨rfl, rfl⟩ := endpoints x y hx hy
        exact h
      · right
        refine ⟨1, by decide, by decide, fun x y hx hy => ?_⟩
        obtain ⟨rfl, rfl⟩ := endpoints x y hx hy
        exact h
    · let pre := fun i : Fin n => f i.castSucc
      have hp : WordAvoids pre := by
        intro i j k l hij hjk hkl
        exact ha i.castSucc j.castSucc k.castSucc l.castSucc hij hjk hkl
      have hpi : Function.Injective pre := fun _ _ h => Fin.castSucc_injective _ (hf h)
      rcases ih pre hpi hp (by omega) with h | h
      · exact extend_word_cut hf ha h
      · exact (extend_word_cut (f := fun i => OrderDual.toDual (f i)) hf (wordAvoids_dual ha) h).symm

theorem separable_has_cut {n : ℕ} {π : Equiv.Perm (Fin n)} (ha : Separable π) (hn : 2 ≤ n) :
    DirectCut π ∨ SkewCut π := word_has_cut π π.injective ha hn

/-- The usual direct sum on consecutive blocks of positions and values. -/
def directSum {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  (finSumFinEquiv.symm.trans (p.sumCongr q)).trans finSumFinEquiv

@[simp] theorem directSum_left {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (i : Fin m) :
    directSum p q (i.castAdd n) = (p i).castAdd n := by simp [directSum]

@[simp] theorem directSum_right {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (i : Fin n) :
    directSum p q (i.natAdd m) = (q i).natAdd m := by simp [directSum]

private theorem left_lt_right {m n : ℕ} (i : Fin m) (j : Fin n) :
    i.castAdd n < j.natAdd m := by
  change i.val < m + j.val
  omega

private theorem castAdd_lt {m n : ℕ} {i j : Fin m} :
    i.castAdd n < j.castAdd n ↔ i < j := Iff.rfl

/-- A forbidden four-term pattern cannot cross an ascending block split. -/
theorem separable_directSum_iff {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) : Separable (directSum p q) ↔ Separable p ∧ Separable q := by
  simp only [Separable, WordAvoids, Fin.forall_fin_add, directSum_left,
    directSum_right, castAdd_lt, Fin.natAdd_lt_natAdd_iff,
    left_lt_right, not_lt_of_ge (le_of_lt (left_lt_right _ _))]
  aesop

/-- Complement turns a direct sum of complemented parts into a skew sum. -/
def skewSum {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  complement (directSum (complement p) (complement q))

theorem separable_skewSum_iff {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) : Separable (skewSum p q) ↔ Separable p ∧ Separable q := by
  simp only [skewSum, separable_complement, separable_directSum_iff]

@[simp] theorem skewSum_left_val {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (i : Fin m) :
    (skewSum p q (i.castAdd n)).val = n + (p i).val := by
  simp only [skewSum, complement_apply, directSum_left, Fin.val_rev, Fin.val_castAdd]
  have := (p i).isLt
  omega

@[simp] theorem skewSum_right_val {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (j : Fin n) :
    (skewSum p q (j.natAdd m)).val = (q j).val := by
  simp only [skewSum, complement_apply, directSum_right, Fin.val_rev, Fin.val_natAdd]
  have := (q j).isLt
  omega

theorem miss_directSum_iff {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (d : ℤ) : miss (directSum p q) d ↔ miss p d ∧ miss q d := by
  simp only [miss, Fin.forall_fin_add, directSum_left, directSum_right,
    Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add, add_sub_add_left_eq_sub]

/-- A skew node shifts its left block by the right block's size and
its right block by minus the left block's size. -/
theorem miss_skewSum_iff {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (d : ℤ) : miss (skewSum p q) d ↔ miss p (d - n) ∧ miss q (d + m) := by
  simp only [miss, Fin.forall_fin_add, skewSum_left_val, skewSum_right_val,
    Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add]
  constructor <;> rintro ⟨x, y⟩
  · exact ⟨fun i hi => x i (by omega), fun j hj => y j (by omega)⟩
  · exact ⟨fun i hi => x i (by omega), fun j hj => y j (by omega)⟩

private theorem invariant_prefix {m n : ℕ} (p : Equiv.Perm (Fin (m + n)))
    (h : ∀ i j : Fin (m + n), i.val < m → m ≤ j.val → p i < p j) :
    ∀ i, (p i).val < m ↔ i.val < m := by
  classical
  let initialSet := Finset.univ.filter fun i : Fin (m + n) => i.val < m
  let image := initialSet.image p
  have hm (i : Fin (m + n)) : i ∈ initialSet ↔ i.val < m := by simp [initialSet]
  have sameCard : image.card = initialSet.card := Finset.card_image_of_injective initialSet p.injective
  have cover : initialSet ⊆ image := by
    intro y hy
    by_contra miss
    let j := p.symm y
    have hpj : p j = y := p.apply_symm_apply y
    have hj : m ≤ j.val := by
      by_contra! hsmall
      exact miss (hpj ▸ Finset.mem_image_of_mem p ((hm j).2 hsmall))
    have subset : image ⊆ initialSet := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have lt := h i j ((hm i).1 hi) hj
      rw [hpj] at lt
      exact (hm (p i)).2 ((show (p i).val < y.val from lt).trans ((hm y).1 hy))
    exact miss ((Finset.eq_of_subset_of_card_le subset sameCard.ge).symm ▸ hy)
  have equal : initialSet = image := Finset.eq_of_subset_of_card_le cover sameCard.le
  intro i
  constructor
  · intro hi
    have hmem : p i ∈ image := equal ▸ (hm (p i)).2 hi
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hmem
    exact (hm i).1 (p.injective e ▸ hj)
  · intro hi
    have hmem : p i ∈ image := Finset.mem_image_of_mem p ((hm i).2 hi)
    exact (hm (p i)).1 (equal.symm ▸ hmem)

private def prefixIndices (m n : ℕ) : Fin m ≃ {i : Fin (m + n) // i.val < m} where
  toFun i := ⟨i.castAdd n, i.isLt⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def suffixIndices (m n : ℕ) : Fin n ≃ {i : Fin (m + n) // m ≤ i.val} where
  toFun i := ⟨i.natAdd m, Nat.le_add_right _ _⟩
  invFun i := ⟨i.val.val - m, by have := i.val.isLt; omega⟩
  left_inv i := Fin.ext (by change m + i.val - m = i.val; omega)
  right_inv i := Subtype.ext (Fin.ext (by change m + (i.val.val - m) = i.val.val; have := i.2; omega))

/-- An ascending cut identifies a unique pair of standardized child
permutations of those actual block sizes. -/
theorem split_direct {m n : ℕ} (p : Equiv.Perm (Fin (m + n)))
    (h : ∀ i j : Fin (m + n), i.val < m → m ≤ j.val → p i < p j) :
    ∃! a : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), directSum a.1 a.2 = p := by
  have inv := invariant_prefix p h
  let left := (prefixIndices m n).symm.permCongr (p.subtypeEquiv (fun i => (inv i).symm))
  let right := (suffixIndices m n).symm.permCongr (p.subtypeEquiv (fun i => by
    have := inv i
    change m ≤ i.val ↔ m ≤ (p i).val
    omega))
  have liftLeft (i : Fin m) : (left i).castAdd n = p (i.castAdd n) := Fin.ext rfl
  have liftRight (i : Fin n) : (right i).natAdd m = p (i.natAdd m) := by
    apply Fin.ext
    change m + ((p (i.natAdd m)).val - m) = (p (i.natAdd m)).val
    have hh := inv (i.natAdd m)
    change (p (i.natAdd m)).val < m ↔ m + i.val < m at hh
    omega
  refine ⟨⟨left, right⟩, ?_, ?_⟩
  · apply Equiv.ext
    refine Fin.addCases ?_ ?_
    · intro i
      simpa only [directSum_left] using liftLeft i
    · intro i
      simpa only [directSum_right] using liftRight i
  · rintro ⟨a, b⟩ e
    apply Prod.ext
    · apply Equiv.ext
      intro i
      have hi := congrArg (fun v : Equiv.Perm _ => v (i.castAdd n)) e
      simp only [directSum_left] at hi
      exact Fin.ext (congrArg (fun x : Fin (m + n) => x.val) (hi.trans (liftLeft i).symm))
    · apply Equiv.ext
      intro i
      have hi := congrArg (fun v : Equiv.Perm _ => v (i.natAdd m)) e
      simp only [directSum_right] at hi
      have he := congrArg Fin.val (hi.trans (liftRight i).symm)
      exact Fin.ext (Nat.add_left_cancel he)

theorem split_skew {m n : ℕ} (p : Equiv.Perm (Fin (m + n)))
    (h : ∀ i j : Fin (m + n), i.val < m → m ≤ j.val → p j < p i) :
    ∃! a : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), skewSum a.1 a.2 = p := by
  have hc (i j : Fin (m + n)) (hi : i.val < m) (hj : m ≤ j.val) :
      complement p i < complement p j := by simpa only [complement_apply, Fin.rev_lt_rev] using h i j hi hj
  obtain ⟨⟨a, b⟩, hab, huniq⟩ := split_direct (complement p) hc
  refine ⟨⟨complement a, complement b⟩, ?_, ?_⟩
  · simpa only [skewSum, complement_complement] using congrArg complement hab
  · rintro ⟨x, y⟩ hxy
    have he : directSum (complement x) (complement y) = complement p := by
      simpa only [skewSum, complement_complement] using congrArg complement hxy
    have hu := huniq (complement x, complement y) he
    exact Prod.ext (by simpa using congrArg (fun q => complement q.1) hu)
      (by simpa using congrArg (fun q => complement q.2) hu)

def ascendingAt {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ i j : Fin n, i.val < k → k ≤ j.val → p i < p j

/-- A cut at or before the first block of a direct sum is an ascending
cut exactly when it is ascending inside that first block. -/
theorem directSum_cut_in_left {m n k : ℕ} (hk : k ≤ m) (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) : ascendingAt (directSum p q) k ↔ ascendingAt p k := by
  unfold ascendingAt
  constructor
  · intro h i j hi hj
    simpa only [directSum_left, castAdd_lt] using h (i.castAdd n) (j.castAdd n) hi hj
  · intro h
    refine Fin.addCases ?_ ?_
    · intro i
      refine Fin.addCases ?_ ?_
      · intro j hi hj
        simpa only [directSum_left, castAdd_lt] using h i j hi hj
      · intro j _ _
        simp only [directSum_left, directSum_right, left_lt_right]
    · intro i j hi _
      change m + i.val < k at hi
      omega

/-- Taking the first ascending cut picks exactly the left child that is
indecomposable under a direct sum. -/
theorem least_direct_block {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) :
    IsLeast {k : ℕ | 0 < k ∧ k < m+n ∧ ascendingAt (directSum p q) k} m ↔ ¬ DirectCut p := by
  constructor
  · rintro h ⟨k, hk₀, hkm, hk⟩
    have hc : ascendingAt (directSum p q) k := (directSum_cut_in_left hkm.le p q).2 hk
    have hle := h.2 (show k ∈ {k : ℕ | 0 < k ∧ k < m+n ∧ ascendingAt (directSum p q) k} from
      ⟨hk₀, by omega, hc⟩)
    exact (not_le_of_gt hkm) hle
  · intro h
    have hmCut : ascendingAt p m := fun _ j _ hj => False.elim ((not_le_of_gt j.isLt) hj)
    refine ⟨⟨hm, by omega, (directSum_cut_in_left le_rfl p q).2 hmCut⟩, ?_⟩
    rintro k ⟨hk₀, _, hc⟩
    by_contra! hkm
    exact h ⟨k, hk₀, hkm, (directSum_cut_in_left hkm.le p q).1 hc⟩

theorem least_skew_block {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) :
    IsLeast {k : ℕ | 0 < k ∧ k < m+n ∧ ascendingAt (complement (skewSum p q)) k} m ↔
      ¬ SkewCut p := by
  simpa only [skewSum, complement_complement, directCut_complement] using
    least_direct_block hm hn (complement p) (complement q)

theorem miss_zero_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    miss π 0 ↔ ∀ i, π i ≠ i := by
  constructor
  · intro h i hi
    exact h i (by rw [hi]; simp)
  · intro h i hi
    apply h i
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp hi

noncomputable def sepCount (n : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // Separable π}

noncomputable def missCount (n : ℕ) (d : ℤ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // Separable π ∧ miss π d}

noncomputable def q (n : ℕ) (d : ℤ) : ℝ := (missCount n d : ℝ) / (sepCount n : ℝ)

private theorem sep_one (n : ℕ) : Separable (1 : Equiv.Perm (Fin n)) := by
  intro i j k l hij hjk hkl
  simp only [Equiv.Perm.one_apply]
  exact ⟨fun h => (not_lt_of_ge (hij.trans hjk).le) h.1,
    fun h => (not_lt_of_ge ((hij.trans hjk).trans hkl).le) h.2.1⟩

/-- A binary expression in the two permutation sums, indexed by its leaf
count. Contracting adjacent nodes of the same sign is a separate step. -/
inductive SignedBinaryTree : ℕ → Type where
  | leaf : SignedBinaryTree 1
  | direct {m n : ℕ} : SignedBinaryTree m → SignedBinaryTree n → SignedBinaryTree (m + n)
  | skew {m n : ℕ} : SignedBinaryTree m → SignedBinaryTree n → SignedBinaryTree (m + n)

def SignedBinaryTree.toPerm : {n : ℕ} → SignedBinaryTree n → Equiv.Perm (Fin n)
  | _, .leaf => 1
  | _, .direct a b => directSum a.toPerm b.toPerm
  | _, .skew a b => skewSum a.toPerm b.toPerm

theorem SignedBinaryTree.separable {n : ℕ} (t : SignedBinaryTree n) : Separable t.toPerm := by
  induction t with
  | leaf => exact sep_one 1
  | direct a b ha hb => exact (separable_directSum_iff a.toPerm b.toPerm).2 ⟨ha, hb⟩
  | skew a b ha hb => exact (separable_skewSum_iff a.toPerm b.toPerm).2 ⟨ha, hb⟩

def SignedBinaryTree.leftIndecomposable : {n : ℕ} → SignedBinaryTree n → Prop
  | _, .leaf => True
  | _, .direct a b => (¬ DirectCut a.toPerm) ∧ a.leftIndecomposable ∧ b.leftIndecomposable
  | _, .skew a b => (¬ SkewCut a.toPerm) ∧ a.leftIndecomposable ∧ b.leftIndecomposable

private theorem least_witness {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ n, IsLeast {n | P n} n := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hp => Nat.find_min' h hp⟩

/-- Splitting at the first cut of each sign yields a binary expression
whose left child is indecomposable under the sum at its parent. -/
theorem separable_iff_least_cut_expression {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) :
    Separable p ↔ ∃ t : SignedBinaryTree n, t.toPerm = p ∧ t.leftIndecomposable := by
  refine ⟨?_, by rintro ⟨t, rfl, _⟩; exact t.separable⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hp
    by_cases he : n = 1
    · subst n
      exact ⟨.leaf, Equiv.ext (fun _ => Subsingleton.elim _ _), trivial⟩
    rcases separable_has_cut hp (by omega) with hd | hs
    · change ∃ k, 0 < k ∧ k < n ∧ ascendingAt p k at hd
      obtain ⟨m, hleast⟩ := least_witness hd
      obtain ⟨hm, hmn, hc⟩ := hleast.1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
      obtain ⟨⟨a, b⟩, hab, _⟩ := split_direct p hc
      have good := (separable_directSum_iff a b).1 (hab.symm ▸ hp)
      have hInd := (least_direct_block hm (by omega) a b).1 (hab.symm ▸ hleast)
      obtain ⟨ta, hta, htaI⟩ := ih m (by omega) a hm good.1
      obtain ⟨tb, htb, htbI⟩ := ih k (by omega) b (by omega) good.2
      refine ⟨.direct ta tb, ?_, hta.symm ▸ hInd, htaI, htbI⟩
      change directSum ta.toPerm tb.toPerm = p
      rw [hta, htb, hab]
    · have hd := (directCut_complement p).2 hs
      change ∃ k, 0 < k ∧ k < n ∧ ascendingAt (complement p) k at hd
      obtain ⟨m, hleast⟩ := least_witness hd
      obtain ⟨hm, hmn, hc⟩ := hleast.1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
      have hdesc (i j : Fin (m + k)) (hi : i.val < m) (hj : m ≤ j.val) : p j < p i := by
        simpa only [complement_apply, Fin.rev_lt_rev] using hc i j hi hj
      obtain ⟨⟨a, b⟩, hab, _⟩ := split_skew p hdesc
      have good := (separable_skewSum_iff a b).1 (hab.symm ▸ hp)
      have hInd := (least_skew_block hm (by omega) a b).1 (hab.symm ▸ hleast)
      obtain ⟨ta, hta, htaI⟩ := ih m (by omega) a hm good.1
      obtain ⟨tb, htb, htbI⟩ := ih k (by omega) b (by omega) good.2
      refine ⟨.skew ta tb, ?_, hta.symm ▸ hInd, htaI, htbI⟩
      change skewSum ta.toPerm tb.toPerm = p
      rw [hta, htb, hab]

theorem separable_iff_signed_binary {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) :
    Separable p ↔ ∃ t : SignedBinaryTree n, t.toPerm = p := by
  constructor
  · intro hp
    obtain ⟨t, ht, _⟩ := (separable_iff_least_cut_expression p hn).1 hp
    exact ⟨t, ht⟩
  · rintro ⟨t, rfl⟩
    exact t.separable

theorem SignedBinaryTree.size_pos {n : ℕ} (t : SignedBinaryTree n) : 0 < n := by
  induction t <;> omega

private theorem directSum_parts_eq {m n : ℕ} {a c : Equiv.Perm (Fin m)}
    {b d : Equiv.Perm (Fin n)} (h : directSum a b = directSum c d) : a = c ∧ b = d := by
  constructor <;> apply Equiv.ext
  · intro i
    have hi := congrArg (fun p : Equiv.Perm _ => (p (i.castAdd n)).val) h
    simp only [directSum_left] at hi
    exact Fin.ext (show (a i).val = (c i).val from hi)
  · intro j
    have hj := congrArg (fun p : Equiv.Perm _ => (p (j.natAdd m)).val) h
    simp only [directSum_right] at hj
    exact Fin.ext (Nat.add_left_cancel hj)

private theorem skewSum_parts_eq {m n : ℕ} {a c : Equiv.Perm (Fin m)}
    {b d : Equiv.Perm (Fin n)} (h : skewSum a b = skewSum c d) : a = c ∧ b = d := by
  have he : directSum (complement a) (complement b) = directSum (complement c) (complement d) := by
    simpa only [skewSum, complement_complement] using congrArg complement h
  obtain ⟨ha, hb⟩ := directSum_parts_eq he
  exact ⟨by simpa only [complement_complement] using congrArg complement ha,
    by simpa only [complement_complement] using congrArg complement hb⟩

private theorem perm_congr_heq {m n : ℕ} {p : Equiv.Perm (Fin m)} {q : Equiv.Perm (Fin n)}
    {α : Type*} (hn : m = n) (hp : HEq p q) (f : (k : ℕ) → Equiv.Perm (Fin k) → α) :
    f m p = f n q := by
  subst n
  exact congrArg (f m) (eq_of_heq hp)

/-- The least-cut binary expression is unique, including its block sizes. -/
private theorem least_cut_expression_heq {m : ℕ} (t : SignedBinaryTree m)
    {n : ℕ} (u : SignedBinaryTree n) (hs : m = n) (hp : HEq t.toPerm u.toPerm)
    (ht : t.leftIndecomposable) (hu : u.leftIndecomposable) : HEq t u := by
  induction t generalizing n with
  | leaf =>
    cases u with
    | leaf => rfl
    | direct c d => have := c.size_pos; have := d.size_pos; omega
    | skew c d => have := c.size_pos; have := d.size_pos; omega
  | @direct i j a b iha ihb =>
    change (¬ DirectCut a.toPerm) ∧ a.leftIndecomposable ∧ b.leftIndecomposable at ht
    have ha := (least_direct_block a.size_pos b.size_pos a.toPerm b.toPerm).2 ht.1
    cases u with
    | leaf => have := a.size_pos; have := b.size_pos; omega
    | @direct k l c d =>
      change (¬ DirectCut c.toPerm) ∧ c.leftIndecomposable ∧ d.leftIndecomposable at hu
      have hc := (least_direct_block c.size_pos d.size_pos c.toPerm d.toPerm).2 hu.1
      have cuts := perm_congr_heq hs hp (fun n p => {k : ℕ | 0 < k ∧ k < n ∧ ascendingAt p k})
      change IsLeast {k : ℕ | 0 < k ∧ k < i+j ∧ ascendingAt (SignedBinaryTree.direct a b).toPerm k} i at ha
      rw [cuts] at ha
      have hik : i = k := ha.unique hc
      subst k
      have hjl : j = l := Nat.add_left_cancel hs
      subst l
      have ep : directSum a.toPerm b.toPerm = directSum c.toPerm d.toPerm := eq_of_heq hp
      obtain ⟨hleft, hright⟩ := directSum_parts_eq ep
      have eleft := eq_of_heq (iha c rfl (heq_of_eq hleft) ht.2.1 hu.2.1)
      have eright := eq_of_heq (ihb d rfl (heq_of_eq hright) ht.2.2 hu.2.2)
      cases eleft
      cases eright
      rfl
    | skew c d =>
      change (¬ SkewCut c.toPerm) ∧ c.leftIndecomposable ∧ d.leftIndecomposable at hu
      have hc := (least_skew_block c.size_pos d.size_pos c.toPerm d.toPerm).2 hu.1
      have h1 : DirectCut (SignedBinaryTree.direct a b).toPerm := ⟨i, ha.1⟩
      have h2 : SkewCut (SignedBinaryTree.skew c d).toPerm :=
        (directCut_complement _).1 ⟨_, hc.1⟩
      have e := perm_congr_heq hs hp (fun _ p => DirectCut p)
      exact False.elim (cuts_disjoint _ (e ▸ h1) h2)
  | @skew i j a b iha ihb =>
    change (¬ SkewCut a.toPerm) ∧ a.leftIndecomposable ∧ b.leftIndecomposable at ht
    have ha := (least_skew_block a.size_pos b.size_pos a.toPerm b.toPerm).2 ht.1
    cases u with
    | leaf => have := a.size_pos; have := b.size_pos; omega
    | direct c d =>
      change (¬ DirectCut c.toPerm) ∧ c.leftIndecomposable ∧ d.leftIndecomposable at hu
      have hc := (least_direct_block c.size_pos d.size_pos c.toPerm d.toPerm).2 hu.1
      have h1 : SkewCut (SignedBinaryTree.skew a b).toPerm :=
        (directCut_complement _).1 ⟨_, ha.1⟩
      have h2 : DirectCut (SignedBinaryTree.direct c d).toPerm := ⟨_, hc.1⟩
      have e := perm_congr_heq hs hp (fun _ p => SkewCut p)
      exact False.elim (cuts_disjoint _ h2 (e ▸ h1))
    | @skew k l c d =>
      change (¬ SkewCut c.toPerm) ∧ c.leftIndecomposable ∧ d.leftIndecomposable at hu
      have hc := (least_skew_block c.size_pos d.size_pos c.toPerm d.toPerm).2 hu.1
      have cuts := perm_congr_heq hs hp
        (fun n p => {k : ℕ | 0 < k ∧ k < n ∧ ascendingAt (complement p) k})
      change IsLeast {k : ℕ | 0 < k ∧ k < i+j ∧
        ascendingAt (complement (SignedBinaryTree.skew a b).toPerm) k} i at ha
      rw [cuts] at ha
      have hik : i = k := ha.unique hc
      subst k
      have hjl : j = l := Nat.add_left_cancel hs
      subst l
      have ep : skewSum a.toPerm b.toPerm = skewSum c.toPerm d.toPerm := eq_of_heq hp
      obtain ⟨hleft, hright⟩ := skewSum_parts_eq ep
      have eleft := eq_of_heq (iha c rfl (heq_of_eq hleft) ht.2.1 hu.2.1)
      have eright := eq_of_heq (ihb d rfl (heq_of_eq hright) ht.2.2 hu.2.2)
      cases eleft
      cases eright
      rfl

theorem separable_iff_unique_least_cut_expression {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 0 < n) :
    Separable p ↔ ∃! t : SignedBinaryTree n, t.toPerm = p ∧ t.leftIndecomposable := by
  constructor
  · intro hp
    obtain ⟨t, ht, hti⟩ := (separable_iff_least_cut_expression p hn).1 hp
    refine ⟨t, ⟨ht, hti⟩, fun u hu => ?_⟩
    exact eq_of_heq (least_cut_expression_heq u t rfl (heq_of_eq (hu.1.trans ht.symm)) hu.2 hti)
  · rintro ⟨t, ⟨rfl, _⟩, _⟩
    exact t.separable

noncomputable def leastCutEquiv {n : ℕ} (hn : 0 < n) :
    {t : SignedBinaryTree n // t.leftIndecomposable} ≃
      {p : Equiv.Perm (Fin n) // Separable p} :=
  Equiv.ofBijective (fun t => ⟨t.1.toPerm, t.1.separable⟩) (by
    constructor
    · intro t u h
      have he := congrArg (fun p : {p : Equiv.Perm (Fin n) // Separable p} => p.val) h
      exact Subtype.ext (eq_of_heq (least_cut_expression_heq t.1 u.1 rfl (heq_of_eq he) t.2 u.2))
    · intro p
      obtain ⟨t, he, hi⟩ := (separable_iff_least_cut_expression p.1 hn).1 p.2
      exact ⟨⟨t, hi⟩, Subtype.ext he⟩)

theorem card_least_cut_expressions {n : ℕ} (hn : 0 < n) :
    Nat.card {t : SignedBinaryTree n // t.leftIndecomposable} = sepCount n :=
  Nat.card_congr (leastCutEquiv hn)

theorem card_least_cut_misses {n : ℕ} (hn : 0 < n) (d : ℤ) :
    Nat.card {t : SignedBinaryTree n // t.leftIndecomposable ∧ miss t.toPerm d} = missCount n d := by
  apply Nat.card_congr
  refine Equiv.ofBijective (fun t => ⟨t.1.toPerm, t.1.separable, t.2.2⟩) ⟨?_, ?_⟩
  · intro t u hu
    have he := congrArg (fun p : {p : Equiv.Perm (Fin n) // Separable p ∧ miss p d} => p.val) hu
    exact Subtype.ext (eq_of_heq (least_cut_expression_heq t.1 u.1 rfl (heq_of_eq he) t.2.1 u.2.1))
  · intro p
    obtain ⟨t, he, hi⟩ := (separable_iff_least_cut_expression p.1 hn).1 p.2.1
    exact ⟨⟨t, hi, he.symm ▸ p.2.2⟩, Subtype.ext he⟩

theorem sepCount_pos (n : ℕ) : 0 < sepCount n := by
  let : Nonempty {π : Equiv.Perm (Fin n) // Separable π} := ⟨1, sep_one n⟩
  exact Nat.card_pos

theorem q_mem_unit (n : ℕ) (d : ℤ) : q n d ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · apply (div_le_one (by exact_mod_cast sepCount_pos n)).mpr
    exact_mod_cast Nat.card_le_card_of_injective
      (fun p : {π : Equiv.Perm (Fin n) // Separable π ∧ miss π d} =>
        (⟨p.1, p.2.1⟩ : {π : Equiv.Perm (Fin n) // Separable π}))
      (fun a b h => Subtype.ext (congrArg (fun p : {π : Equiv.Perm (Fin n) // Separable π} =>
        p.val) h))

private noncomputable def partitionRoot {n : ℕ} (hn : 2 ≤ n) (P : Equiv.Perm (Fin n) → Prop)
    (hP : ∀ p, P p → Separable p) : {p // P p} ≃
      {p // P p ∧ DirectCut p} ⊕ {p // P p ∧ SkewCut p} := by
  classical
  refine ⟨fun p => if h : DirectCut p.1 then .inl ⟨p.1, p.2, h⟩ else
    .inr ⟨p.1, p.2, (separable_has_cut (hP p.1 p.2) hn).resolve_left h⟩,
    fun q => match q with
      | .inl p => ⟨p.1, p.2.1⟩
      | .inr p => ⟨p.1, p.2.1⟩,
    ?_, ?_⟩
  · intro p
    dsimp
    by_cases hd : DirectCut p.1 <;> simp [hd]
  · rintro (⟨p, hp, hd⟩ | ⟨p, hp, hs⟩)
    · simp only [hd, dite_true]
    · have hd : ¬ DirectCut p := fun h => cuts_disjoint p h hs
      simp only [hd, dite_false]

noncomputable def directQ (n : ℕ) (d : ℤ) : ℝ :=
  (Nat.card {p : Equiv.Perm (Fin n) // (Separable p ∧ miss p d) ∧ DirectCut p} : ℝ) /
    (Nat.card {p : Equiv.Perm (Fin n) // Separable p ∧ DirectCut p} : ℝ)

noncomputable def skewQ (n : ℕ) (d : ℤ) : ℝ :=
  (Nat.card {p : Equiv.Perm (Fin n) // (Separable p ∧ miss p d) ∧ SkewCut p} : ℝ) /
    (Nat.card {p : Equiv.Perm (Fin n) // Separable p ∧ SkewCut p} : ℝ)

/-- At every size at least two the two root sign classes give exactly
equal weights in the actual uniform permutation probability. -/
theorem signed_average {n : ℕ} (hn : 2 ≤ n) (d : ℤ) :
    q n d = (directQ n d + skewQ n d) / 2 := by
  have all := Nat.card_congr (partitionRoot hn Separable (fun _ h => h))
  have missing := Nat.card_congr (partitionRoot hn (fun p => Separable p ∧ miss p d) (fun _ h => h.1))
  rw [Nat.card_sum] at all missing
  change sepCount n = _ at all
  change missCount n d = _ at missing
  have eq := card_root_sign_eq n
  have some : 0 < Nat.card {p : Equiv.Perm (Fin n) // Separable p ∧ DirectCut p} := by
    have pos := sepCount_pos n
    omega
  unfold q directQ skewQ
  rw [all, missing, ← eq]
  push_cast
  have hn0 : (Nat.card {p : Equiv.Perm (Fin n) // Separable p ∧ DirectCut p} : ℝ) ≠ 0 := by
    exact_mod_cast some.ne'
  field_simp
  ring

noncomputable def cowanConstant : ℝ := 1 / (Real.pi * (3 * Real.sqrt 2 - 4))

theorem cowanConstant_pos : 0 < cowanConstant := by
  have hr : 4 < 3 * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  exact one_div_pos.mpr (mul_pos Real.pi_pos (sub_pos.mpr hr))

def PositiveLogLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 C)

noncomputable def ExactLogLaw : Prop :=
  Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 cowanConstant)

theorem log_nat_atTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Any finite square-log limit, even zero, excludes both proposed limits. -/
theorem excludes_cowan_of_square_log {A : ℝ}
    (h : Tendsto (fun n : ℕ => Real.log n ^ 2 * q n 0) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  have hrec : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp log_nat_atTop
  have hlim : Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) := by
    have hprod := h.mul hrec
    rw [mul_zero] at hprod
    apply hprod.congr'
    filter_upwards [log_nat_atTop.eventually_gt_atTop 0] with n hn
    field_simp
  refine ⟨hlim, ?_, ?_⟩
  · rintro ⟨C, hC, hC'⟩
    exact hC.ne (tendsto_nhds_unique hlim hC')
  · intro hC
    exact cowanConstant_pos.ne (tendsto_nhds_unique hlim hC)

/-- Averaging the direct and skew root-sign limits gives the leading
coefficient at the actual main diagonal. The factor 1/2 is explicit. -/
theorem main_diagonal_constant {F a : ℝ} {direct skew : ℕ → ℝ}
    (hF : 0 < F) (ha : 0 < a)
    (havg : ∀ᶠ n : ℕ in atTop, q n 0 = (direct n + skew n) / 2)
    (hd : Tendsto (fun n : ℕ => (Real.log n)^2 * direct n) atTop (𝓝 F))
    (hs : Tendsto (fun n : ℕ => (Real.log n)^2 * skew n) atTop (𝓝 (F / a))) :
    Tendsto (fun n : ℕ => (Real.log n)^2 * q n 0) atTop (𝓝 (F * (1 + 1/a)/2)) ∧
      0 < F * (1 + 1/a)/2 := by
  constructor
  · have he := (hd.add hs).div_const 2
    have hA : (F + F / a) / 2 = F * (1 + 1/a)/2 := by ring
    rw [hA] at he
    apply he.congr'
    filter_upwards [havg] with n hn
    rw [hn]
    ring
  · positivity

theorem actual_main_diagonal_constant {F a : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hd : Tendsto (fun n : ℕ => (Real.log n)^2 * directQ n 0) atTop (𝓝 F))
    (hs : Tendsto (fun n : ℕ => (Real.log n)^2 * skewQ n 0) atTop (𝓝 (F / a))) :
    Tendsto (fun n : ℕ => (Real.log n)^2 * q n 0) atTop (𝓝 (F * (1 + 1/a)/2)) ∧
      0 < F * (1 + 1/a)/2 ∧ ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  have havg : ∀ᶠ n : ℕ in atTop, q n 0 = (directQ n 0 + skewQ n 0) / 2 := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact signed_average hn 0
  obtain ⟨hlim, hPos⟩ := main_diagonal_constant hF ha havg hd hs
  exact ⟨hlim, hPos, (excludes_cowan_of_square_log hlim).2⟩

end SeparableSource

#print axioms SeparableSource.separable_has_cut
#print axioms SeparableSource.split_direct
#print axioms SeparableSource.split_skew
#print axioms SeparableSource.miss_directSum_iff
#print axioms SeparableSource.miss_skewSum_iff
#print axioms SeparableSource.least_direct_block
#print axioms SeparableSource.least_skew_block
#print axioms SeparableSource.separable_iff_least_cut_expression
#print axioms SeparableSource.separable_iff_unique_least_cut_expression
#print axioms SeparableSource.card_least_cut_expressions
#print axioms SeparableSource.card_least_cut_misses
#print axioms SeparableSource.separable_iff_signed_binary
#print axioms SeparableSource.signed_average
#print axioms SeparableSource.actual_main_diagonal_constant
