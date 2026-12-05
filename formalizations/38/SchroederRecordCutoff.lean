import SeparableUpper
import SchroederSizeBounds

/-! A fractional-moment bound for the omitted weight of actual marked
Schröder records. All sums over records at a fixed depth use their critical
Boltzmann weights. -/

noncomputable section
open scoped BigOperators ENNReal
open Filter

namespace SeparableSource.SchroederChildren

def criticalWeight (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal criticalRadius ^ n

def thirdPower (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ))

private theorem radius_pos' : 0 < criticalRadius := SeparableSize.radius_bounds.1
private theorem radius_le_one' : criticalRadius ≤ 1 :=
  SeparableSize.radius_bounds.2.le.trans (by norm_num)

theorem thirdPower_add_le (a b : ℕ) :
    thirdPower (a + b) ≤ thirdPower a + thirdPower b := by
  unfold thirdPower
  rw [Nat.cast_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_add_le_add_rpow
    (by positivity) (by positivity) (by norm_num) (by norm_num))

theorem criticalWeight_add (a b : ℕ) :
    criticalWeight (a + b) = criticalWeight a * criticalWeight b :=
  pow_add _ _ _

private theorem criticalWeight_toReal (n : ℕ) :
    (criticalWeight n).toReal = criticalRadius ^ n := by
  simp [criticalWeight, ENNReal.toReal_ofReal radius_pos'.le]

private theorem tsum_prod_mul {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * ∑' b, g b := by
  rw [ENNReal.tsum_prod' (f := fun p : α × β => f p.1 * g p.2)]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

abbrev Layer (s : Bool) (h : ℕ) := {r : SpineRecord s // r.depth = h}

def nextLayer (s : Bool) (h : ℕ) : RootRecord s × Layer (!s) h ≃ Layer s (h + 1) where
  toFun p := ⟨.step p.1 p.2.1, by simp [SpineRecord.depth, p.2.2]⟩
  invFun := fun ⟨r, hr⟩ => match r with
    | .stop _ => False.elim (by simp [SpineRecord.depth] at hr)
    | .step root tail => (root, ⟨tail, Nat.succ.inj hr⟩)
  left_inv := by rintro ⟨root, ⟨tail, ht⟩⟩; rfl
  right_inv := by
    rintro ⟨r, hr⟩
    cases r with
    | stop _ => simp [SpineRecord.depth] at hr
    | step root tail => rfl

private instance (s : Bool) : Unique (Layer s 0) where
  default := ⟨.stop s, rfl⟩
  uniq := by
    rintro ⟨r, hr⟩
    cases r with
    | stop _ => rfl
    | step root tail => simp [SpineRecord.depth] at hr

theorem layer_normalized
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h : ℕ) : (∑' r : Layer s h, criticalWeight r.1.sideSize) = 1 := by
  induction h generalizing s with
  | zero =>
    rw [tsum_fintype, Fintype.sum_unique]
    change criticalWeight 0 = 1
    simp [criticalWeight]
  | succ h ih =>
    rw [← (nextLayer s h).tsum_eq]
    change (∑' p : RootRecord s × Layer (!s) h,
      criticalWeight (p.1.sideSize + p.2.1.sideSize)) = 1
    simp_rw [criticalWeight_add]
    rw [tsum_prod_mul (fun r : RootRecord s => criticalWeight r.sideSize)
      (fun r : Layer (!s) h => criticalWeight r.1.sideSize), root s, ih (!s), one_mul]

private theorem layer_moment
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (M : ℝ≥0∞) (bound : ∀ s : Bool,
      (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ M)
    (s : Bool) (h : ℕ) :
    (∑' r : Layer s h, criticalWeight r.1.sideSize * thirdPower r.1.sideSize) ≤ h * M := by
  induction h generalizing s with
  | zero =>
    rw [tsum_fintype, Fintype.sum_unique]
    have hd : (default : Layer s 0).1.sideSize = 0 := rfl
    rw [hd]
    norm_num [thirdPower]
  | succ h ih =>
    rw [← (nextLayer s h).tsum_eq]
    change (∑' p : RootRecord s × Layer (!s) h,
      criticalWeight (p.1.sideSize + p.2.1.sideSize) *
        thirdPower (p.1.sideSize + p.2.1.sideSize)) ≤ (↑(h + 1) : ℝ≥0∞) * M
    let f := fun p : RootRecord s × Layer (!s) h =>
      (criticalWeight p.1.sideSize * thirdPower p.1.sideSize) * criticalWeight p.2.1.sideSize
    let g := fun p : RootRecord s × Layer (!s) h =>
      criticalWeight p.1.sideSize * (criticalWeight p.2.1.sideSize * thirdPower p.2.1.sideSize)
    have hfirst : (∑' p, f p) ≤ M := by
      rw [show (∑' p, f p) = _ from tsum_prod_mul
        (fun r : RootRecord s => criticalWeight r.sideSize * thirdPower r.sideSize)
        (fun r : Layer (!s) h => criticalWeight r.1.sideSize), layer_normalized root (!s) h, mul_one]
      exact bound s
    have hsecond : (∑' p, g p) ≤ h * M := by
      rw [show (∑' p, g p) = _ from tsum_prod_mul
        (fun r : RootRecord s => criticalWeight r.sideSize)
        (fun r : Layer (!s) h => criticalWeight r.1.sideSize * thirdPower r.1.sideSize), root s, one_mul]
      exact ih (!s)
    refine (ENNReal.tsum_le_tsum (g := fun p => f p + g p) fun p => ?_).trans ?_
    · rw [criticalWeight_add]
      have hh := thirdPower_add_le p.1.sideSize p.2.1.sideSize
      calc
        _ ≤ (criticalWeight p.1.sideSize * criticalWeight p.2.1.sideSize) *
              (thirdPower p.1.sideSize + thirdPower p.2.1.sideSize) := by gcongr
        _ = _ := by dsimp [f, g]; ring
    · rw [ENNReal.tsum_add]
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using
        add_le_add hfirst hsecond

private theorem finite_layer_cutoff
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h k : ℕ) : {r : Layer s h | r.1.sideSize ≤ k}.Finite := by
  refine (ENNReal.finite_const_le_of_tsum_ne_top (a := fun r : Layer s h =>
    criticalWeight r.1.sideSize) (by rw [layer_normalized root s h]; simp)
    (ε := criticalWeight k) (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr radius_pos'))).subset ?_
  intro r hr
  change (ENNReal.ofReal criticalRadius) ^ k ≤ (ENNReal.ofReal criticalRadius) ^ r.1.sideSize
  exact pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr radius_le_one') hr

private def cutoffLayer
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h k : ℕ) : Finset (Layer s h) := (finite_layer_cutoff root s h k).toFinset

private theorem mem_cutoffLayer
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h k : ℕ) (r : Layer s h) : r ∈ cutoffLayer root s h k ↔ r.1.sideSize ≤ k :=
  Set.Finite.mem_toFinset _

private theorem layer_discarded
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (bound : ∀ s : Bool,
      (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ M)
    (s : Bool) (h k : ℕ) :
    1 - (h : ℝ) * M.toReal / ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
      ∑ r ∈ cutoffLayer root s h k, criticalRadius ^ r.1.sideSize := by
  let kept := cutoffLayer root s h k
  let bad := ∑' r : ↥((kept : Set (Layer s h))ᶜ), criticalWeight r.1.1.sideSize
  have hsplit : (∑ r ∈ kept, criticalWeight r.1.sideSize) + bad = 1 :=
    (ENNReal.sum_add_tsum_compl kept (fun r => criticalWeight r.1.sideSize)).trans
      (layer_normalized root s h)
  have hbad_le : bad ≤ 1 := hsplit ▸ le_add_self
  have hkeep_le : (∑ r ∈ kept, criticalWeight r.1.sideSize) ≤ 1 := hsplit ▸ le_self_add
  have hbad : bad ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hbad_le
  have hkeep : (∑ r ∈ kept, criticalWeight r.1.sideSize) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hkeep_le
  have hsplitR : (∑ r ∈ kept, criticalRadius ^ r.1.sideSize) + bad.toReal = 1 := by
    have he := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hkeep hbad, ENNReal.toReal_sum (fun r _ => by
      simp [criticalWeight])] at he
    simpa only [criticalWeight_toReal, ENNReal.toReal_one] using he
  have hmul : bad * thirdPower (k + 1) ≤ h * M := by
    refine le_trans ?_ (layer_moment root M bound s h)
    dsimp [bad]
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => zero_le) _ ENNReal.summable
    intro r
    have hr : ¬r.1.1.sideSize ≤ k := fun hk => r.2 ((mem_cutoffLayer root s h k r.1).2 hk)
    have he : (k + 1 : ℕ) ≤ r.1.1.sideSize := by omega
    have hthird : thirdPower (k + 1) ≤ thirdPower r.1.1.sideSize :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (by exact_mod_cast he)
        (by norm_num : (0 : ℝ) ≤ 1 / 3))
    gcongr
  have hmR : bad.toReal * ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (h : ℝ) * M.toReal := by
    have he := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hbad (by simp [thirdPower]))
      (ENNReal.mul_ne_top (by simp) hM)).2 hmul
    simpa only [ENNReal.toReal_mul, thirdPower, ENNReal.toReal_ofReal (by positivity :
      (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)), ENNReal.toReal_natCast] using he
  have hpos : 0 < ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have htail := (le_div_iff₀ hpos).2 hmR
  linarith

/-- The retained records at depth `h` are exactly those of side size at most `k`. -/
def cutoffRecords
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h k : ℕ) : Finset (SpineRecord s) :=
  (cutoffLayer root s h k).map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_cutoffRecords
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h k : ℕ) (r : SpineRecord s) :
    r ∈ cutoffRecords root s h k ↔ r.depth = h ∧ r.sideSize ≤ k := by
  rw [cutoffRecords, Finset.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r.2, (mem_cutoffLayer root s h k r).1 hr⟩
  · rintro ⟨hh, hk⟩
    exact ⟨⟨r, hh⟩, (mem_cutoffLayer root s h k ⟨r, hh⟩).2 hk, rfl⟩

theorem cutoffRecords_coverage
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (bound : ∀ s : Bool,
      (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ M)
    (s : Bool) (h k : ℕ) :
    1 - (h : ℝ) * M.toReal / ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
      ∑ r ∈ cutoffRecords root s h k, criticalRadius ^ r.sideSize := by
  rw [cutoffRecords, Finset.sum_map]
  exact layer_discarded root hM bound s h k

/-- The critical size bound gives a finite moment of order one third. -/
theorem summable_criticalSize_thirdMoment :
    Summable (fun n : ℕ => (Nat.smallSchroder n : ℝ) * criticalRadius ^ n * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  rw [← summable_nat_add_iff 2]
  have hs : Summable (fun n : ℕ => (1 / 4 : ℝ) * (n : ℝ) ^ (-7 / 6 : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-7 / 6 : ℝ) < -1)).mul_left _
  apply ((summable_nat_add_iff 2).mpr hs).of_nonneg_of_le (fun _ => by positivity [radius_pos'])
  intro j
  let n := j + 2
  have hn : (0 : ℝ) < n := by positivity
  have hm : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hn, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hB := (SeparableSize.smallSchroder_size_bounds (n := n) (by dsimp [n]; omega)).2
  have hbound : (Nat.smallSchroder n : ℝ) * criticalRadius ^ n ≤ (1 / 4) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.rpow_neg hn.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hn _), hm, mul_comm]
    exact hB
  change (Nat.smallSchroder n : ℝ) * criticalRadius ^ n * (n : ℝ) ^ (1 / 3 : ℝ) ≤
    (1 / 4 : ℝ) * (n : ℝ) ^ (-7 / 6 : ℝ)
  refine (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hn.le _)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hn]
  norm_num

/-- The omitted critical mass is at most a constant times `n^(-1/12)` for
depth at most `B * n^(1/4)` and maximum side size `n / 4`. -/
theorem cutoffRecords_polynomial_coverage
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (bound : ∀ s : Bool,
      (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ M)
    (s : Bool) {B : ℝ} {n h : ℕ} (hn : 0 < n) (hh : (h : ℝ) ≤ B * (n : ℝ) ^ (1 / 4 : ℝ)) :
    1 - (B * (4 : ℝ) ^ (1 / 3 : ℝ) * M.toReal) * sizeError (1 / 12) n ≤
      ∑ r ∈ cutoffRecords root s h (n / 4), criticalRadius ^ r.sideSize := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcut : (n : ℝ) / 4 ≤ ((n / 4 + 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    exact_mod_cast (by omega : n ≤ (n / 4 + 1) * 4)
  have hpos : (0 : ℝ) < (n : ℝ) / 4 := by positivity
  have hnum : 0 ≤ (B * (n : ℝ) ^ (1 / 4 : ℝ)) * M.toReal :=
    mul_nonneg ((Nat.cast_nonneg h).trans hh) ENNReal.toReal_nonneg
  have he : (h : ℝ) * M.toReal / ((n / 4 + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
      (B * (4 : ℝ) ^ (1 / 3 : ℝ) * M.toReal) * sizeError (1 / 12) n := by
    calc
      _ ≤ ((B * (n : ℝ) ^ (1 / 4 : ℝ)) * M.toReal) / ((n : ℝ) / 4) ^ (1 / 3 : ℝ) := by
        gcongr
      _ = _ := by
        rw [Real.div_rpow hn'.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div]
        have he' : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) = sizeError (1 / 12) n := by
          rw [sizeError, ← Real.rpow_sub hn']
          norm_num
        rw [← he']
        ring
  exact (sub_le_sub_left he 1).trans (cutoffRecords_coverage root hM bound s h (n / 4))

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.layer_normalized
#print axioms SeparableSource.SchroederChildren.cutoffRecords_polynomial_coverage
#print axioms SeparableSource.SchroederChildren.summable_criticalSize_thirdMoment
