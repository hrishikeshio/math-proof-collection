import SchroederRecordCutoff
import SchroederUpperSurvival

/-!
The killed expectation on actual marked records. A direct root contributes
its actual side-avoidance indicator. At a skew root the target changes by
the actual difference of the two lists of side sizes.
-/

noncomputable section
open scoped BigOperators Classical ENNReal

namespace SeparableSource.SchroederChildren

def directFactor (killed : Bool) (x : ℤ) : ℝ≥0∞ :=
  ∑' r : RootRecord true, if killed = true → r.directSideMiss x
    then criticalWeight r.sideSize else 0

def skewAverage (weight : ℤ → ℝ≥0∞) (x : ℤ) : ℝ≥0∞ :=
  ∑' r : RootRecord false, criticalWeight r.sideSize * weight (r.childTarget x)

def prefixMoment (killed positive : Bool) (depth : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) : ℝ≥0∞ :=
  ∑' r : Layer positive depth, if killed = true → r.1.directSidesMiss x
    then criticalWeight r.1.sideSize * weight (r.1.bottomTarget x) else 0

theorem prefixMoment_zero (killed positive : Bool) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment killed positive 0 weight x = weight x := by
  unfold prefixMoment
  rw [tsum_eq_single (⟨.stop positive, rfl⟩ : Layer positive 0)]
  · simp [SpineRecord.directSidesMiss, SpineRecord.bottomTarget, SpineRecord.sideSize, criticalWeight]
  · rintro ⟨r, hr⟩ hne
    cases r with
    | stop _ => exact False.elim (hne rfl)
    | step root tail => simp [SpineRecord.depth] at hr

theorem prefixMoment_direct (killed : Bool) (depth : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment killed true (depth + 1) weight x =
      directFactor killed x * prefixMoment killed false depth weight x := by
  unfold prefixMoment directFactor
  rw [← (nextLayer true depth).tsum_eq, ENNReal.tsum_prod']
  have ht (r : RootRecord true) (tail : Layer false depth) :
      (if killed = true → (SpineRecord.step r tail.1).directSidesMiss x then
        criticalWeight (SpineRecord.step r tail.1).sideSize *
          weight ((SpineRecord.step r tail.1).bottomTarget x) else 0) =
      (if killed = true → r.directSideMiss x then criticalWeight r.sideSize else 0) *
        (if killed = true → tail.1.directSidesMiss x then
          criticalWeight tail.1.sideSize * weight (tail.1.bottomTarget x) else 0) := by
    cases killed <;> simp only [Bool.false_eq_true, false_implies, true_implies, if_true,
      SpineRecord.directSidesMiss, SpineRecord.sideSize, SpineRecord.bottomTarget,
      RootRecord.childTarget]
    · rw [criticalWeight, pow_add, mul_assoc]
      rfl
    · by_cases hr : r.directSideMiss x <;> by_cases ht : tail.1.directSidesMiss x <;>
        simp [hr, ht, criticalWeight, pow_add, mul_assoc]
  change (∑' r : RootRecord true, ∑' tail : Layer false depth,
    (if killed = true → (SpineRecord.step r tail.1).directSidesMiss x then
      criticalWeight (SpineRecord.step r tail.1).sideSize *
        weight ((SpineRecord.step r tail.1).bottomTarget x) else 0)) = _
  simp_rw [ht, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem prefixMoment_skew (killed : Bool) (depth : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment killed false (depth + 1) weight x =
      skewAverage (prefixMoment killed true depth weight) x := by
  unfold prefixMoment skewAverage
  rw [← (nextLayer false depth).tsum_eq, ENNReal.tsum_prod']
  have ht (r : RootRecord false) (tail : Layer true depth) :
      (if killed = true → (SpineRecord.step r tail.1).directSidesMiss x then
        criticalWeight (SpineRecord.step r tail.1).sideSize *
          weight ((SpineRecord.step r tail.1).bottomTarget x) else 0) =
      criticalWeight r.sideSize *
        (if killed = true → tail.1.directSidesMiss (r.childTarget x) then
          criticalWeight tail.1.sideSize * weight (tail.1.bottomTarget (r.childTarget x)) else 0) := by
    simp only [SpineRecord.directSidesMiss, RootRecord.directSideMiss, Bool.false_eq_true,
      if_false, true_and, SpineRecord.sideSize, SpineRecord.bottomTarget]
    split_ifs <;> simp [criticalWeight, pow_add, mul_assoc]
  change (∑' r : RootRecord false, ∑' tail : Layer true depth,
    (if killed = true → (SpineRecord.step r tail.1).directSidesMiss x then
      criticalWeight (SpineRecord.step r tail.1).sideSize *
        weight ((SpineRecord.step r tail.1).bottomTarget x) else 0)) = _
  simp_rw [ht, ENNReal.tsum_mul_left]

theorem directFactor_le_one
    (hroot : (∑' r : RootRecord true, criticalWeight r.sideSize) = 1)
    (killed : Bool) (x : ℤ) : directFactor killed x ≤ 1 := by
  rw [← hroot]
  exact ENNReal.tsum_le_tsum fun r => by split_ifs <;> simp

theorem skewAverage_mono {f g : ℤ → ℝ≥0∞} (h : ∀ y, f y ≤ g y) (x : ℤ) :
    skewAverage f x ≤ skewAverage g x :=
  ENNReal.tsum_le_tsum fun r => by
    gcongr
    exact h (r.childTarget x)

/-- Both root signs use an identical odd depth. With a direct initial root
the terminal moment is at most the initial weight. With a skew initial
root the only extra cost is its one-step weight moment. -/
theorem prefixMoment_odd_le (weight : ℤ → ℝ≥0∞)
    (hkill : ∀ x, directFactor true x ≤ 1)
    (hsuper : ∀ x, directFactor true x * skewAverage weight x ≤ weight x)
    (positive : Bool) (H : ℕ) (x : ℤ) :
    prefixMoment true positive (2 * H + 1) weight x ≤
      if positive then weight x else skewAverage weight x := by
  have hd (b : ℕ) (hb : b ≤ 1) (H : ℕ) (x : ℤ) :
      prefixMoment true true (2 * H + b) weight x ≤ weight x := by
    induction H generalizing x with
    | zero =>
      simp only [mul_zero, zero_add]
      have he : b = 0 ∨ b = 1 := by omega
      obtain h | h := he
      · rw [h, prefixMoment_zero]
      · rw [h, show (1 : ℕ) = 0 + 1 by rfl, prefixMoment_direct, prefixMoment_zero]
        calc
          _ ≤ 1 * weight x := by
            gcongr
            exact hkill x
          _ = _ := one_mul _
    | succ H ih =>
      rw [show 2 * (H + 1) + b = ((2 * H + b) + 1) + 1 by omega,
        prefixMoment_direct, prefixMoment_skew]
      exact (show _ ≤ directFactor true x * skewAverage weight x by
        gcongr
        exact skewAverage_mono ih x).trans (hsuper x)
  cases positive
  · rw [prefixMoment_skew]
    simpa only [add_zero, Bool.false_eq_true, if_false] using skewAverage_mono (hd 0 (by norm_num) H) x
  · exact hd 1 (by norm_num) H x

theorem finite_prefixMoment_le {positive : Bool} {depth : ℕ}
    (records : Finset (SpineRecord positive))
    (hdepth : ∀ r ∈ records, r.depth = depth) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    (∑ r ∈ records.filter (fun r => r.directSidesMiss x),
      criticalWeight r.sideSize * weight (r.bottomTarget x)) ≤
        prefixMoment true positive depth weight x := by
  let safe := records.filter (fun r => r.directSidesMiss x)
  let emb : {r // r ∈ safe} ↪ Layer positive depth :=
    ⟨fun r => ⟨r.1, hdepth r.1 (Finset.mem_filter.mp r.2).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun r : Layer positive depth => r.1) h)⟩
  let contribution (r : Layer positive depth) := if true = true → r.1.directSidesMiss x then
    criticalWeight r.1.sideSize * weight (r.1.bottomTarget x) else 0
  have he (r : {r // r ∈ safe}) : contribution (emb r) =
      criticalWeight r.1.sideSize * weight (r.1.bottomTarget x) := by
    change (if true = true → r.1.directSidesMiss x then
      criticalWeight r.1.sideSize * weight (r.1.bottomTarget x) else 0) = _
    simp [(Finset.mem_filter.mp r.2).2]
  have hd := ENNReal.sum_le_tsum (f := contribution) (safe.attach.map emb)
  rw [Finset.sum_map] at hd
  simp_rw [he] at hd
  rw [Finset.sum_attach safe (fun r => criticalWeight r.sideSize * weight (r.bottomTarget x))] at hd
  exact hd

theorem prefixMoment_le_raw {positive : Bool} (depth : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment true positive depth weight x ≤ prefixMoment false positive depth weight x := by
  apply ENNReal.tsum_le_tsum
  intro r
  by_cases h : r.1.directSidesMiss x <;> simp [h]

def offsetWeight (endpoint offset : ℤ) : ℝ≥0∞ := if offset = endpoint then 1 else 0

def rawPrefixOffset (positive : Bool) (depth : ℕ) (start endpoint : ℤ) : ℝ≥0∞ :=
  prefixMoment false positive depth (offsetWeight endpoint) start

theorem rawPrefixOffset_le_one
    (hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (positive : Bool) (depth : ℕ) (start endpoint : ℤ) :
    rawPrefixOffset positive depth start endpoint ≤ 1 := by
  rw [← layer_normalized hroot positive depth]
  apply ENNReal.tsum_le_tsum
  intro r
  simp only [Bool.false_eq_true, false_implies, if_true, offsetWeight]
  split_ifs <;> simp

theorem rawPrefixOffset_normalized
    (hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (positive : Bool) (depth : ℕ) (start : ℤ) :
    (∑' endpoint, rawPrefixOffset positive depth start endpoint) = 1 := by
  simp only [rawPrefixOffset, prefixMoment, Bool.false_eq_true, false_implies, if_true]
  rw [ENNReal.tsum_comm]
  have hs (x : ℤ) : (∑' z : ℤ, offsetWeight z x) = 1 := by
    rw [tsum_eq_single x (fun z hz => by simp [offsetWeight, Ne.symm hz])]
    simp [offsetWeight]
  simp_rw [ENNReal.tsum_mul_left, hs, mul_one]
  exact layer_normalized hroot positive depth

private theorem criticalWeight_eq (n : ℕ) :
    criticalWeight n = ENNReal.ofReal (criticalRadius ^ n) := by
  unfold criticalWeight
  rw [ENNReal.ofReal_pow (by
    unfold criticalRadius
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2])]

theorem prefixOffsetMass_le_raw {positive : Bool} {depth : ℕ}
    (hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (records : Finset (SpineRecord positive)) (hdepth : ∀ r ∈ records, r.depth = depth)
    (start endpoint : ℤ) :
    prefixOffsetMass records start endpoint ≤ (rawPrefixOffset positive depth start endpoint).toReal := by
  let weight := offsetWeight endpoint
  have hb := (finite_prefixMoment_le records hdepth weight start).trans
    (prefixMoment_le_raw depth weight start)
  have hfinite := ne_top_of_le_ne_top ENNReal.one_ne_top (rawPrefixOffset_le_one hroot positive depth start endpoint)
  have hbR := ENNReal.toReal_mono hfinite hb
  have hterms (r : SpineRecord positive) : (criticalWeight r.sideSize * weight (r.bottomTarget start)).toReal =
      if r.bottomTarget start = endpoint then criticalRadius ^ r.sideSize else 0 := by
    simp only [weight, offsetWeight, criticalWeight_eq]
    split_ifs <;> simp only [mul_one, mul_zero, ENNReal.toReal_zero]
    exact ENNReal.toReal_ofReal (pow_nonneg (by
      unfold criticalRadius
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]) _)
  rw [ENNReal.toReal_sum (fun r _ => by
    simp only [criticalWeight_eq, weight, offsetWeight]; split_ifs <;> simp)] at hbR
  simp_rw [hterms] at hbR
  rw [← Finset.sum_filter] at hbR
  exact hbR

def logBarrier (β constant : ℝ) (x : ℤ) : ℝ≥0∞ := ENNReal.ofReal (logWeight β constant x)

private theorem logWeight_nonneg {β constant : ℝ} (hC : 0 ≤ constant) (x : ℤ) :
    0 ≤ logWeight β constant x := by
  unfold logWeight
  exact add_nonneg (Real.rpow_nonneg (Real.log_nonneg (by
    linarith [Nat.cast_nonneg (α := ℝ) x.natAbs])) _) hC

theorem finite_logMoment_le_of_barrier {positive : Bool} {H : ℕ}
    (hroot : (∑' r : RootRecord true, criticalWeight r.sideSize) = 1)
    (records : Finset (SpineRecord positive)) (hdepth : ∀ r ∈ records, r.depth = 2 * H + 1)
    (start : ℤ) {β constant : ℝ} (hC : 0 ≤ constant)
    (hsuper : ∀ x, directFactor true x * skewAverage (logBarrier β constant) x ≤ logBarrier β constant x)
    (hfirst : skewAverage (logBarrier β constant) start ≠ ∞) :
    (∑ r ∈ records.filter (fun r => r.directSidesMiss start),
      criticalRadius ^ r.sideSize * logWeight β constant (r.bottomTarget start)) ≤
      logWeight β constant start + (skewAverage (logBarrier β constant) start).toReal := by
  have he := (finite_prefixMoment_le records hdepth (logBarrier β constant) start).trans
    (prefixMoment_odd_le (logBarrier β constant) (directFactor_le_one hroot true) hsuper positive H start)
  have hfinite : (if positive then logBarrier β constant start else skewAverage (logBarrier β constant) start) ≠ ∞ := by
    cases positive
    · exact hfirst
    · exact ENNReal.ofReal_ne_top
  have hR := ENNReal.toReal_mono hfinite he
  have hr (r : SpineRecord positive) : 0 ≤ criticalRadius ^ r.sideSize := by
    apply pow_nonneg
    unfold criticalRadius
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [ENNReal.toReal_sum (fun r _ => by
    rw [criticalWeight_eq, logBarrier]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)] at hR
  simp_rw [ENNReal.toReal_mul, criticalWeight_eq, ENNReal.toReal_ofReal (hr _), logBarrier,
    ENNReal.toReal_ofReal (logWeight_nonneg (β := β) hC _)] at hR
  cases positive
  · simp only [Bool.false_eq_true, if_false] at hR
    exact hR.trans (le_add_of_nonneg_left (logWeight_nonneg (β := β) hC start))
  · simp only [if_true, ENNReal.toReal_ofReal (logWeight_nonneg (β := β) hC start)] at hR
    exact hR.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)

def prefixSkewSteps (positive : Bool) (H : ℕ) : ℕ := if positive then H else H + 1

/-- The survival estimate on actual records from a concrete log-power
superharmonic weight. The Fourier identity is for the actual unkilled prefix
offset measure defined in this file. -/
theorem actual_prefix_survival_of_logBarrier {positive : Bool} {H : ℕ} (hH : 0 < H)
    (hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (records : Finset (SpineRecord positive)) (hdepth : ∀ r ∈ records, r.depth = 2 * H + 1)
    {β constant : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ constant)
    (hsuper : ∀ x, directFactor true x * skewAverage (logBarrier β constant) x ≤ logBarrier β constant x)
    (hfirst : skewAverage (logBarrier β constant) 0 ≠ ∞)
    (hchar : ∀ t : ℝ, HasSum (fun y : ℤ =>
      ((rawPrefixOffset positive (2 * H + 1) 0 y).toReal : ℂ) * SchroederAtoms.mode y t)
        (SchroederWalk.stepCharacteristic t ^ prefixSkewSteps positive H)) :
    (∑ r ∈ records.filter (fun r => r.directSidesMiss 0), criticalRadius ^ r.sideSize) ≤
      786432 / (prefixSkewSteps positive H : ℝ) +
        (logWeight β constant 0 + (skewAverage (logBarrier β constant) 0).toReal) /
          (Real.log (2 + (prefixSkewSteps positive H : ℝ))) ^ β := by
  have hsteps : 0 < prefixSkewSteps positive H := by cases positive <;> simp [prefixSkewSteps, hH]
  let p (y : ℤ) : ℂ := (rawPrefixOffset positive (2 * H + 1) 0 y).toReal
  have he (y : ℤ) : ‖p y‖ = (rawPrefixOffset positive (2 * H + 1) 0 y).toReal := by
    simp [p, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hp : Summable (fun y => ‖p y‖) := by
    simp_rw [he]
    exact ENNReal.summable_toReal (by rw [rawPrefixOffset_normalized hroot]; exact ENNReal.one_ne_top)
  refine prefix_survival_le_of_fourier_and_moment records 0 (prefixSkewSteps positive H)
    hsteps p hp hchar (fun y => ?_) hβ hC ?_
  · rw [he]
    exact prefixOffsetMass_le_raw hroot records hdepth 0 y
  · exact finite_logMoment_le_of_barrier (hroot true) records hdepth 0 hC hsuper hfirst

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.prefixMoment_direct
#print axioms SeparableSource.SchroederChildren.prefixMoment_skew
#print axioms SeparableSource.SchroederChildren.prefixMoment_odd_le
#print axioms SeparableSource.SchroederChildren.actual_prefix_survival_of_logBarrier
