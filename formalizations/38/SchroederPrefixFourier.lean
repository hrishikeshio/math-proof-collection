import SchroederPrefixLaw
import SchroederDisplacementLaw

/-! Push forward the normalized law on actual marked records to offsets,
then multiply the characteristic factors of its skew roots. -/

noncomputable section
open scoped ENNReal

namespace SeparableSource.SchroederChildren

open SchroederAtoms (mode)

private theorem mode_add (x y : ℤ) (t : ℝ) : mode (x + y) t = mode x t * mode y t := by
  unfold mode
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private theorem bottomTarget_add {s : Bool} (r : SpineRecord s) (x y : ℤ) :
    r.bottomTarget (x + y) = x + r.bottomTarget y := by
  induction r generalizing y with
  | stop => rfl
  | @step s root tail ih =>
    have hr : root.childTarget (x + y) = x + root.childTarget y := by
      cases s
      · simp only [RootRecord.skew_childTarget_eq_add_displacement, add_assoc]
      · rfl
    simp only [SpineRecord.bottomTarget, hr, ih]

private def layerTerm {s : Bool} {h : ℕ} (x : ℤ) (t : ℝ) (r : Layer s h) : ℂ :=
  ((criticalWeight r.1.sideSize).toReal : ℂ) * mode (r.1.bottomTarget x) t

private theorem layerTerm_summable (s : Bool) (h : ℕ) (x : ℤ) (t : ℝ) :
    Summable (layerTerm (s := s) (h := h) x t) := by
  have hs := ENNReal.summable_toReal (f := fun r : Layer s h => criticalWeight r.1.sideSize)
    (by rw [layer_normalized rootRecord_weight_normalized]; exact ENNReal.one_ne_top)
  have hn : Summable (fun r : Layer s h => ‖layerTerm x t r‖) := by
    simpa only [layerTerm, norm_mul, SchroederAtoms.norm_mode, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hs
  exact hn.of_norm

private def prefixChar (s : Bool) (h : ℕ) (x : ℤ) (t : ℝ) : ℂ := ∑' r : Layer s h, layerTerm x t r

private theorem criticalWeight_power (n : ℕ) :
    ((criticalWeight n).toReal : ℂ) = (SchroederAtoms.radius : ℂ) ^ n := by
  have hr : 0 ≤ SchroederAtoms.radius := SeparableSize.radius_bounds.1.le
  rw [criticalWeight, show criticalRadius = SchroederAtoms.radius from rfl,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Complex.ofReal_pow]

private theorem root_mass (s : Bool) : (∑' r : RootRecord s,
    (SchroederAtoms.radius : ℂ) ^ r.sideSize) = 1 := by
  simp_rw [← criticalWeight_power]
  have h : (∑' r : RootRecord s, criticalWeight r.sideSize) = 1 := rootRecord_weight_normalized s
  rw [← Complex.ofReal_tsum, ← ENNReal.tsum_toReal_eq (fun r => by simp [criticalWeight]),
    h, ENNReal.toReal_one, Complex.ofReal_one]

private theorem prefixChar_zero (s : Bool) (x : ℤ) (t : ℝ) :
    prefixChar s 0 x t = mode x t := by
  unfold prefixChar
  rw [tsum_eq_single (⟨.stop s, rfl⟩ : Layer s 0)]
  · simp [layerTerm, SpineRecord.bottomTarget, SpineRecord.sideSize, criticalWeight]
  · rintro ⟨r, hr⟩ hne
    cases r with
    | stop _ => exact False.elim (hne rfl)
    | step root tail => simp [SpineRecord.depth] at hr

private theorem prefixChar_direct (h : ℕ) (x : ℤ) (t : ℝ) :
    prefixChar true (h + 1) x t = prefixChar false h x t := by
  let e := nextLayer true h
  have hs : Summable (fun p : RootRecord true × Layer false h => layerTerm x t (e p)) :=
    (layerTerm_summable true (h + 1) x t).comp_injective e.injective
  unfold prefixChar
  rw [← e.tsum_eq]
  change (∑' p : RootRecord true × Layer false h, layerTerm x t (e p)) = _
  rw [hs.tsum_prod]
  have hp (r : RootRecord true) (v : Layer false h) :
      layerTerm x t (e (r, v)) = (SchroederAtoms.radius : ℂ) ^ r.sideSize * layerTerm x t v := by
    change ((criticalWeight (r.sideSize + v.1.sideSize)).toReal : ℂ) * mode (v.1.bottomTarget x) t = _
    rw [layerTerm, criticalWeight_power, criticalWeight_power, pow_add, mul_assoc]
  simp_rw [hp, tsum_mul_left, tsum_mul_right, root_mass, one_mul]

private theorem prefixChar_skew (h : ℕ) (x : ℤ) (t : ℝ) :
    prefixChar false (h + 1) x t = SchroederWalk.stepCharacteristic t * prefixChar true h x t := by
  let e := nextLayer false h
  have hs : Summable (fun p : RootRecord false × Layer true h => layerTerm x t (e p)) :=
    (layerTerm_summable false (h + 1) x t).comp_injective e.injective
  unfold prefixChar
  rw [← e.tsum_eq]
  change (∑' p : RootRecord false × Layer true h, layerTerm x t (e p)) = _
  rw [hs.tsum_prod]
  have hp (r : RootRecord false) (v : Layer true h) :
      layerTerm x t (e (r, v)) = ((SchroederAtoms.radius : ℂ) ^ r.sideSize * mode r.displacement t) *
        layerTerm x t v := by
    change ((criticalWeight (r.sideSize + v.1.sideSize)).toReal : ℂ) *
      mode (v.1.bottomTarget (r.childTarget x)) t = _
    rw [r.skew_childTarget_eq_add_displacement, add_comm x, bottomTarget_add, mode_add,
      layerTerm, criticalWeight_power, criticalWeight_power, pow_add]
    ring
  simp_rw [hp, tsum_mul_left, tsum_mul_right, (rootRecord_displacement_characteristic false t).tsum_eq]

private theorem prefixChar_odd (s : Bool) (H : ℕ) (t : ℝ) :
    prefixChar s (2 * H + 1) 0 t = SchroederWalk.stepCharacteristic t ^ prefixSkewSteps s H := by
  have hh (b : ℕ) (hb : b ≤ 1) (H : ℕ) :
      prefixChar true (2 * H + b) 0 t = SchroederWalk.stepCharacteristic t ^ H := by
    induction H with
    | zero =>
      simp only [mul_zero, zero_add, pow_zero]
      have he : b = 0 ∨ b = 1 := by omega
      obtain rfl | rfl := he
      · simp [prefixChar_zero, mode]
      · rw [show (1 : ℕ) = 0 + 1 by rfl, prefixChar_direct, prefixChar_zero]
        simp [mode]
    | succ H ih =>
      rw [show 2 * (H + 1) + b = (2 * H + b + 1) + 1 by omega, prefixChar_direct,
        prefixChar_skew, ih, pow_succ']
  cases s
  · rw [prefixChar_skew, prefixSkewSteps, if_neg (by decide), pow_succ']
    simpa only [add_zero] using congrArg (SchroederWalk.stepCharacteristic t * ·) (hh 0 (by decide) H)
  · exact hh 1 (by decide) H

private theorem rawPrefixOffset_fiber (s : Bool) (h : ℕ) (x y : ℤ) :
    rawPrefixOffset s h x y = ∑' r : {r : Layer s h // r.1.bottomTarget x = y},
      criticalWeight r.1.1.sideSize := by
  rw [rawPrefixOffset, prefixMoment]
  let A : Set (Layer s h) := {r | r.1.bottomTarget x = y}
  change _ = ∑' r : A, (fun (v : Layer s h) => criticalWeight v.1.sideSize) r.1
  rw [tsum_subtype A (fun v : Layer s h => criticalWeight v.1.sideSize)]
  apply tsum_congr
  intro r
  by_cases hr : r.1.bottomTarget x = y <;> simp [A, offsetWeight, Set.indicator, hr]

theorem rawPrefixOffset_characteristic (positive : Bool) (H : ℕ) (t : ℝ) :
    HasSum (fun y : ℤ => ((rawPrefixOffset positive (2 * H + 1) 0 y).toReal : ℂ) * mode y t)
      (SchroederWalk.stepCharacteristic t ^ prefixSkewSteps positive H) := by
  let layer := Layer positive (2 * H + 1)
  let target (r : layer) := r.1.bottomTarget 0
  have hs := (layerTerm_summable positive (2 * H + 1) 0 t).hasSum.tsum_fiberwise target
  have he (y : ℤ) : (∑' r : target ⁻¹' {y}, layerTerm 0 t r.1) =
      ((rawPrefixOffset positive (2 * H + 1) 0 y).toReal : ℂ) * mode y t := by
    have ht (r : target ⁻¹' {y}) : r.1.1.bottomTarget 0 = y := r.2
    simp_rw [layerTerm, ht, tsum_mul_right]
    rw [rawPrefixOffset_fiber, ENNReal.tsum_toReal_eq (fun r => by simp [criticalWeight]),
      Complex.ofReal_tsum]
    rfl
  simp_rw [he] at hs
  rw [← prefixChar_odd]
  exact hs

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.rawPrefixOffset_characteristic
