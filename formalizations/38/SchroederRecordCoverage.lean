import SchroederRecordCutoff
import SchroederRootLaw

/-! The actual geometric side lists have a finite one-third moment. Together
with their exact normalization, this gives a polynomial cutoff error for
the concrete marked records used in the finite-to-infinite comparison. -/

noncomputable section
open scoped BigOperators ENNReal
open Filter

namespace SeparableSource.SchroederChildren

private def sizeMoment : ℝ≥0∞ := ∑' n : ℕ,
  ENNReal.ofReal ((Nat.smallSchroder n : ℝ) * criticalRadius ^ n * (n : ℝ) ^ (1 / 3 : ℝ))

private theorem sizeMoment_ne_top : sizeMoment ≠ ∞ :=
  summable_criticalSize_thirdMoment.tsum_ofReal_ne_top

private theorem fittingTree_moment (s : Bool) :
    (∑' t : FittingTree s, criticalWeight t.1.1 * thirdPower t.1.1) = sizeMoment := by
  let size := fun t : FittingTree s => t.1.1
  rw [← (Equiv.sigmaFiberEquiv size).tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  have ht : ∀ t : {t : FittingTree s // size t = n},
      thirdPower t.1.1.1 = thirdPower n := fun t => congrArg thirdPower t.2
  change (∑' t : {t : FittingTree s // size t = n},
      criticalWeight t.1.1.1 * thirdPower t.1.1.1) = _
  simp_rw [ht]
  have hweight : (∑' t : {t : FittingTree s // size t = n}, criticalWeight t.1.1.1) =
      ENNReal.ofReal (SchroederLaw.singleMass n * SchroederAtoms.criticalMass) :=
    tsum_fittingTree_weight_by_size s n
  rw [ENNReal.tsum_mul_right, hweight]
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · norm_num [thirdPower, Real.zero_rpow]
  · rw [SchroederLaw.singleMass_eq_fittingTrees s hn, card_fittingTrees_eq_smallSchroder s hn]
    have hm : SchroederAtoms.criticalMass ≠ 0 := by
      unfold SchroederAtoms.criticalMass
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [div_mul_cancel₀ _ hm, thirdPower, ← ENNReal.ofReal_mul' (Real.rpow_nonneg (by positivity) _)]
    rfl

private def tilt : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹ * (1 + sizeMoment)⁻¹

private theorem tilt_ne_zero : tilt ≠ 0 := by
  unfold tilt
  apply mul_ne_zero
  · norm_num
  · exact ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, sizeMoment_ne_top⟩)

private theorem tilt_moment_le : tilt * sizeMoment ≤ (4 : ℝ≥0∞)⁻¹ := by
  have hfin : 1 + sizeMoment ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, sizeMoment_ne_top⟩
  have hpos : 1 + sizeMoment ≠ 0 := by positivity
  have hm : sizeMoment ≤ 1 + sizeMoment := le_add_self
  calc
    _ ≤ tilt * (1 + sizeMoment) := by gcongr
    _ = _ := by rw [tilt, mul_assoc, ENNReal.inv_mul_cancel hpos hfin, mul_one]

private def tiltedTreeWeight {s : Bool} (t : FittingTree s) : ℝ≥0∞ :=
  criticalWeight t.1.1 * (1 + tilt * thirdPower t.1.1)

private theorem tilted_tree_mass_lt_one (s : Bool) :
    (∑' t : FittingTree s, tiltedTreeWeight t) < 1 := by
  have hterm (t : FittingTree s) : tiltedTreeWeight t =
      criticalWeight t.1.1 + tilt * (criticalWeight t.1.1 * thirdPower t.1.1) := by
    unfold tiltedTreeWeight
    ring
  simp_rw [hterm]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, fittingTree_moment]
  have hw : (∑' t : FittingTree s, criticalWeight t.1.1) = ENNReal.ofReal SchroederAtoms.criticalMass :=
    tsum_fittingTree_weight s
  rw [hw]
  have hm : ENNReal.ofReal SchroederAtoms.criticalMass ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h : SchroederAtoms.criticalMass ≤ (2 : ℝ)⁻¹ := by
      unfold SchroederAtoms.criticalMass
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    simpa [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)] using ENNReal.ofReal_le_ofReal h
  refine (add_le_add hm tilt_moment_le).trans_lt ?_
  have htwo : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hfour : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((4 : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [htwo, hfour, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_lt_one]
  norm_num

private theorem forest_score_le {s : Bool} (l : List (FittingTree s)) :
    thirdPower (l.map (fun t => t.1.1)).sum ≤ (l.map (fun t => thirdPower t.1.1)).sum := by
  induction l with
  | nil => norm_num [thirdPower, Real.zero_rpow]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (thirdPower_add_le _ _).trans (add_le_add le_rfl ih)

private theorem forest_tilt_le {s : Bool} (l : List (FittingTree s)) :
    (l.map (fun t => criticalWeight t.1.1)).prod *
        (1 + tilt * (l.map (fun t => thirdPower t.1.1)).sum) ≤ (l.map tiltedTreeWeight).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, tiltedTreeWeight] at ⊢
    let u := thirdPower a.1.1
    let v := (l.map (fun t => thirdPower t.1.1)).sum
    have hsub : 1 + tilt * (u + v) ≤ (1 + tilt * u) * (1 + tilt * v) := by
      have h : (1 + tilt * u) * (1 + tilt * v) =
          (1 + tilt * (u + v)) + (tilt * u) * (tilt * v) := by ring
      rw [h]
      exact le_self_add
    calc
      _ ≤ (criticalWeight a.1.1 * (l.map (fun t => criticalWeight t.1.1)).prod) *
            ((1 + tilt * u) * (1 + tilt * v)) := by gcongr
      _ = (criticalWeight a.1.1 * (1 + tilt * u)) *
            ((l.map (fun t => criticalWeight t.1.1)).prod * (1 + tilt * v)) := by ac_rfl
      _ ≤ _ := by gcongr

private theorem root_tilt_le (s : Bool) (r : RootRecord s) :
    let p := rootRecordPairsEquiv s r
    tilt * (criticalWeight r.sideSize * thirdPower r.sideSize) ≤
      (p.1.1.map tiltedTreeWeight).prod * (p.1.2.map tiltedTreeWeight).prod := by
  dsimp only
  let p := rootRecordPairsEquiv s r
  let l := p.1.1 ++ p.1.2
  have hs : r.sideSize = (l.map (fun t => t.1.1)).sum := by
    simpa only [l, List.map_append, List.sum_append] using rootRecordPairsEquiv_sideSize s r
  have hw : criticalWeight r.sideSize = (l.map (fun t => criticalWeight t.1.1)).prod := by
    rw [hs]
    exact list_pow_sideSize (ENNReal.ofReal criticalRadius) (fun t => t.1.1) l
  have hscore : thirdPower r.sideSize ≤ (l.map (fun t => thirdPower t.1.1)).sum :=
    hs.symm ▸ forest_score_le l
  calc
    _ = criticalWeight r.sideSize * (tilt * thirdPower r.sideSize) := by ac_rfl
    _ ≤ (l.map (fun t => criticalWeight t.1.1)).prod *
          (1 + tilt * (l.map (fun t => thirdPower t.1.1)).sum) := by
      rw [hw]
      have hscaled : tilt * thirdPower r.sideSize ≤
          tilt * (l.map (fun t => thirdPower t.1.1)).sum := by gcongr
      have hcharge := hscaled.trans (le_add_self (b := (1 : ℝ≥0∞)))
      gcongr
    _ ≤ (l.map tiltedTreeWeight).prod := forest_tilt_le l
    _ = _ := by simp [l, p, List.map_append, List.prod_append]

/-- The actual one-level marked-record size has finite one-third moment. -/
theorem root_record_moment_ne_top (s : Bool) :
    (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≠ ∞ := by
  let w := fun t : FittingTree (!s) => tiltedTreeWeight t
  let v := ∑' l : List (FittingTree (!s)), (l.map w).prod
  have hv : v ≠ ∞ := by
    change (∑' l : List (FittingTree (!s)), (l.map w).prod) ≠ ∞
    rw [tsum_list_weight, ENNReal.inv_ne_top]
    exact (tsub_pos_iff_lt.mpr (tilted_tree_mass_lt_one (!s))).ne'
  have hsum : tilt * (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ v * v := by
    rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' r : RootRecord s, (((rootRecordPairsEquiv s r).1.1.map w).prod *
          ((rootRecordPairsEquiv s r).1.2.map w).prod) := ENNReal.tsum_le_tsum (root_tilt_le s)
      _ ≤ ∑' p : List (FittingTree (!s)) × List (FittingTree (!s)),
          (p.1.map w).prod * (p.2.map w).prod := ENNReal.tsum_comp_le_tsum_of_injective
            (Subtype.val_injective.comp (rootRecordPairsEquiv s).injective) _
      _ = _ := tsum_pair_weight (fun l : List (FittingTree (!s)) => (l.map w).prod)
        (fun l : List (FittingTree (!s)) => (l.map w).prod)
  intro htop
  rw [htop, ENNReal.mul_top tilt_ne_zero] at hsum
  exact ENNReal.mul_ne_top hv hv (top_unique hsum)

private def recordMomentBound : ℝ≥0∞ :=
  (∑' r : RootRecord false, criticalWeight r.sideSize * thirdPower r.sideSize) +
    (∑' r : RootRecord true, criticalWeight r.sideSize * thirdPower r.sideSize)

private theorem recordMomentBound_ne_top : recordMomentBound ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨root_record_moment_ne_top false, root_record_moment_ne_top true⟩

private theorem recordMomentBound_ge (s : Bool) :
    (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ recordMomentBound := by
  cases s
  · exact le_self_add
  · exact le_add_self

def criticalPrefixDepth (n : ℕ) : ℕ := 2 * Nat.floor ((n : ℝ) ^ (1 / 4 : ℝ)) + 1

def criticalCutoffRecords (s : Bool) (n : ℕ) : Finset (SpineRecord s) :=
  cutoffRecords rootRecord_weight_normalized s (criticalPrefixDepth n) (n / 4)

def criticalCutoffConstant : ℝ := 3 * (4 : ℝ) ^ (1 / 3 : ℝ) * recordMomentBound.toReal

theorem criticalCutoffConstant_nonneg : 0 ≤ criticalCutoffConstant := by
  unfold criticalCutoffConstant
  positivity

theorem mem_criticalCutoffRecords (s : Bool) (n : ℕ) (r : SpineRecord s) :
    r ∈ criticalCutoffRecords s n ↔ r.depth = criticalPrefixDepth n ∧ r.sideSize ≤ n / 4 :=
  mem_cutoffRecords rootRecord_weight_normalized s (criticalPrefixDepth n) (n / 4) r

/-- The discarded critical probability is `O(n^(-1/12))` for the actual
records of odd depth `2 * ⌊n^(1/4)⌋ + 1` and side total at most `n / 4`. -/
theorem criticalCutoffRecords_coverage : ∀ᶠ n : ℕ in atTop, ∀ s : Bool,
    1 - criticalCutoffConstant * sizeError (1 / 12) n ≤
      ∑ r ∈ criticalCutoffRecords s n, criticalRadius ^ r.sideSize := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro s
  have hle : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hf := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 4 : ℝ))
  have hh : (criticalPrefixDepth n : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    unfold criticalPrefixDepth
    push_cast
    linarith
  exact cutoffRecords_polynomial_coverage rootRecord_weight_normalized recordMomentBound_ne_top
    recordMomentBound_ge s hn hh

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.root_record_moment_ne_top
#print axioms SeparableSource.SchroederChildren.criticalCutoffRecords_coverage
