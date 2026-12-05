import SchroederOccupationMoments
import SchroederPrefixLaw

/-! The exact direct-level killing factor in terms of the critical occupation
probability of the actual negative-root side tree. -/

noncomputable section
open Filter
open scoped BigOperators Classical ENNReal Topology

namespace SeparableSource.SchroederChildren
open SchroederAtoms

private def missWeight (x : ℤ) (t : FittingTree false) : ℝ≥0∞ :=
  if miss t.1.2.toPerm x then criticalWeight t.1.1 else 0

private def hitWeight (x : ℤ) (t : FittingTree false) : ℝ≥0∞ :=
  if miss t.1.2.toPerm x then 0 else criticalWeight t.1.1

private def missMass (x : ℤ) : ℝ≥0∞ := ∑' t : FittingTree false, missWeight x t

private def hitMass (x : ℤ) : ℝ≥0∞ := ∑' t : FittingTree false, hitWeight x t

private theorem mass_pos : 0 < criticalMass := by
  unfold criticalMass
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private theorem mass_lt_one : criticalMass < 1 := by
  unfold criticalMass
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  linarith

private theorem forest_missWeight (x : ℤ) (l : List (FittingTree false)) :
    (l.map (missWeight x)).prod =
      if ∀ t ∈ l, miss t.1.2.toPerm x then criticalWeight (l.map (fun t => t.1.1)).sum else 0 := by
  induction l with
  | nil => simp [criticalWeight]
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.forall_mem_cons, List.sum_cons, criticalWeight_add]
    by_cases ht : miss t.1.2.toPerm x
    · simp only [missWeight, ht, true_and, if_true]
      split_ifs <;> simp
    · simp [missWeight, ht]

private theorem directSideMiss_pairs (x : ℤ) (p : NonemptyListPair (FittingTree false)) :
    ((rootRecordPairsEquiv true).symm p).directSideMiss x ↔
      (∀ t ∈ p.1.1, miss t.1.2.toPerm x) ∧ ∀ t ∈ p.1.2, miss t.1.2.toPerm x := by
  change (∀ a ∈ (p.1.1.map Subtype.val) ++ (p.1.2.map Subtype.val), miss a.2.toPerm x) ↔ _
  rw [← List.map_append]
  simp only [List.forall_mem_map, List.forall_mem_append]

private theorem directFactor_add_one (x : ℤ) :
    1 + directFactor true x = ((1 - missMass x)⁻¹) ^ 2 := by
  unfold directFactor
  simp only [forall_const]
  rw [← (rootRecordPairsEquiv true).symm.tsum_eq]
  have hterm (p : NonemptyListPair (FittingTree false)) :
      (if ((rootRecordPairsEquiv true).symm p).directSideMiss x then
        criticalWeight ((rootRecordPairsEquiv true).symm p).sideSize else 0) =
          (p.1.1.map (missWeight x)).prod * (p.1.2.map (missWeight x)).prod := by
    rw [directSideMiss_pairs, forest_missWeight, forest_missWeight,
      rootRecordPairsEquiv_symm_sideSize, criticalWeight_add]
    by_cases h₁ : ∀ t ∈ p.1.1, miss t.1.2.toPerm x
    · by_cases h₂ : ∀ t ∈ p.1.2, miss t.1.2.toPerm x
      · rw [if_pos ⟨h₁, h₂⟩, if_pos h₁, if_pos h₂]
        rfl
      · rw [if_neg (fun h => h₂ h.2), if_pos h₁, if_neg h₂, mul_zero]
    · rw [if_neg (fun h => h₁ h.1), if_neg h₁, zero_mul]
  simp_rw [hterm]
  exact tsum_nonempty_list_pairs_add_one (missWeight x)

private theorem miss_add_hit_mass (x : ℤ) : missMass x + hitMass x = ENNReal.ofReal criticalMass := by
  unfold missMass hitMass
  rw [← ENNReal.tsum_add]
  have h (t : FittingTree false) : missWeight x t + hitWeight x t = criticalWeight t.1.1 := by
    unfold missWeight hitWeight
    split_ifs <;> simp
  simp_rw [h]
  exact tsum_fittingTree_weight false

private theorem missMass_le (x : ℤ) : missMass x ≤ ENNReal.ofReal criticalMass :=
  (le_self_add (b := hitMass x)).trans_eq (miss_add_hit_mass x)

private theorem hitMass_le (x : ℤ) : hitMass x ≤ ENNReal.ofReal criticalMass :=
  (le_add_self (b := missMass x)).trans_eq (miss_add_hit_mass x)

private theorem occupation_eq_hitMass (x : ℤ) :
    boltzmannOccupation false x = (hitMass x).toReal / criticalMass := by
  rw [hitMass, ENNReal.tsum_toReal_eq (fun t => by unfold hitWeight; split_ifs <;> simp [criticalWeight]),
    boltzmannOccupation, ← tsum_div_const]
  apply tsum_congr
  intro t
  have hr : 0 ≤ criticalRadius := SeparableSize.radius_bounds.1.le
  unfold hitWeight
  by_cases ht : miss t.1.2.toPerm x <;>
    simp [ht, criticalWeight, boltzmannTreeWeight, ENNReal.toReal_ofReal hr]
  rfl

private theorem missMass_toReal (x : ℤ) :
    (missMass x).toReal = criticalMass * (1 - boltzmannOccupation false x) := by
  have hm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (missMass_le x)
  have hh := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hitMass_le x)
  have he := congrArg ENNReal.toReal (miss_add_hit_mass x)
  rw [ENNReal.toReal_add hm hh, ENNReal.toReal_ofReal mass_pos.le] at he
  rw [occupation_eq_hitMass]
  field_simp [mass_pos.ne']
  linarith

/-- The actual one-step direct killing probability, as a function of its
side-tree occupation input. -/
def killingFromOccupation (u : ℝ) : ℝ :=
  2 - ((1 - criticalMass + criticalMass * u)⁻¹) ^ 2

theorem direct_killing_eq (x : ℤ) :
    1 - (directFactor true x).toReal = killingFromOccupation (boltzmannOccupation false x) := by
  have hm : missMass x ≤ 1 := (missMass_le x).trans (ENNReal.ofReal_le_one.mpr mass_lt_one.le)
  have hd : directFactor true x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (directFactor_le_one (rootRecord_weight_normalized true) true x)
  have he := congrArg ENNReal.toReal (directFactor_add_one x)
  rw [ENNReal.toReal_add ENNReal.one_ne_top hd, ENNReal.toReal_one,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hm ENNReal.one_ne_top,
    ENNReal.toReal_one, missMass_toReal] at he
  unfold killingFromOccupation
  rw [show 1 - criticalMass + criticalMass * boltzmannOccupation false x =
    1 - criticalMass * (1 - boltzmannOccupation false x) by ring]
  linarith

/-- The leading killing coefficient is `2s/(1-s)^3` at vanishing occupation. -/
theorem killingFromOccupation_deriv :
    HasDerivAt killingFromOccupation (2 * criticalMass / (1 - criticalMass) ^ 3) 0 := by
  have hu : HasDerivAt (fun u : ℝ => 1 - criticalMass + criticalMass * u) criticalMass 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul criticalMass).const_add (1 - criticalMass))
  have hn : 1 - criticalMass ≠ 0 := (sub_pos.mpr mass_lt_one).ne'
  have h := ((hu.inv (by simpa using hn)).pow 2).const_sub (2 : ℝ)
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hn]

theorem killingFromOccupation_zero : killingFromOccupation 0 = 0 := by
  have h : (1 - criticalMass) ^ 2 = 1 / 2 := by
    unfold criticalMass
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [killingFromOccupation, mul_zero, add_zero, inv_pow, h]
  norm_num

theorem killingFromOccupation_eventually_ge_linear {b : ℝ}
    (hb : b < 2 * criticalMass / (1 - criticalMass) ^ 3) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, b * u ≤ killingFromOccupation u := by
  have h := killingFromOccupation_deriv.tendsto_slope_zero_right
  filter_upwards [h.eventually_const_le hb, self_mem_nhdsWithin] with u hu hu₀
  change 0 < u at hu₀
  have hu' : b ≤ killingFromOccupation u / u := by
    simpa only [smul_eq_mul, killingFromOccupation_zero, sub_zero, zero_add, div_eq_mul_inv, mul_comm] using hu
  exact (le_div_iff₀ hu₀).1 hu'

theorem killingFromOccupation_mono_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    killingFromOccupation a ≤ killingFromOccupation b := by
  have hd : 0 < 1 - criticalMass + criticalMass * a :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr mass_lt_one) (mul_nonneg mass_pos.le ha)
  have hden : 1 - criticalMass + criticalMass * a ≤ 1 - criticalMass + criticalMass * b := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hab mass_pos.le)
  have hinv := inv_anti₀ hd hden
  unfold killingFromOccupation
  exact sub_le_sub_left (pow_le_pow_left₀ (inv_nonneg.mpr (hd.le.trans hden)) hinv 2) _

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.direct_killing_eq
#print axioms SeparableSource.SchroederChildren.killingFromOccupation_deriv
