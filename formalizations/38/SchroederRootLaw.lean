import SchroederLaw

/-!
# Normalization of the actual marked Schröder root law

A marked root contains two ordered lists of admissible side trees with the
empty pair removed. Summing the products of the side weights gives the
critical mass of the root record.
-/

noncomputable section
open scoped ENNReal BigOperators

namespace SeparableSource.SchroederChildren

open SchroederAtoms (radius criticalMass)

abbrev NonemptyListPair (α : Type*) :=
  {p : List α × List α // p ≠ ([], [])}

private theorem child_fits {s : Bool} {t : PackedTree} :
    Fits (!s) t ↔ t.2.leftIndecomposable ∧ rootKind t.2 ≠ some s := by
  cases s <;> cases h : rootKind t.2 <;> simp [Fits, h]

private def rootPairs {s : Bool} (r : RootRecord s) : NonemptyListPair (FittingTree (!s)) := by
  let before := r.before.attachWith _ (fun t ht => child_fits.2 (r.alternating t (List.mem_append_left _ ht)))
  let after := r.after.attachWith _ (fun t ht => child_fits.2 (r.alternating t (List.mem_append_right _ ht)))
  refine ⟨(before, after), ?_⟩
  intro he
  have hb : r.before = [] := List.attachWith_eq_nil_iff.mp (congrArg Prod.fst he)
  have ha : r.after = [] := List.attachWith_eq_nil_iff.mp (congrArg Prod.snd he)
  exact r.hasSide.elim (fun h => h hb) (fun h => h ha)

private def rootOfPairs {s : Bool} (p : NonemptyListPair (FittingTree (!s))) : RootRecord s where
  before := p.1.1.map Subtype.val
  after := p.1.2.map Subtype.val
  hasSide := by
    by_contra! he
    exact p.2 (Prod.ext (List.map_eq_nil_iff.mp he.1) (List.map_eq_nil_iff.mp he.2))
  alternating := by
    intro t ht
    rw [← List.map_append] at ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact child_fits.mp u.2

private theorem rootOfPairs_left {s : Bool} (r : RootRecord s) : rootOfPairs (rootPairs r) = r := by
  cases r
  simp [rootOfPairs, rootPairs]

private theorem rootOfPairs_right {s : Bool} (p : NonemptyListPair (FittingTree (!s))) :
    rootPairs (rootOfPairs p) = p := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · apply List.map_injective_iff.mpr Subtype.val_injective
    simp [rootPairs, rootOfPairs]
  · apply List.map_injective_iff.mpr Subtype.val_injective
    simp [rootPairs, rootOfPairs]

/-- The actual root records are exactly the nonempty pairs of lists of
admissible side trees for that root sign. -/
def rootRecordPairsEquiv (s : Bool) : RootRecord s ≃ NonemptyListPair (FittingTree (!s)) where
  toFun := rootPairs
  invFun := rootOfPairs
  left_inv := rootOfPairs_left
  right_inv := rootOfPairs_right

theorem rootRecordPairsEquiv_sideSize (s : Bool) (r : RootRecord s) :
    let p := rootRecordPairsEquiv s r
    r.sideSize = (p.1.1.map (fun t => t.1.1)).sum + (p.1.2.map (fun t => t.1.1)).sum := by
  simp [rootRecordPairsEquiv, rootPairs, RootRecord.sideSize]

theorem rootRecordPairsEquiv_symm_sideSize (s : Bool) (p : NonemptyListPair (FittingTree (!s))) :
    ((rootRecordPairsEquiv s).symm p).sideSize =
      (p.1.1.map (fun t => t.1.1)).sum + (p.1.2.map (fun t => t.1.1)).sum := by
  simpa using rootRecordPairsEquiv_sideSize s ((rootRecordPairsEquiv s).symm p)

theorem tsum_pair_weight {α β : Type*} (w : α → ℝ≥0∞) (v : β → ℝ≥0∞) :
    (∑' p : α × β, w p.1 * v p.2) = (∑' a, w a) * ∑' b, v b := by
  rw [ENNReal.tsum_prod' (f := fun p => w p.1 * v p.2)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem tsum_tuple_weight {α : Type*} (w : α → ℝ≥0∞) (n : ℕ) :
    (∑' f : Fin n → α, ∏ j, w (f j)) = (∑' a, w a) ^ n := by
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).tsum_eq]
    simp_rw [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_pair_weight w (fun (f : Fin n → α) => ∏ j, w (f j)), ih, pow_succ']

/-- The product weights of all finite words have the geometric total mass. -/
theorem tsum_list_weight {α : Type*} (w : α → ℝ≥0∞) :
    (∑' l : List α, (l.map w).prod) = (1 - ∑' a, w a)⁻¹ := by
  rw [← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma']
  refine (tsum_congr fun n => ?_).trans (ENNReal.tsum_geometric _)
  change (∑' f : Fin n → α, (List.map w (List.ofFn f)).prod) = _
  simp_rw [List.map_ofFn, List.prod_ofFn]
  exact tsum_tuple_weight w n

theorem list_pow_sideSize {M α : Type*} [Monoid M] (q : M) (size : α → ℕ) (l : List α) :
    q ^ (l.map size).sum = (l.map (fun a => q ^ size a)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [pow_add, ih]

private theorem norm_radius_nonneg : 0 ≤ radius := SeparableSize.radius_bounds.1.le

private theorem mass_sqrt_square : (1 - criticalMass) ^ 2 = 1 / 2 := by
  unfold criticalMass
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem mass_pos : 0 < criticalMass := by
  unfold criticalMass
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem tsum_fittingTree_weight_by_size (s : Bool) (n : ℕ) :
    (∑' t : {t : FittingTree s // t.1.1 = n}, (ENNReal.ofReal radius) ^ t.1.1.1) =
      ENNReal.ofReal (SchroederLaw.singleMass n * criticalMass) := by
  by_cases hn : 0 < n
  · let _ : Fintype {t : FittingTree s // t.1.1 = n} := Fintype.ofFinite _
    have hcard : Fintype.card {t : FittingTree s // t.1.1 = n} = Nat.smallSchroder n := by
      rw [← Nat.card_eq_fintype_card]
      exact card_fittingTrees_eq_smallSchroder s hn
    simp_rw [show ∀ t : {t : FittingTree s // t.1.1 = n}, t.1.1.1 = n from fun t => t.2]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      SchroederLaw.singleMass_eq_fittingTrees s hn, card_fittingTrees_eq_smallSchroder s hn,
      div_mul_cancel₀ _ mass_pos.ne', ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow norm_radius_nonneg]
  · have hn' : n = 0 := by omega
    subst n
    let _ : IsEmpty {t : FittingTree s // t.1.1 = 0} := ⟨fun t => (Nat.ne_of_gt t.1.1.2.size_pos) t.2⟩
    rw [tsum_empty]
    change (0 : ℝ≥0∞) =
      ENNReal.ofReal ((SchroederLaw.leafCount 0 : ℝ) * radius ^ 0 / criticalMass * criticalMass)
    simp [SchroederLaw.leafCount]

theorem tsum_fittingTree_weight (s : Bool) :
    (∑' t : FittingTree s, (ENNReal.ofReal radius) ^ t.1.1) = ENNReal.ofReal criticalMass := by
  let size := fun t : FittingTree s => t.1.1
  rw [← (Equiv.sigmaFiberEquiv size).tsum_eq, ENNReal.tsum_sigma']
  have h : Summable (fun n => SchroederLaw.singleMass n * criticalMass) :=
    SchroederLaw.singleMass_summable.mul_right _
  simp_rw [Equiv.sigmaFiberEquiv_apply, size, tsum_fittingTree_weight_by_size]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (SchroederLaw.singleMass_nonneg n) mass_pos.le) h,
    tsum_mul_right, SchroederLaw.singleMass_normalized.tsum_eq, one_mul]

theorem tsum_nonempty_list_pairs_add_one {α : Type*} (w : α → ℝ≥0∞) :
    1 + (∑' p : NonemptyListPair α, (p.1.1.map w).prod * (p.1.2.map w).prod) =
      ((1 - ∑' t, w t)⁻¹) ^ 2 := by
  classical
  let f := fun p : List α × List α => (p.1.map w).prod * (p.2.map w).prod
  have hsplit : 1 + (∑' p : NonemptyListPair α, f p.1) = ∑' p, f p := by
    let e : NonemptyListPair α ≃ ↑(↑({([], [])} : Finset (List α × List α)) : Set (List α × List α))ᶜ :=
      Equiv.subtypeEquivRight fun p => by simp
    have he := e.tsum_eq (fun p => f p.1)
    change (∑' p : NonemptyListPair α, f p.1) = _ at he
    rw [he]
    simpa only [Finset.sum_singleton, f, List.map_nil, List.prod_nil, one_mul] using
      ENNReal.sum_add_tsum_compl {([], [])} f
  have hprod : (∑' p : List α × List α, f p) = ((1 - ∑' t, w t)⁻¹) ^ 2 := by
    rw [pow_two, ← tsum_list_weight w, ← tsum_pair_weight]
  rw [hprod] at hsplit
  exact hsplit

private theorem geometric_mass_sq : ((1 - ENNReal.ofReal criticalMass)⁻¹) ^ 2 = 2 := by
  have h : 0 < 1 - criticalMass := by
    unfold criticalMass
    have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    linarith
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 mass_pos.le, ← ENNReal.ofReal_inv_of_pos h,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr h.le), inv_pow, mass_sqrt_square]
  norm_num

/-- The Boltzmann weight of all marked root records of a specified sign is
one. Each record uses the product of the critical weights of its side trees. -/
theorem rootRecord_weight_normalized (s : Bool) :
    (∑' r : RootRecord s, (ENNReal.ofReal radius) ^ r.sideSize) = 1 := by
  rw [← (rootRecordPairsEquiv s).symm.tsum_eq]
  simp_rw [rootRecordPairsEquiv_symm_sideSize, pow_add, list_pow_sideSize]
  have h := tsum_nonempty_list_pairs_add_one (fun t : FittingTree (!s) => (ENNReal.ofReal radius) ^ t.1.1)
  rw [tsum_fittingTree_weight, geometric_mass_sq] at h
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (h.trans (by norm_num : (2 : ℝ≥0∞) = 1 + 1))

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.rootRecordPairsEquiv
#print axioms SeparableSource.SchroederChildren.tsum_list_weight
#print axioms SeparableSource.SchroederChildren.rootRecord_weight_normalized
