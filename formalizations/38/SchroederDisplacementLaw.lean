import SchroederRootLaw
import SchroederWalk
import SchroederInterior

/-!
# Characteristic function of the actual marked skew step

The two ordered lists of side trees give two geometric series. Removing the
empty pair gives the characteristic function for a marked skew root.
-/

noncomputable section
open scoped ENNReal BigOperators ComplexConjugate

namespace SeparableSource.SchroederChildren

open SchroederAtoms (radius criticalMass sideSeries mode characteristic)

private theorem radius_pos : 0 < radius := SeparableSize.radius_bounds.1

private theorem criticalMass_lt_one : criticalMass < 1 := by
  unfold criticalMass
  linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]

private theorem summable_norm_of_ennreal {α : Type*} (w : α → ℂ)
    (h : (∑' a, ENNReal.ofReal ‖w a‖) ≠ ∞) : Summable (fun a => ‖w a‖) := by
  have hs := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top h)
  simpa [ENNReal.ofReal, Real.coe_toNNReal, norm_nonneg] using hs

private theorem fittingTree_norm_summable (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    Summable (fun t : FittingTree s => ‖z ^ t.1.1‖) := by
  apply summable_norm_of_ennreal
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  rw [← tsum_fittingTree_weight s]
  apply ENNReal.tsum_le_tsum (fun a => ?_)
  rw [norm_pow, ← ENNReal.ofReal_pow radius_pos.le]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hz _)

private theorem fittingTree_tsum (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    (∑' t : FittingTree s, z ^ t.1.1) = sideSeries z := by
  let size := fun t : FittingTree s => t.1.1
  let e := Equiv.sigmaFiberEquiv size
  have hs : Summable (fun p => z ^ (e p).1.1) :=
    (fittingTree_norm_summable s hz).of_norm.comp_injective e.injective
  have hsub (n : ℕ) : Summable (fun t : {t : FittingTree s // size t = n} => z ^ t.1.1.1) :=
    (fittingTree_norm_summable s hz).of_norm.comp_injective Subtype.val_injective
  rw [← e.tsum_eq, hs.tsum_sigma' hsub]
  have he (n : ℕ) : (∑' t : {t : FittingTree s // size t = n}, z ^ t.1.1.1) =
      (SchroederLaw.leafCount n : ℂ) * z ^ n := by
    by_cases hn : 0 < n
    · let _ : Fintype {t : FittingTree s // size t = n} := Fintype.ofFinite _
      have hcard : Fintype.card {t : FittingTree s // size t = n} = Nat.smallSchroder n := by
        rw [← Nat.card_eq_fintype_card]
        exact card_fittingTrees_eq_smallSchroder s hn
      simp_rw [show ∀ t : {t : FittingTree s // size t = n}, t.1.1.1 = n from fun t => t.2]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
        SchroederLaw.leafCount, if_neg hn.ne']
    · have hn' : n = 0 := by omega
      subst n
      let _ : IsEmpty {t : FittingTree s // size t = 0} := ⟨fun t => (Nat.ne_of_gt t.1.1.2.size_pos) t.2⟩
      simp [SchroederLaw.leafCount]
  simp_rw [e, Equiv.sigmaFiberEquiv_apply, he]
  exact (SchroederLaw.size_hasSum hz).tsum_eq

private def treeSizeList {s : Bool} (l : List (FittingTree s)) : ℕ :=
  (l.map fun t => t.1.1).sum

private def listWeight {s : Bool} (z : ℂ) (l : List (FittingTree s)) : ℂ := z ^ treeSizeList l

private theorem listWeight_norm_summable (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    Summable (fun l : List (FittingTree s) => ‖listWeight z l‖) := by
  apply summable_norm_of_ennreal
  have hgeom : ((1 - ENNReal.ofReal criticalMass)⁻¹) ≠ ∞ := by
    apply ENNReal.inv_ne_top.mpr
    exact ne_of_gt (tsub_pos_of_lt (by simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr criticalMass_lt_one))
  apply ne_top_of_le_ne_top hgeom
  rw [← tsum_fittingTree_weight s, ← tsum_list_weight]
  apply ENNReal.tsum_le_tsum (fun l => ?_)
  rw [listWeight, norm_pow, ← list_pow_sideSize, ← ENNReal.ofReal_pow radius_pos.le]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hz _)

private theorem listWeight_ofFn (s : Bool) (z : ℂ) (n : ℕ) (f : Fin n → FittingTree s) :
    listWeight z (List.ofFn f) = ∏ j, z ^ (f j).1.1 := by
  unfold listWeight treeSizeList
  rw [list_pow_sideSize, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem tupleWeight_tsum (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) (n : ℕ) :
    (∑' f : Fin n → FittingTree s, ∏ j, z ^ (f j).1.1) = (sideSeries z) ^ n := by
  let w := fun t : FittingTree s => z ^ t.1.1
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    let v := fun f : Fin n → FittingTree s => ∏ j, w (f j)
    have hv : Summable (fun f => ‖v f‖) := by
      simp_rw [v, w, ← listWeight_ofFn]
      exact (listWeight_norm_summable s hz).comp_injective List.ofFn_injective
    have hw : Summable (fun a => ‖w a‖) := fittingTree_norm_summable s hz
    have hpair := (tsum_mul_tsum_of_summable_norm hw hv).symm
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => FittingTree s)).tsum_eq]
    simp_rw [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    change (∑' p : FittingTree s × (Fin n → FittingTree s), w p.1 * v p.2) = _
    rw [hpair, show (∑' a, w a) = sideSeries z from fittingTree_tsum s hz,
      show (∑' f, v f) = sideSeries z ^ n from ih, pow_succ']

private theorem listWeight_tsum (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    (∑' l : List (FittingTree s), listWeight z l) = (1 - sideSeries z)⁻¹ := by
  let e : (Σ n : ℕ, Fin n → FittingTree s) ≃ List (FittingTree s) := List.equivSigmaTuple.symm
  have houter : Summable (fun p => listWeight z (e p)) :=
    (listWeight_norm_summable s hz).of_norm.comp_injective e.injective
  have hfiber (n : ℕ) :
      Summable (fun f : Fin n → FittingTree s => listWeight z (List.ofFn f)) :=
    (listWeight_norm_summable s hz).of_norm.comp_injective List.ofFn_injective
  rw [← e.tsum_eq, houter.tsum_sigma' (f := fun p => listWeight z (e p)) hfiber]
  change (∑' n : ℕ, ∑' f : Fin n → FittingTree s, listWeight z (List.ofFn f)) = _
  refine (tsum_congr (fun n => ?_)).trans
    (tsum_geometric_of_norm_lt_one ((SchroederAtoms.sideSeries_norm_le hz).trans_lt criticalMass_lt_one))
  simp_rw [listWeight_ofFn]
  exact tupleWeight_tsum s hz n

private theorem rootPairWeight_tsum (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    (∑' p : NonemptyListPair (FittingTree (!s)), listWeight z p.1.1 * listWeight (conj z) p.1.2) =
      (1 - sideSeries z)⁻¹ * conj ((1 - sideSeries z)⁻¹) - 1 := by
  classical
  have hz' : ‖conj z‖ ≤ radius := by simpa using hz
  let f := fun p : List (FittingTree (!s)) × List (FittingTree (!s)) =>
    listWeight z p.1 * listWeight (conj z) p.2
  have hfull : Summable f :=
    summable_mul_of_summable_norm (listWeight_norm_summable (!s) hz) (listWeight_norm_summable (!s) hz')
  have hc (l : List (FittingTree (!s))) : listWeight (conj z) l = conj (listWeight z l) := by
    simp [listWeight, map_pow]
  have hsum : (∑' p, f p) = (1 - sideSeries z)⁻¹ * conj ((1 - sideSeries z)⁻¹) := by
    rw [← tsum_mul_tsum_of_summable_norm (listWeight_norm_summable (!s) hz)
      (listWeight_norm_summable (!s) hz'), listWeight_tsum (!s) hz]
    simp_rw [hc, ← Complex.conj_tsum, listWeight_tsum (!s) hz]
  have hsplit : 1 + (∑' p : NonemptyListPair (FittingTree (!s)), f p.1) = ∑' p, f p := by
    let e : NonemptyListPair (FittingTree (!s)) ≃
        ↑(↑({([], [])} : Finset (List (FittingTree (!s)) × List (FittingTree (!s)))) :
          Set (List (FittingTree (!s)) × List (FittingTree (!s))))ᶜ :=
      Equiv.subtypeEquivRight fun p => by simp
    have he := e.tsum_eq (fun p => f p.1)
    change (∑' p : NonemptyListPair (FittingTree (!s)), f p.1) = _ at he
    rw [he]
    simpa [f, listWeight, treeSizeList] using (hfull.sum_add_tsum_compl (s := {([], [])}))
  rw [hsum] at hsplit
  change (∑' p : NonemptyListPair (FittingTree (!s)), f p.1) = _
  linear_combination hsplit

/-- The displacement increment at a skew root is left size minus right size. -/
def RootRecord.displacement {s : Bool} (r : RootRecord s) : ℤ :=
  ((r.before.map Sigma.fst).sum : ℤ) - (r.after.map Sigma.fst).sum

theorem RootRecord.skew_childTarget_eq_add_displacement (r : RootRecord false) (x : ℤ) :
    r.childTarget x = x + r.displacement := by
  change x - ((r.after.map Sigma.fst).sum : ℤ) + (r.before.map Sigma.fst).sum =
    x + (((r.before.map Sigma.fst).sum : ℤ) - (r.after.map Sigma.fst).sum)
  ring

private theorem rootRecordPairs_displacement (s : Bool) (p : NonemptyListPair (FittingTree (!s))) :
    ((rootRecordPairsEquiv s).symm p).displacement =
      (treeSizeList p.1.1 : ℤ) - treeSizeList p.1.2 := by
  change (((p.1.1.map Subtype.val).map Sigma.fst).sum : ℤ) -
    ((p.1.2.map Subtype.val).map Sigma.fst).sum =
      (treeSizeList p.1.1 : ℤ) - treeSizeList p.1.2
  simp [treeSizeList, List.map_map, Function.comp_def]

private theorem phase_product (a b : ℕ) (t : ℝ) :
    ((radius : ℂ) * Complex.exp (Complex.I * t)) ^ a *
      (conj ((radius : ℂ) * Complex.exp (Complex.I * t))) ^ b =
      (radius : ℂ) ^ (a + b) * mode ((a : ℤ) - b) t := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_pow, ← Complex.exp_nat_mul]
  unfold mode
  rw [mul_mul_mul_comm, ← pow_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The actual Boltzmann-weighted skew-root records have the discrete
characteristic used by the signed-walk atom bound. -/
theorem rootRecord_displacement_characteristic (s : Bool) (t : ℝ) :
    HasSum (fun r : RootRecord s => (radius : ℂ) ^ r.sideSize * mode r.displacement t)
      (SchroederWalk.stepCharacteristic t) := by
  let z := (radius : ℂ) * Complex.exp (Complex.I * t)
  have hz : ‖z‖ ≤ radius := by
    change ‖(radius : ℂ) * Complex.exp (Complex.I * t)‖ ≤ radius
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos radius_pos]
  let f := fun r : RootRecord s => (radius : ℂ) ^ r.sideSize * mode r.displacement t
  have hf : Summable (fun r => ‖f r‖) := by
    apply summable_norm_of_ennreal
    simp_rw [f, norm_mul, norm_pow, SchroederAtoms.norm_mode, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos radius_pos, ENNReal.ofReal_pow radius_pos.le]
    rw [rootRecord_weight_normalized s]
    exact ENNReal.one_ne_top
  have hsum : (∑' r, f r) = SchroederWalk.stepCharacteristic t := by
    rw [← (rootRecordPairsEquiv s).symm.tsum_eq]
    have hterm (p : NonemptyListPair (FittingTree (!s))) :
        f ((rootRecordPairsEquiv s).symm p) = listWeight z p.1.1 * listWeight (conj z) p.1.2 := by
      unfold f listWeight
      rw [rootRecordPairsEquiv_symm_sideSize, rootRecordPairs_displacement]
      exact (phase_product _ _ t).symm
    simp_rw [hterm]
    rw [rootPairWeight_tsum s hz, map_inv₀, ← mul_inv, Complex.mul_conj']
    have hb : (criticalMass : ℂ) * characteristic t = sideSeries z := by
      change (criticalMass : ℂ) * (sideSeries z / (criticalMass : ℂ)) = _
      field_simp [Complex.ofReal_ne_zero.mpr (by
        unfold criticalMass
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2] :
          criticalMass ≠ 0)]
    rw [← Complex.ofReal_pow]
    change ((‖1 - sideSeries z‖ ^ 2 : ℝ) : ℂ)⁻¹ - 1 =
      ((1 / ‖1 - (criticalMass : ℂ) * characteristic t‖ ^ 2 - 1 : ℝ) : ℂ)
    rw [hb]
    simp only [one_div, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one]
  rw [← hsum]
  exact hf.of_norm.hasSum

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.rootRecord_displacement_characteristic
