import SchroederPointPowerGreen
import SchroederDirectTerms
import SchroederDirectMean

/-! Expected direct split tolls for the actual random separable permutation. -/
noncomputable section
open scoped BigOperators Classical ENNReal
namespace SeparableSource.SchroederChildren

private theorem family_point_weights (n : ℕ) (f : Fin (n+2) → FittingTree false) :
    ENNReal.ofReal (boltzmannTreeWeight (asFitting (directFamilyEquiv ⟨n,f⟩))) =
      ENNReal.ofReal SchroederAtoms.criticalMass^(n+1) * ((List.ofFn f).map actualChildWeight).prod := by
  have hs : 0≤SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),Real.sqrt_nonneg 2]
  change ENNReal.ofReal (SchroederAtoms.radius ^ (directFamilyEquiv ⟨n,f⟩).1.1 / SchroederAtoms.criticalMass) = _
  rw [directFamily_real_weight,ENNReal.ofReal_mul (pow_nonneg hs _),ENNReal.ofReal_pow hs,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => boltzmannTreeWeight_nonneg (f i)),List.map_ofFn,List.prod_ofFn]
  rfl

private theorem family_point_counts (n : ℕ) (f : Fin (n+2) → FittingTree false) (x : ℤ) :
    childCounts x (directFamilyEquiv ⟨n,f⟩) =
      (List.ofFn f).map (fun t => diagonalPointCount t.1.2.toPerm x) := by
  have hc : orderedChildren (directFamilyEquiv ⟨n,f⟩) = (List.ofFn f).map Subtype.val :=
    directFamily_children n f
  simp only [childCounts,hc,List.map_map]
  rfl

theorem root_selection_mean (rs : List ℕ) (x : ℤ) :
    (∑' t : CanonicalRoot true, ENNReal.ofReal (boltzmannTreeWeight (asFitting t)) *
       (selection rs (childCounts x t):ℝ≥0∞)) = directSelectedMean rs x := by
  unfold directSelectedMean
  rw [← directFamilyEquiv.tsum_eq,ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro f
  rw [family_point_weights,family_point_counts]
  change _ = ENNReal.ofReal SchroederAtoms.criticalMass^(n+1) *
     markedProduct actualChildWeight (fun t : FittingTree false => (diagonalPointCount t.1.2.toPerm x : ℝ≥0∞)) rs (List.ofFn f)
  rw [markedProduct_eq_selection,mul_assoc]

theorem directPointSplitMean_eq_terms {r : ℕ} (hr : 2≤r) (hr' : r≤4) (x : ℤ) :
    directPointSplitMean r x = evalTerms (directTerms r) (fun rs =>
      ENNReal.ofReal (SchroederAtoms.criticalMass^(rs.length-1)/(1-SchroederAtoms.criticalMass)^(rs.length+1)) *
        orderMoments actualChildWeight (actualChildHits x) rs) := by
  unfold directPointSplitMean
  simp_rw [directLocal_eq_terms hr hr']
  rw [tsum_evalTerms]
  simp_rw [root_selection_mean]
  unfold evalTerms
  congr 1
  apply List.map_congr_left
  intro p hp
  have hp' : 2≤p.1.length := by
    have hall : (directTerms r).all (fun q => decide (2 ≤ q.1.length)) = true := by
      interval_cases r <;> decide
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)
  exact congrArg (fun z : ℝ≥0∞ => z * (p.2 : ℝ≥0∞)) (directSelectedMean_eq p.1 hp' x)

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.directPointSplitMean_eq_terms
