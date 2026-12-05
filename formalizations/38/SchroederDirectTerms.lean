import SchroederDirectPowers
import SchroederArity
import SchroederChildMoment

/-! The local direct toll on an actual tree is a finite sum of marked child selections. -/
noncomputable section
open scoped ENNReal BigOperators Classical
namespace SeparableSource.SchroederChildren

def childCounts (x : ℤ) (t : CanonicalRoot true) : List ℕ :=
  (orderedChildren t).map (fun a => diagonalPointCount a.2.toPerm x)

private theorem sum_child_powers (t : CanonicalRoot true) (x : ℤ) (r : ℕ) :
    (∑ i : Fin (orderedChildren t).length,
      (diagonalPointCount ((orderedChildren t)[i]).2.toPerm x : ℝ≥0∞)^r) =
      (selection [r] (childCounts x t):ℝ≥0∞) := by
  rw [selection_one_order,childCounts,List.map_map,← List.ofFn_getElem_eq_map,List.sum_ofFn]
  push_cast
  simp only [Function.comp_apply,Nat.cast_pow,Fin.getElem_fin]

private theorem directCount_eq_children (t : CanonicalRoot true) (x : ℤ) :
    diagonalPointCount t.1.2.toPerm x = (childCounts x t).sum := by
  have h := pointPowerToll_one_eq_childToll t x
  rw [childToll_pointPower_eq_sum] at h
  simp only [nodeChildTarget,if_true] at h
  rw [sum_child_powers,selection_one_order] at h
  have he : (diagonalPointCount t.1.2.toPerm x:ℝ≥0∞) = ((childCounts x t).sum:ℝ≥0∞) := by
    simpa [pointPowerToll,asFitting] using h
  exact_mod_cast he

abbrev TermList := List (List ℕ × ℕ)

def directTerms : ℕ → TermList
  | 2 => [([1,1],2)]
  | 3 => [([1,2],3),([2,1],3),([1,1,1],6)]
  | 4 => [([1,3],4),([3,1],4),([2,2],6),([1,1,2],12),([1,2,1],12),([2,1,1],12),([1,1,1,1],24)]
  | _ => []

def evalTerms (ls : TermList) (U : List ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  (ls.map (fun p => U p.1 * p.2)).sum

theorem directLocal_eq_terms {r : ℕ} (hr : 2≤r) (hr' : r≤4) (t : CanonicalRoot true) (x : ℤ) :
    localPointSplitToll r true (asFitting t) x =
      evalTerms (directTerms r) (fun rs => selection rs (childCounts x t)) := by
  let ys := childCounts x t
  rw [localPointSplitToll_direct_root,sum_child_powers,directCount_eq_children]
  change (ys.sum:ℝ≥0∞)^r - (selection [r] ys:ℝ≥0∞) = _
  obtain ⟨_,h₂,h₃,h₄⟩ := direct_power_splits ys
  interval_cases r
  all_goals
    rw [← Nat.cast_pow]
    first | rw [h₂] | rw [h₃] | rw [h₄]
    rw [Nat.cast_add,ENNReal.add_sub_cancel_left (by simp)]
    simp only [directTerms,evalTerms,splitTwo,splitThree,splitFour,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ys,add_zero]
    ring

theorem tsum_evalTerms {α : Type*} (w : α → ℝ≥0∞) (U : α → List ℕ → ℝ≥0∞) (ls : TermList) :
    (∑' t, w t * evalTerms ls (U t)) = evalTerms ls (fun rs => ∑' t, w t*U t rs) := by
  induction ls with
  | nil => simp [evalTerms]
  | cons p ls ih =>
    have hc (u : List ℕ → ℝ≥0∞) : evalTerms (p::ls) u = u p.1*p.2 + evalTerms ls u := rfl
    simp_rw [hc,mul_add,← mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_right,ih]

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.directLocal_eq_terms
