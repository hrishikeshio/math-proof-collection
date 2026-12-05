import SchroederDirectPowers

/-! Critical direct-root arities sum the marked-child monomials exactly. -/
noncomputable section
open scoped ENNReal BigOperators
namespace SeparableSource.SchroederChildren

private theorem omit_zero_prefix (f : ℕ → ℝ≥0∞) (m : ℕ) (hz : ∀ j < m, f j=0) :
    ∑' j, f j = ∑' j, f (j+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih (fun j hj => hz j (by omega)),tsum_eq_zero_add' (f:=fun j => f (j+m)) ENNReal.summable]
    simp only [zero_add,hz m (by omega)]
    apply tsum_congr
    intro j
    congr 1
    omega

theorem two_or_more_arity_sum {s : ℝ} (hs : 0<s) (hs' : s<1) (k : ℕ) (hk : 2≤k) :
    (∑' n : ℕ, ENNReal.ofReal s^(n+1) * ((n+2).choose k : ℝ≥0∞)) =
      ENNReal.ofReal (s^(k-1)/(1-s)^(k+1)) := by
  let f (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal s^(n+1)*((n+2).choose k : ℝ≥0∞)
  change ∑' n, f n = _
  have hz : ∀ n<k-2, f n=0 := by
    intro n hn'
    simp [f,Nat.choose_eq_zero_of_lt (show n+2<k by omega)]
  rw [omit_zero_prefix f (k-2) hz, ← critical_arity_coefficient hs hs' k (by omega)]
  let g (j : ℕ) : ℝ := ((j+k).choose k:ℝ)*s^(j+k-1)
  have hsum : Summable g := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one k (r:=s) (by simpa [Real.norm_eq_abs,abs_of_pos hs] using hs')).summable.mul_right (s^(k-1))
    refine h.congr fun j => ?_
    dsimp [g]
    rw [show j+k-1=j+(k-1) by omega,pow_add]
    ring
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum]
  apply tsum_congr
  intro j
  dsimp [f]
  rw [show j+(k-2)+1=j+k-1 by omega,show j+(k-2)+2=j+k by omega]
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hs.le]
  simp [mul_comm]

def directSelectedMean (rs : List ℕ) (x : ℤ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal SchroederAtoms.criticalMass^(n+1) *
    ∑' t : Fin (n+2) → FittingTree false, markedProduct actualChildWeight (actualChildHits x) rs (List.ofFn t)

theorem directSelectedMean_eq (rs : List ℕ) (hrs : 2≤rs.length) (x : ℤ) :
    directSelectedMean rs x =
      ENNReal.ofReal (SchroederAtoms.criticalMass^(rs.length-1) /
        (1-SchroederAtoms.criticalMass)^(rs.length+1)) * orderMoments actualChildWeight (actualChildHits x) rs := by
  have hs : 0<SchroederAtoms.criticalMass ∧ SchroederAtoms.criticalMass<1 := by
    unfold SchroederAtoms.criticalMass
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),Real.sqrt_pos.2 (by norm_num : 0<(2:ℝ))]
  unfold directSelectedMean
  simp_rw [marked_actual_children,← mul_assoc,ENNReal.tsum_mul_right,two_or_more_arity_sum hs.1 hs.2 _ hrs]

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.directSelectedMean_eq
