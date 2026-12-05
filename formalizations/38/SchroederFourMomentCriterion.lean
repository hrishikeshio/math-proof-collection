import SchroederOccupationCriterion
import SchroederKillingFromOccupation

/-! Transfer four actual distant-diagonal point moments to Cowan's conjectures. -/
noncomputable section
open Filter Topology
namespace SeparableSource.SchroederChildren

def diagonalScale (n : ℕ) : ℝ := Real.sqrt n * Real.log (2+n:ℝ)
def killingSlope : ℝ := 2*SchroederAtoms.criticalMass/(1-SchroederAtoms.criticalMass)^3
def occupationMomentConstant : ℝ := 4*Real.pi*SchroederSkewTail.skewTailCoefficient/killingSlope

private theorem killingSlope_pos : 0<killingSlope := by
  have h₁ : 0<SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ)), Real.sqrt_nonneg 2]
  have h₂ : 0<1-SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    linarith [Real.sqrt_pos.2 (by norm_num : 0<(2:ℝ))]
  unfold killingSlope
  positivity

private theorem diagonalScale_tendsto : Tendsto diagonalScale atTop atTop := by
  apply (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
  apply Real.tendsto_log_atTop.comp
  exact tendsto_atTop_mono (fun n : ℕ => by change (n:ℝ)≤2+n; linarith) tendsto_natCast_atTop_atTop

theorem occupation_moments_imply_killing (x : ℕ → ℤ) (scale : ℕ → ℝ)
    (hsum : ∀ n r : ℕ, 1 ≤ r → r ≤ 4 → Summable (weightedPointPower (s:=false) (x n) (scale n) r))
    (hm : ∀ r : ℕ, 1≤r → r≤4 → Tendsto
      (fun n => diagonalScale n * boltzmannPointMoment false (x n) (scale n) r) atTop
      (𝓝 ((r.factorial:ℝ)*occupationMomentConstant))) :
    ∀ᶠ n : ℕ in atTop, (41/5)*SchroederSkewTail.skewTailCoefficient ≤
      diagonalScale n*(1-(directFactor true (x n)).toReal) := by
  let C := occupationMomentConstant
  let K := (33/50)*C
  let d := (999/1000)*killingSlope
  have hc : 0<C := div_pos (by positivity [skew_tail_pos]) killingSlope_pos
  have hk : 0<K := mul_pos (by norm_num) hc
  have hd : 0<d := mul_pos (by norm_num) killingSlope_pos
  have hocc := boltzmannOccupation_eventually_ge_two_thirds false x scale diagonalScale
    (fun n => mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]))) (C:=C)
    hsum (show K < (2/3)*C by dsimp [K]; linarith) hm
  have htest : Tendsto (fun n => K/diagonalScale n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [div_eq_mul_inv,mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp diagonalScale_tendsto).const_mul K
    · filter_upwards [diagonalScale_tendsto.eventually_gt_atTop 0] with n hn
      exact div_pos hk hn
  have hsmall := htest.eventually (killingFromOccupation_eventually_ge_linear
    (show d < killingSlope by dsimp [d]; linarith [killingSlope_pos]))
  have hconst : (41/5)*SchroederSkewTail.skewTailCoefficient ≤ d*K := by
    dsimp [d,K,C,occupationMomentConstant]
    field_simp [killingSlope_pos.ne']
    nlinarith only [mul_pos skew_tail_pos (sub_pos.mpr Real.pi_gt_d2),skew_tail_pos]
  filter_upwards [hocc,hsmall,diagonalScale_tendsto.eventually_gt_atTop 0] with n h₁ h₂ hn
  have h₃ := killingFromOccupation_mono_of_nonneg (div_nonneg hk.le hn.le)
    ((div_le_iff₀ hn).2 (by linarith only [h₁] : K ≤ boltzmannOccupation false (x n)*diagonalScale n))
  rw [direct_killing_eq]
  apply hconst.trans
  have hle := mul_le_mul_of_nonneg_left (h₂.trans h₃) hn.le
  convert hle using 1
  field_simp

def signedDistance (positive : Bool) (n : ℕ) : ℤ := if positive then n else -(n:ℤ)

/-- Both input sequences are moments of the actual negative-root Boltzmann trees. -/
theorem excludes_cowan_of_four_moments
    (scale : Bool → ℕ → ℝ)
    (hsum : ∀ s n r, 1 ≤ r → r ≤ 4 →
      Summable (weightedPointPower (s:=false) (signedDistance s n) (scale s n) r))
    (hm : ∀ s r, 1≤r → r≤4 → Tendsto (fun n =>
      diagonalScale n * boltzmannPointMoment false (signedDistance s n) (scale s n) r) atTop
      (𝓝 ((r.factorial:ℝ)*occupationMomentConstant))) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  have bound (s : Bool) := occupation_moments_imply_killing (signedDistance s) (scale s) (hsum s) (hm s)
  apply excludes_cowan_of_killing_lower
  filter_upwards [bound true,bound false] with n hp hm'
  intro x hx
  cases x with
  | ofNat m =>
    have he : m=n := hx
    subst n
    exact hp
  | negSucc m =>
    have he : m+1=n := hx
    subst n
    exact hm'

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.excludes_cowan_of_four_moments
