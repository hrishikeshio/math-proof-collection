import SchroederFourMomentCriterion

/-! The remaining four moment estimates can be stated for unscaled point counts. -/
noncomputable section
open Filter Topology
namespace SeparableSource.SchroederChildren

theorem weightedPointPower_rescale {s : Bool} (x : ℤ) (z : ℝ) (r : ℕ) (t : FittingTree s) :
    weightedPointPower x z r t = weightedPointPower x 1 r t/z^r := by
  unfold weightedPointPower normalizedPointCount
  rw [div_pow,div_one,mul_div_assoc]

theorem pointMoment_rescale (s : Bool) (x : ℤ) (z : ℝ) (r : ℕ) :
    boltzmannPointMoment s x z r = boltzmannPointMoment s x 1 r/z^r := by
  unfold boltzmannPointMoment
  simp only [weightedPointPower_rescale (s:=s) x z r, tsum_div_const]

theorem excludes_cowan_of_raw_moments (B : ℝ) (hB : 0<B)
    (hsum : ∀ s n r, 1≤r → r≤4 →
      Summable (weightedPointPower (s:=false) (signedDistance s n) 1 r))
    (hm : ∀ s r, 1≤r → r≤4 → Tendsto (fun n : ℕ =>
      Real.sqrt n * boltzmannPointMoment false (signedDistance s n) 1 r /
        (Real.log (2+n:ℝ))^(r-1)) atTop
      (𝓝 ((r.factorial:ℝ)*occupationMomentConstant*B^r))) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  let scale (n : ℕ) := B * Real.log (2+n:ℝ)
  apply excludes_cowan_of_four_moments (fun _ n => scale n)
  · intro s n r hr hr'
    exact ((hsum s n r hr hr').div_const (scale n ^ r)).congr
      (fun t => (weightedPointPower_rescale (signedDistance s n) (scale n) r t).symm)
  · intro s r hr hr'
    have H := (hm s r hr hr').div_const (B^r)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hB.ne')] at H
    refine H.congr (fun n => ?_)
    unfold diagonalScale scale
    rw [pointMoment_rescale false (signedDistance s n) (B * Real.log (2+n:ℝ)) r]
    have Lp : 0<Real.log (2+n:ℝ) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
    simp only [Nat.succ_sub_one,mul_pow,pow_succ]
    field_simp

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.excludes_cowan_of_raw_moments
