import SchroederAtoms

/-!
# Local probabilities for the signed spine displacement

Cinna Davis identifies the step characteristic function as
`|1 - Q(R exp(it))|^(-2) - 1`. The estimate below gives an explicit bound
for its H-fold convolution. The step is the difference between the side
sizes before and after the marked child.
-/

noncomputable section
namespace SchroederWalk
open SchroederAtoms

private def boundary (t : ℝ) : ℂ := (criticalMass:ℂ) * characteristic t

def stepCharacteristic (t : ℝ) : ℂ := ((1/‖1-boundary t‖^2-1:ℝ) : ℂ)

private theorem mass_bounds : 1/4 < criticalMass ∧ criticalMass < 1/3 := by
  unfold criticalMass
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_nonneg 2]

private theorem mass_identity : (1-criticalMass)^2 = 1/2 := by
  unfold criticalMass
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]

private theorem boundary_norm (t : ℝ) : ‖boundary t‖ ≤ criticalMass := by
  have h : boundary t = sideSeries (radius * Complex.exp (Complex.I * t)) := by
    unfold boundary characteristic
    field_simp [show (criticalMass:ℂ) ≠ 0 by
      exact Complex.ofReal_ne_zero.mpr (by linarith [mass_bounds.1])]
  rw [h]
  apply sideSeries_norm_le
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact le_of_eq (abs_of_nonneg (by
    unfold radius
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_nonneg 2]))

private theorem denominator_pos (t : ℝ) : 0 < ‖1-boundary t‖ := by
  have h := norm_sub_norm_le (1:ℂ) (boundary t)
  rw [norm_one] at h
  linarith [mass_bounds.2, boundary_norm t]

theorem continuous_stepCharacteristic : Continuous stepCharacteristic := by
  have hz : Continuous boundary := continuous_const.mul continuous_characteristic
  have hu : Continuous (fun t : ℝ => ‖1-boundary t‖) := (continuous_const.sub hz).norm
  unfold stepCharacteristic
  apply Complex.continuous_ofReal.comp
  exact (continuous_const.div (hu.pow _) (fun t => pow_ne_zero _ (denominator_pos t).ne')).sub continuous_const

theorem stepCharacteristic_norm {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖stepCharacteristic t‖ ≤ 1 - Real.sqrt |t| / 256 := by
  let u := ‖1-boundary t‖
  let d := Real.sqrt |t| / 64
  have hd : 0 ≤ d := by positivity
  have hd' : d ≤ 1 := by
    have hs := Real.sq_sqrt (abs_nonneg t)
    have hp := Real.pi_lt_four
    dsimp [d]
    nlinarith [Real.sqrt_nonneg |t|]
  have hu : 0 < u := denominator_pos t
  have hd2 : 0 < u^2 := sq_pos_of_pos hu
  have hnorm := characteristic_norm_le ht
  have hz : ‖boundary t‖ ≤ criticalMass*(1-d) := by
    rw [boundary,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [mass_bounds.1])]
    exact mul_le_mul_of_nonneg_left hnorm (by linarith [mass_bounds.1])
  have hlow : 1-criticalMass+criticalMass*d ≤ u := by
    have h := norm_sub_norm_le (1:ℂ) (boundary t)
    rw [norm_one] at h
    dsimp only [u]
    linarith
  have hhigh : u ≤ 4/3 := by
    have h := norm_sub_le (1:ℂ) (boundary t)
    rw [norm_one] at h
    dsimp only [u]
    linarith [boundary_norm t, mass_bounds.2]
  have hu2 : u^2 ≤ 2 := by nlinarith [sq_le_sq' (by linarith : -(4/3:ℝ) ≤ u) hhigh]
  have hprod : 1/4 ≤ 2*(1-criticalMass)*criticalMass := by
    nlinarith [mass_identity, mass_bounds.1, mass_bounds.2]
  have hs : (1-criticalMass+criticalMass*d)^2 ≤ u^2 :=
    sq_le_sq' (by linarith [mul_nonneg (by linarith [mass_bounds.1] : 0 ≤ criticalMass) hd, mass_bounds.2]) hlow
  have strongly : 1/2 + d/4 ≤ u^2 := by
    nlinarith only [hs, mass_identity, mul_le_mul_of_nonneg_right hprod hd, sq_nonneg (criticalMass*d)]
  have hp : (1/u^2-1:ℝ) ≤ 1-d/4 := by
    apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hd2).2
    nlinarith only [strongly, mul_le_mul_of_nonneg_right hu2 hd]
  have hm : -(1-d/4) ≤ (1/u^2-1:ℝ) := by
    apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ hd2).2
    nlinarith only [mul_le_mul_of_nonneg_right hu2 hd, hd']
  have hfrac := abs_le.mpr ⟨hm,hp⟩
  rw [stepCharacteristic, Complex.norm_real, Real.norm_eq_abs]
  dsimp only [u,d] at hfrac
  linarith only [hfrac]

/-- Uniform bound for the probability of an integer displacement after H
steps, given the characteristic function of the critical signed walk. -/
theorem step_atom_le (H : ℕ) (hH : 0 < H) (k : ℤ) (p : ℤ → ℂ)
    (hp : Summable (fun j => ‖p j‖))
    (hchar : ∀ t : ℝ, HasSum (fun j => p j * mode j t) (stepCharacteristic t ^ H)) :
    ‖p k‖ ≤ 262144 / (H:ℝ)^2 := by
  rw [← fourierCoeff_eq_of_hasSum _ k p hp hchar]
  simpa only [show (4:ℝ)*256^2 = 262144 by norm_num] using
    fourierCoeff_norm_le 256 (by norm_num) stepCharacteristic continuous_stepCharacteristic
      (fun _ h => stepCharacteristic_norm h) H hH k

end SchroederWalk

#print axioms SchroederWalk.stepCharacteristic_norm
#print axioms SchroederWalk.step_atom_le
