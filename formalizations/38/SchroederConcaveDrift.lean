import Mathlib

/-!
# Upper drift from the tail of a symmetric displacement

Pairing the two orientations around the larger of the location and the jump
gives a one-sided estimate. This is used in the shorter route to Cowan's
negative answer.
-/

noncomputable section
open Set Finset Filter

namespace SchroederConcaveDrift

def logPower (β u : ℝ) : ℝ := (Real.log u)^β

private theorem first_deriv {β u:ℝ} (hu : 1<u) :
    HasDerivAt (logPower β) (β*(Real.log u)^(β-1)/u) u := by
  unfold logPower
  apply ((Real.hasDerivAt_log (by linarith : u≠0)).rpow_const (Or.inl (Real.log_pos hu).ne')).congr_deriv
  ring

theorem logPower_concave {β : ℝ} (hβ : 0≤β) (hm : β-1 ≤ Real.log 2) :
    ConcaveOn ℝ (Ici 2) (logPower β) := by
  let p := fun x:ℝ => β*(Real.log x)^(β-1)/x
  let q := fun x:ℝ => β*(Real.log x)^(β-2)/x^2*(β-1-Real.log x)
  have gx (x:ℝ) (hx : x ∈ interior (Ici (2:ℝ))) : 2 ≤ x := interior_subset hx
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _) ?_ (f' := p) (f'' := q) ?_ ?_ ?_
  · intro x hx
    exact (first_deriv (β:=β) (by have : (2:ℝ)≤x := hx; linarith)).continuousAt.continuousWithinAt
  · intro x hx
    exact (first_deriv (by linarith [gx x hx])).hasDerivWithinAt
  · intro x hx
    have hx' : 1<x := by linarith [gx x hx]
    have h0 : x≠0 := by linarith
    have hL := Real.log_pos hx'
    have h := (Real.hasDerivAt_log h0).rpow_const (p := β-1) (Or.inl hL.ne')
    apply ((h.const_mul β).div (hasDerivAt_id x) h0).hasDerivWithinAt.congr_deriv
    have he : (Real.log x)^(β-1) = (Real.log x)^(β-2) * Real.log x := by
      rw [← Real.rpow_add_one hL.ne', show β-2+1=β-1 by ring]
    simp only [id_eq,q, he, show β-1-1=β-2 by ring]
    field_simp
  · intro x hx
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact div_nonneg (mul_nonneg hβ (Real.rpow_nonneg (Real.log_nonneg (by linarith [gx x hx])) _)) (sq_nonneg _)
    · have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (gx x hx)
      linarith

/-- Discrete Jensen inequality at a symmetric pair. The sign changes at
the jump whose magnitude first exceeds x. -/
theorem paired_drift {β x k : ℝ} (hβ : 0≤β) (hm : β-1 ≤ Real.log 2)
    (hx : 0≤x) (hk : 0≤k) :
    logPower β (2+x+k) + logPower β (2+|x-k|) - 2*logPower β (2+x) ≤
      2*(logPower β (2+max x k)-logPower β (2+x)) := by
  have hconc := logPower_concave hβ hm
  have h := hconc.2
    (show (2:ℝ) ≤ 2+x+k by linarith)
    (show (2:ℝ) ≤ 2+|x-k| by linarith [abs_nonneg (x-k)])
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have he : (1/2:ℝ)*(2+x+k)+(1/2)*(2+|x-k|) = 2+max x k := by
    rcases le_total x k with hxk|hkx
    · rw [max_eq_right hxk, abs_of_nonpos (sub_nonpos.mpr hxk)]; ring
    · rw [max_eq_left hkx, abs_of_nonneg (sub_nonneg.mpr hkx)]; ring
  simp only [smul_eq_mul,he] at h
  linarith

/-- No jump at most x contributes a positive paired drift. -/
theorem finite_drift_bound {β:ℝ} (hβ : 0≤β) (hm : β-1 ≤ Real.log 2)
    (x : ℕ) (S : Finset ℕ) (ν : ℕ → ℝ) (hν : ∀ k, 0 ≤ ν k) :
    ∑ k ∈ S, ν k * (logPower β (2+x+k:ℝ) + logPower β (2+|(x:ℝ)-k|) - 2*logPower β (2+x:ℝ)) ≤
      ∑ k ∈ S.filter (fun k => x<k), 2*ν k*(logPower β (2+k:ℝ)-logPower β (2+x:ℝ)) := by
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro k _
  have h := mul_le_mul_of_nonneg_left (paired_drift hβ hm (Nat.cast_nonneg x) (Nat.cast_nonneg k)) (hν k)
  split_ifs with hx
  · have hk : (x:ℝ) ≤ k := by exact_mod_cast hx.le
    rw [max_eq_right hk] at h
    linarith only [h]
  · have hk : (k:ℝ) ≤ x := by exact_mod_cast (Nat.le_of_not_gt hx)
    simpa only [max_eq_left hk, sub_self, mul_zero] using h

/-- A power with a small exponent bounds the increase of a logarithmic power.
The coefficient retains β and the initial logarithm to the first lower power. -/
theorem logPower_increment {β η x y : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hx : 0 < x) (hxy : x ≤ y) (hscale : β ≤ η*Real.log (2+x)) :
    logPower β (2+y) - logPower β (2+x) ≤
      β * (Real.log (2+x))^(β-1) / η * ((y/x)^η - 1) := by
  let L := Real.log (2+x)
  let u := Real.log (y/x)
  let θ := β/(η*L)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hy : 0 < y := hx.trans_le hxy
  have ht : 0 ≤ θ := by dsimp [θ]; positivity
  have ht' : θ ≤ 1 := (div_le_one (mul_pos hη hL)).2 hscale
  have hyx : 0<y/x := div_pos hy hx
  have hu : 0 ≤ u := Real.log_nonneg ((one_le_div hx).2 hxy)
  have hlog : Real.log (2+y) ≤ L+u := by
    dsimp [L,u]
    rw [← Real.log_mul (by linarith : 2+x≠0) hyx.ne']
    apply Real.log_le_log (by linarith)
    rw [← mul_div_assoc, le_div_iff₀ hx]
    nlinarith
  have vlin : Real.log (2+y)/L ≤ Real.exp (u/L) := by
    calc
      _ ≤ (L+u)/L := div_le_div_of_nonneg_right hlog hL.le
      _ = u/L+1 := by field_simp; ring
      _ ≤ _ := Real.add_one_le_exp _
  have hconv : Real.exp (θ*(η*u)) ≤ (1-θ) + θ * Real.exp (η*u) := by
    have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (η*u)) (sub_nonneg.mpr ht') ht
      (show 1-θ+θ=1 by ring)
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] using h
  have hr (z:ℝ) : Real.exp z ^ β = Real.exp (z*β) := Real.exp_mul z β |>.symm
  have hε : Real.exp (η*u) = (y/x)^η := by rw [Real.rpow_def_of_pos hyx]; dsimp [u]; ring_nf
  have hpow : (Real.log (2+y)/L)^β ≤ 1 + θ*((y/x)^η-1) := by
    calc
      _ ≤ Real.exp (u/L)^β := Real.rpow_le_rpow
        (div_nonneg (Real.log_nonneg (by linarith)) hL.le) vlin hβ.le
      _ = Real.exp (θ*(η*u)) := by rw [hr]; congr 1; dsimp [θ]; field_simp
      _ ≤ _ := by rw [hε] at hconv; linarith
  rw [Real.div_rpow (Real.log_nonneg (by linarith)) hL.le] at hpow
  have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hL β)).mp hpow
  have he : θ*L^β = β*L^(β-1)/η := by
    rw [Real.rpow_sub_one hL.ne']
    dsimp [θ]
    ring
  change (Real.log (2+y))^β - L^β ≤ β*L^(β-1)/η*((y/x)^η-1)
  rw [← he]
  linarith only [hh]

end SchroederConcaveDrift

#print axioms SchroederConcaveDrift.finite_drift_bound
#print axioms SchroederConcaveDrift.logPower_increment
