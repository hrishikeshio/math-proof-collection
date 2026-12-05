import Mathlib

/-!
# Improper integral in the generator of the separable spine walk

Folding the range with t = x² and t = x⁻² combines the two sides of the
logarithmic singularity. The resulting regularized integral has value 2π.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology Interval

namespace SeparableDrift

def foldedKernel (x : ℝ) : ℝ :=
  2*((1+x⁻¹^2)*Real.log (1-x^4)-4*Real.log x)

private def primitive (x : ℝ) : ℝ :=
  2*((x-x⁻¹)*Real.log (1-x^4) - 4*(x*Real.log x) + 4*Real.arctan x)

private theorem deriv_primitive {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt primitive (foldedKernel x) x := by
  have h0 : x ≠ 0 := hx.ne'
  have h4 : 1-x^4 ≠ 0 := by
    have hp := pow_lt_one₀ hx.le h1 (by decide : 4 ≠ 0)
    linarith
  have hL := (((hasDerivAt_id x).pow 4).const_sub 1).log h4
  have hD := ((hasDerivAt_id x).sub ((hasDerivAt_id x).inv h0)).mul hL
  have hX := (hasDerivAt_id x).mul (Real.hasDerivAt_log h0)
  refine (((hD.sub (hX.const_mul 4)).add ((Real.hasDerivAt_arctan x).const_mul 4)).const_mul 2).congr_deriv ?_
  dsimp [foldedKernel]
  have h2 : 1+x^2 ≠ 0 := by positivity
  field_simp
  ring

private theorem primitive_zero : Tendsto primitive (𝓝[>] 0) (𝓝 0) := by
  have hder : HasDerivAt (fun x : ℝ => Real.log (1-x^4)) 0 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).pow 4).const_sub 1).log (by norm_num)) using 1 <;> norm_num
  have hquot : Tendsto (fun x : ℝ => x⁻¹*Real.log (1-x^4)) (𝓝[>] 0) (𝓝 0) := by
    simpa [smul_eq_mul] using hder.tendsto_slope_zero_right
  have hx : Tendsto (fun x:ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun x:ℝ => Real.log (1-x^4)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hder.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hxl := Real.continuous_mul_log.continuousAt.tendsto.comp hx
  have ha := Real.continuous_arctan.continuousAt.tendsto.comp hx
  have h := ((((hx.mul hl).sub hquot).sub (hxl.const_mul 4)).add (ha.const_mul 4)).const_mul 2
  unfold primitive
  simpa [sub_mul, Function.comp_def] using h

private theorem primitive_one : Tendsto primitive (𝓝[<] 1) (𝓝 (2*Real.pi)) := by
  have hx : Tendsto (fun x:ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hy : Tendsto (fun x:ℝ => 1-x) (𝓝[<] 1) (𝓝 0) := by simpa using hx.const_sub 1
  let B := fun x:ℝ => 1+x+x^2+x^3
  have hb : Continuous B := by dsimp [B]; fun_prop
  have hB : Tendsto (fun x => Real.log (B x)) (𝓝[<] 1) (𝓝 (Real.log (B 1))) :=
    ((Real.continuousAt_log (by norm_num [B])).comp hb.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hyl : Tendsto (fun x:ℝ => (1-x)*Real.log (1-x)) (𝓝[<] 1) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_mul_log.continuousAt.tendsto.comp hy)
  have hfac : Tendsto (fun x:ℝ => -(1+x)/x) (𝓝[<] 1) (𝓝 (-(1+1)/1)) :=
    (hx.const_add 1).neg.div hx (by norm_num)
  have hpart : Tendsto (fun x :ℝ => (x-x⁻¹)*Real.log (1-x^4)) (𝓝[<] 1) (𝓝 0) := by
    have hh := hfac.mul (hyl.add (hy.mul hB))
    simp only [zero_mul, add_zero, mul_zero] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin, hx.eventually_const_lt (by norm_num : (0:ℝ)<1)] with x hx1 hx0
    change 0<x at hx0
    have hn : x ≠ 0 := ne_of_gt hx0
    have hb' : B x ≠ 0 := by dsimp [B]; positivity
    have hy' : 1-x ≠ 0 := by have ht : x<1 := hx1; linarith
    rw [show 1-x^4 = (1-x)*B x by dsimp [B]; ring, Real.log_mul hy' hb']
    field_simp
    ring
  have hxl := Real.continuous_mul_log.continuousAt.tendsto.comp hx
  have ha := Real.continuous_arctan.continuousAt.tendsto.comp hx
  have h := ((hpart.sub (hxl.const_mul 4)).add (ha.const_mul 4)).const_mul 2
  convert h using 2 <;> simp [primitive, Real.arctan_one]
  ring

/-- The folded integral over the interior interval converges to the precise
drift coefficient. The integral has logarithmic endpoints. -/
theorem folded_kernel_integral :
    Tendsto (fun a : ℝ => ∫ x in a..1-a, foldedKernel x) (𝓝[>] 0) (𝓝 (2*Real.pi)) := by
  have ha : Tendsto (fun a:ℝ => 1-a) (𝓝[>] 0) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Tendsto (fun a:ℝ => a) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_sub 1
    · filter_upwards [self_mem_nhdsWithin] with a ha
      change 1-a<1
      linarith [show 0<a from ha]
  have hh := (primitive_one.comp ha).sub primitive_zero
  apply (show Tendsto _ _ (𝓝 (2*Real.pi)) by simpa using hh).congr'
  have haid : Tendsto (fun a:ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, haid.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with a ha hb
  have ha' : 0<a := ha
  have hab : a ≤ 1-a := by linarith
  have bounds (x :ℝ) (hx : x ∈ Set.uIcc a (1-a)) : 0<x ∧ x<1 := by
    rw [uIcc_of_le hab] at hx
    exact ⟨lt_of_lt_of_le ha' hx.1, by linarith [hx.2]⟩
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => deriv_primitive (bounds x hx).1 (bounds x hx).2)
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hp := bounds x hx
  apply ContinuousAt.continuousWithinAt
  have h₀ : x ≠ 0 := hp.1.ne'
  have h₄ : 1-x^4 ≠ 0 := by linarith [pow_lt_one₀ hp.1.le hp.2 (by decide : 4 ≠ 0)]
  unfold foldedKernel
  fun_prop

def driftKernel (t : ℝ) : ℝ := Real.log |1-t^2| / (t*Real.sqrt t)

private theorem fold_at {a b : ℝ} (ha : 0<a) (hab : a ≤ b) (hb : b<1) :
    (∫ t in a^2..b^2, driftKernel t) + (∫ t in b⁻¹^2..a⁻¹^2, driftKernel t) =
      ∫ x in a..b, foldedKernel x := by
  have bds (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x ∧ x < 1 := by
    rw [uIcc_of_le hab] at hx
    exact ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have h1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun x:ℝ => x^2) (f' := fun x => 2*x) (g := driftKernel) (a:=a) (b:=b)
    (by fun_prop)
    (fun x _ => by simpa using hasDerivAt_pow 2 x)
    (fun x hx => by have := ha.trans (lt_of_le_of_lt (min_eq_left hab).ge hx.1); positivity)
  have h2 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f := fun x:ℝ => x⁻¹^2) (f' := fun x => -2*x⁻¹^3) (g := driftKernel) (a:=a) (b:=b)
    (by
      intro x hx
      exact ((continuousAt_id.inv₀ (bds x hx).1.ne').pow 2).continuousWithinAt)
    (fun x hx => by
      have h0 : 0<x := ha.trans (lt_of_le_of_lt (min_eq_left hab).ge hx.1)
      exact (((hasDerivAt_id x).inv h0.ne').pow 2).congr_deriv (by
        simp only [Nat.cast_ofNat, Pi.inv_apply, id_eq, Nat.reduceSub, pow_one]
        field_simp))
    (fun x hx => by
      have h0 : 0<x := ha.trans (lt_of_le_of_lt (min_eq_left hab).ge hx.1)
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  let f := fun x:ℝ => 2*x⁻¹^2*Real.log (1-x^4)
  let g := fun x:ℝ => 2*(Real.log (1-x^4)-4*Real.log x)
  have hin (x:ℝ) (hx : x ∈ uIcc a b) : 0<1-x^4 :=
    sub_pos.mpr (pow_lt_one₀ (bds x hx).1.le (bds x hx).2 (by decide))
  have hf : ContinuousOn f (uIcc a b) := by
    intro x hx
    have h0 := (bds x hx).1.ne'
    have h4 := (hin x hx).ne'
    apply ContinuousAt.continuousWithinAt
    dsimp [f]; fun_prop
  have hg : ContinuousOn g (uIcc a b) := by
    intro x hx
    have h0 := (bds x hx).1.ne'
    have h4 := (hin x hx).ne'
    apply ContinuousAt.continuousWithinAt
    dsimp [g]; fun_prop
  have e1 : (∫ t in a^2..b^2, driftKernel t) = ∫ x in a..b, f x := by
    rw [← h1]
    apply intervalIntegral.integral_congr
    intro x hx
    have h0 := (bds x hx).1
    dsimp [f,driftKernel,Function.comp_def]
    rw [Real.sqrt_sq h0.le, Real.log_abs, ← pow_mul]
    field_simp
  have e2 : (∫ t in b⁻¹^2..a⁻¹^2, driftKernel t) = ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_symm, ← h2, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    have h0 := (bds x hx).1
    have h4 := hin x hx
    dsimp [g,driftKernel,Function.comp_def]
    rw [Real.sqrt_sq (inv_nonneg.mpr h0.le), Real.log_abs,
      show 1-(x⁻¹^2)^2 = -((1-x^4)/x^4) by field_simp; ring,
      Real.log_neg_eq_log, Real.log_div h4.ne' (pow_ne_zero _ h0.ne'), Real.log_pow]
    field_simp
    ring
  rw [e1, e2, ← intervalIntegral.integral_add (hf.intervalIntegrable) (hg.intervalIntegrable)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [f,g,foldedKernel]
  ring

/-- Cut out the singularity at t=1 and the two improper endpoints, with the
two cut intervals connected by t ↦ 1/t. -/
theorem drift_kernel_integral :
    Tendsto (fun a:ℝ => (∫ t in a^2..(1-a)^2, driftKernel t) +
      (∫ t in (1-a)⁻¹^2..a⁻¹^2, driftKernel t)) (𝓝[>] 0) (𝓝 (2*Real.pi)) := by
  apply folded_kernel_integral.congr'
  have hid : Tendsto (fun a:ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hid.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with a ha hb
  have ha' : 0<a := ha
  exact (fold_at ha' (by linarith) (by linarith)).symm

end SeparableDrift

#print axioms SeparableDrift.folded_kernel_integral
#print axioms SeparableDrift.drift_kernel_integral
