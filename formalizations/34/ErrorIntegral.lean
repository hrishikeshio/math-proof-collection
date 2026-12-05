import Approximation

noncomputable section
namespace DelayedUrn
open Real ProbabilityTheory MeasureTheory Filter

private def envelope (r : Bool) (a g x : ℝ) : ℝ :=
  (exp 1/(a+g))*ordinary r a g x +
  (1/((a/(a+g))*(g/(a+g))))*((x-a/(a+g))^2*ordinary r a g x)

private theorem envelope_integrable {a g : ℝ} (ha : 0<a) (hg : 0<g) (r : Bool) :
    Integrable (envelope r a g) :=
  ((ordinary_integrable ha hg r).const_mul _).add ((variance_integrable ha hg r).const_mul _)

theorem error_integrable {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) :
    Integrable (fun x => density r a g x-ordinary r a g x) := by
  have hap : 0<a := by linarith
  have hgp : 0<g := by linarith
  apply (envelope_integrable hap hgp r).mono'
    ((measurable_density r a g).aestronglyMeasurable.sub (ordinary_integrable hap hgp r).1)
  exact ae_of_all _ (pointwise_error ha hg r)

theorem density_integrable {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) :
    Integrable (density r a g) := by
  have h := (error_integrable ha hg r).add (ordinary_integrable (by linarith : 0<a) (by linarith : 0<g) r)
  simpa only [Pi.add_def,sub_add_cancel] using h

theorem integral_abs_error {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) :
    (∫ x, |density r a g x-ordinary r a g x|) ≤ (exp 1+3)/(a+g) := by
  have hap : 0<a := by linarith
  have hgp : 0<g := by linarith
  let b := a+g
  let w := (a/b)*(g/b)
  have hb : 0<b := add_pos hap hgp
  have hw : 0<w := mul_pos (div_pos hap hb) (div_pos hgp hb)
  calc
    _ ≤ ∫ x, envelope r a g x :=
      integral_mono (error_integrable ha hg r).abs (envelope_integrable hap hgp r)
        (pointwise_error ha hg r)
    _ = exp 1/b + (1/w)*(∫ x, (x-a/b)^2*ordinary r a g x) := by
      unfold envelope
      rw [integral_add ((ordinary_integrable hap hgp r).const_mul _)
        ((variance_integrable hap hgp r).const_mul _),integral_const_mul,integral_const_mul,
        ordinary_integral hap hgp r,mul_one]
    _ ≤ exp 1/b + (1/w)*((3/b)*w) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (ordinary_variance ha hg r) (show 0≤1/w by positivity))
    _ = _ := by change _=(exp 1+3)/b; field_simp

theorem integral_abs_displacement {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) (d : ℝ) (hd : 0<d) :
    (∫ x, |x-a/(a+g)| *ordinary r a g x) ≤ d+3/(d*(a+g)) := by
  have hap : 0<a := by linarith
  have hgp : 0<g := by linarith
  let b := a+g
  let q := a/b
  have hb : 0<b := add_pos hap hgp
  have hq : 0<q := div_pos hap hb
  have hq' : q≤1 := (div_le_one hb).mpr (by dsimp [b]; linarith)
  have hqg : g/b ≤ 1 := (div_le_one hb).mpr (by dsimp [b]; linarith)
  have hmass : q*(g/b)≤1 := (mul_le_mul_of_nonneg_left hqg hq.le).trans (by simpa using hq')
  let G := fun x : ℝ => d*ordinary r a g x+(1/d)*((x-q)^2*ordinary r a g x)
  have hG : Integrable G :=
    ((ordinary_integrable hap hgp r).const_mul d).add ((variance_integrable hap hgp r).const_mul (1/d))
  have hbnd (x : ℝ) : |x-q| *ordinary r a g x ≤ G x := by
    have h : |x-q| ≤ d+(x-q)^2/d := by
      rw [←sub_le_iff_le_add',le_div_iff₀ hd]
      nlinarith [sq_abs (x-q),sq_nonneg (d-|x-q|)]
    exact (mul_le_mul_of_nonneg_right h (ordinary_nonneg hap hgp r x)).trans_eq (by dsimp [G]; ring)
  have hf : Integrable (fun x => |x-q| *ordinary r a g x) := by
    refine hG.mono' ((by fun_prop : Measurable (fun x : ℝ => |x-q|)).aestronglyMeasurable.mul
      (ordinary_integrable hap hgp r).1) (ae_of_all _ ?_)
    intro x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (ordinary_nonneg hap hgp r x))]
      using hbnd x
  calc
    _ ≤ ∫ x, G x := integral_mono hf hG hbnd
    _ = d+(1/d)*(∫ x, (x-q)^2*ordinary r a g x) := by
      dsimp [G]
      rw [integral_add ((ordinary_integrable hap hgp r).const_mul _)
        ((variance_integrable hap hgp r).const_mul _),integral_const_mul,integral_const_mul,
        ordinary_integral hap hgp r,mul_one]
    _ ≤ d+(1/d)*((3/b)*(q*(g/b))) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ordinary_variance ha hg r) (show 0≤1/d by positivity))
    _ ≤ d+(1/d)*((3/b)*1) := by gcongr
    _ = _ := by dsimp [b]; field_simp

end DelayedUrn
