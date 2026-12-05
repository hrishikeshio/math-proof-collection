import Mathlib

/-! The first two moments of the ordinary beta densities used for comparison. -/
noncomputable section
namespace DelayedUrn
open Real ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal

theorem beta_nonneg {a g : ℝ} (ha : 0<a) (hg : 0<g) (x : ℝ) : 0≤betaPDFReal a g x := by
  by_cases h : 0<x ∧ x<1
  · exact (betaPDFReal_pos h.1 h.2 ha hg).le
  · simp [betaPDFReal,h]

theorem beta_integrable {a g : ℝ} (ha : 0<a) (hg : 0<g) :
    Integrable (betaPDFReal a g) := by
  have h : ∫⁻ x, betaPDF a g x ≠ ⊤ := by rw [lintegral_betaPDF_eq_one ha hg]; simp
  refine (integrable_toReal_of_lintegral_ne_top
    ((measurable_betaPDFReal a g).ennreal_ofReal.aemeasurable) h).congr ?_
  exact ae_of_all _ fun x => ENNReal.toReal_ofReal (beta_nonneg ha hg x)

theorem beta_integral {a g : ℝ} (ha : 0<a) (hg : 0<g) : ∫ x, betaPDFReal a g x=1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (beta_nonneg ha hg))
    (measurable_betaPDFReal a g).aestronglyMeasurable]
  change (∫⁻ x, betaPDF a g x).toReal=1
  rw [lintegral_betaPDF_eq_one ha hg,ENNReal.toReal_one]

theorem beta_shift {a g : ℝ} (ha : 0<a) (hg : 0<g) (x : ℝ) :
    x*betaPDFReal a g x = a/(a+g)*betaPDFReal (a+1) g x := by
  by_cases h : 0<x ∧ x<1
  · simp only [betaPDFReal,if_pos h,beta]
    rw [show a+1+g=(a+g)+1 by ring,Gamma_add_one (add_pos ha hg).ne',Gamma_add_one ha.ne',
      show a+1-1=(a-1)+1 by ring,rpow_add_one h.1.ne']
    field_simp [ha.ne',(add_pos ha hg).ne',(Gamma_pos_of_pos ha).ne',(Gamma_pos_of_pos hg).ne',
      (Gamma_pos_of_pos (add_pos ha hg)).ne']
  · simp [betaPDFReal,h]

theorem beta_variance_at {a g : ℝ} (ha : 0<a) (hg : 0<g) (q : ℝ) :
    (∫ x, (x-q)^2*betaPDFReal a g x) =
      (a/(a+g))*(g/(a+g))/(a+g+1)+(a/(a+g)-q)^2 := by
  have ha' : 0<a+1 := by linarith
  have ha'' : 0<(a+1)+1 := by linarith
  let d := a/(a+g)
  let e := (a+1)/((a+1)+g)
  have hh (x : ℝ) : (x-q)^2*betaPDFReal a g x =
      (d*e)*betaPDFReal ((a+1)+1) g x + (-2*q*d)*betaPDFReal (a+1) g x +
      q^2*betaPDFReal a g x := by
    calc
      _ = x*(x*betaPDFReal a g x)+(-2*q)*(x*betaPDFReal a g x)+q^2*betaPDFReal a g x := by ring
      _ = _ := by
        rw [beta_shift ha hg]
        dsimp [d,e]
        rw [←mul_assoc x, mul_comm x (a/(a+g)), mul_assoc, beta_shift ha' hg]
        ring
  simp_rw [hh]
  rw [integral_add,integral_add,integral_const_mul,integral_const_mul,integral_const_mul,
    beta_integral ha hg,beta_integral ha' hg,beta_integral ha'' hg]
  · dsimp [d,e]; field_simp [show a+g≠0 by positivity,show a+g+1≠0 by positivity,
      show a+1+g≠0 by positivity]; ring
  · exact (beta_integrable ha'' hg).const_mul _
  · exact (beta_integrable ha' hg).const_mul _
  · exact ((beta_integrable ha'' hg).const_mul _).add ((beta_integrable ha' hg).const_mul _)
  · exact (beta_integrable ha hg).const_mul _

#print axioms beta_variance_at
end DelayedUrn
