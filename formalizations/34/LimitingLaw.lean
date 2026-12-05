import TestFunctions

/-! The limiting red fraction for the two-color urn with deterministic delay two. -/
noncomputable section
namespace DelayedUrn
open Real Filter MeasureTheory
open scoped Topology

def observable (f : ℝ → ℝ) (_ : Bool) (a g : ℝ) := f (a/(a+g))

theorem finite_error {f : ℝ → ℝ} {M L d a g : ℝ} (hf : Measurable f)
    (hM : ∀ x, |f x|≤M) (hL : 0≤L) (hlip : ∀ x y, |f x-f y|≤L*|x-y|)
    (ha : 1≤a) (hg : 1≤g) (r : Bool) (n : ℕ) (hd : 0<d) :
    |expectation n (observable f) r a g-tested f r a g| ≤
      M*((exp 1+3)/(a+g+n))+L*(d+3/(d*(a+g+n))) := by
  rw [←iterate_stable (f:=tested f) (fun c u v hu hv => tested_stable hf hM c hu hv) n r ha hg]
  apply equal_mass_bound n (observable f) (tested f) _ ha hg r
  intro c u v hu hv hb
  rw [←hb,abs_sub_comm]
  exact local_error hf hM hL hlip hu hv c hd

theorem limit_pending {f : ℝ → ℝ} {M L a g : ℝ} (hf : Measurable f)
    (hM : ∀ x, |f x|≤M) (hL : 0≤L) (hlip : ∀ x y, |f x-f y|≤L*|x-y|)
    (ha : 1≤a) (hg : 1≤g) (r : Bool) :
    Tendsto (fun n => expectation n (observable f) r a g) atTop (𝓝 (tested f r a g)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε/(2*(L+1))
  have hd : 0<d := by dsimp [d]; positivity
  have he : L*d<ε := by
    have hh : d*(2*(L+1))=ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  have hB : Tendsto (fun n : ℕ => a+g+(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ)≤a+g+n by linarith) tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n : ℕ => (exp 1+3)/(a+g+n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hB
  have hC : Tendsto (fun n : ℕ => (3/d)/(a+g+n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hB
  have hF : Tendsto (fun n : ℕ => M*((exp 1+3)/(a+g+n))+L*(d+3/(d*(a+g+n))))
      atTop (𝓝 (L*d)) := by
    simpa only [mul_zero,add_zero,zero_add,div_div] using (hA.const_mul M).add ((hC.const_add d).const_mul L)
  filter_upwards [(tendsto_order.mp hF).2 ε he] with n hn
  rw [Real.dist_eq]
  exact (finite_error hf hM hL hlip ha hg r n hd).trans_lt hn

/-- Expected value of a test function of the active red fraction after the first
draw has determined a pending color and a further n draws have taken place. -/
def urnExpectation (n : ℕ) (f : ℝ → ℝ) (a g : ℝ) :=
  a/(a+g)*expectation n (observable f) true a g+g/(a+g)*expectation n (observable f) false a g

def initialDensity (a g x : ℝ) := if 0<x ∧ x<1 then kernel a g x else 0

theorem initial_mixture {a g : ℝ} (ha : 0<a) (hg : 0<g) (x : ℝ) :
    a/(a+g)*density true a g x+g/(a+g)*density false a g x=initialDensity a g x := by
  by_cases h : 0<x ∧ x<1
  · simpa only [density,initialDensity,if_pos h] using first_draw ha hg x
  · simp [density,initialDensity,h]

/-- Weak limiting law in bounded Lipschitz test functions. Masses include
every pair of positive integer starting counts. The displayed kernel has no
mass at the endpoints, and is explicitly expressed with the real Gamma function. -/
theorem red_fraction_limiting_law {a g : ℝ} (ha : 1≤a) (hg : 1≤g)
    (f : ℝ → ℝ) {M L : ℝ} (hf : Measurable f) (hM : ∀ x, |f x|≤M)
    (hL : 0≤L) (hlip : ∀ x y, |f x-f y|≤L*|x-y|) :
    Tendsto (fun n => urnExpectation n f a g) atTop (𝓝 (∫ x, f x*initialDensity a g x)) := by
  have h := ((limit_pending hf hM hL hlip ha hg true).const_mul (a/(a+g))).add
    ((limit_pending hf hM hL hlip ha hg false).const_mul (g/(a+g)))
  have hred := weighted_integrable hf hM (density_integrable ha hg true)
  have hgreen := weighted_integrable hf hM (density_integrable ha hg false)
  have he : a/(a+g)*tested f true a g+g/(a+g)*tested f false a g=∫ x, f x*initialDensity a g x := by
    unfold tested
    rw [←integral_const_mul,←integral_const_mul,←integral_add (hred.const_mul _) (hgreen.const_mul _)]
    apply integral_congr_ae; apply ae_of_all; intro x
    change a/(a+g)*(f x*density true a g x)+g/(a+g)*(f x*density false a g x)=f x*initialDensity a g x
    rw [←initial_mixture (by linarith : 0<a) (by linarith : 0<g)]
    ring
  exact he ▸ h

theorem initialDensity_integral {a g : ℝ} (ha : 1≤a) (hg : 1≤g) :
    (∫ x, initialDensity a g x)=1 := by
  have h := red_fraction_limiting_law ha hg (fun _ => 1) (M:=1) (L:=0) measurable_const
    (fun x => by norm_num) (by norm_num) (fun x y => by simp)
  have he (n : ℕ) : urnExpectation n (fun _ => 1) a g=1 := by
    change a/(a+g)*expectation n (fun _ _ _ => 1) true a g+
      g/(a+g)*expectation n (fun _ _ _ => 1) false a g=1
    rw [expect_one n true ha hg,expect_one n false ha hg,mul_one,mul_one,←add_div,div_self (by linarith)]
  simp only [he,one_mul] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

#print axioms red_fraction_limiting_law
#print axioms initialDensity_integral
end DelayedUrn
