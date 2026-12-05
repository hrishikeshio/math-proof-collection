import Variance

/-! Uniform total-variation and variance estimates for a state of the urn. -/
noncomputable section
namespace DelayedUrn
open Real ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal

def density (r : Bool) (a g x : ℝ) :=
  if 0<x ∧ x<1 then pending r a g x else 0

theorem ordinary_nonneg {a g : ℝ} (ha : 0<a) (hg : 0<g) (r : Bool) (x : ℝ) :
    0≤ordinary r a g x := by
  cases r <;> apply beta_nonneg <;> positivity

theorem ordinary_integrable {a g : ℝ} (ha : 0<a) (hg : 0<g) (r : Bool) :
    Integrable (ordinary r a g) := by
  cases r <;> apply beta_integrable <;> positivity

theorem ordinary_integral {a g : ℝ} (ha : 0<a) (hg : 0<g) (r : Bool) :
    ∫ x, ordinary r a g x = 1 := by
  cases r <;> apply beta_integral <;> positivity

theorem ordinary_zero {a g x : ℝ} (h : ¬(0<x ∧ x<1)) (r : Bool) :
    ordinary r a g x=0 := by
  cases r <;> simp [ordinary,betaPDFReal,h]

@[fun_prop] private theorem measurable_gamma : Measurable Gamma := by
  apply measurable_of_countable_not_continuousAt
  apply (countable_range (fun n : ℕ => -(n:ℝ))).mono
  intro x hx
  by_contra h
  exact hx ((differentiableAt_Gamma (fun n hn => h ⟨n,hn.symm⟩)).continuousAt)

theorem measurable_density (r : Bool) (a g : ℝ) : Measurable (density r a g) := by
  unfold density pending kernel factor
  cases r <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    apply Measurable.ite (measurableSet_Ioo (a:=0) (b:=1)) <;> fun_prop

private theorem exp_chord {u : ℝ} (h : 0≤u) (h' : u≤1) : exp u ≤ 1+u*(exp 1-1) := by
  have hl := convexOn_exp.2 (x:=0) (y:=1) (Set.mem_univ _) (Set.mem_univ _)
    (show 0≤1-u by linarith) h (show 1-u+u=1 by ring)
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,exp_zero] using
    (show exp ((1-u) • (0:ℝ)+u • (1:ℝ)) ≤ 1+u*(exp 1-1) from hl.trans_eq (by simp; ring))

theorem pointwise_error {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) (x : ℝ) :
    let b := a+g
    let w := (a/b)*(g/b)
    |density r a g x-ordinary r a g x| ≤
      (exp 1 / b)*ordinary r a g x + (1/w)*((x-a/b)^2*ordinary r a g x) := by
  dsimp only
  by_cases h : 0<x ∧ x<1
  · have hap : 0<a := by linarith
    have hgp : 0<g := by linarith
    have hb : 0<a+g := by positivity
    have hc := correction_bounds hap hgp h.1 h.2
    have hw : 0<(a/(a+g))*(g/(a+g)) := by positivity
    have ho := ordinary_nonneg hap hgp r x
    have hu : 1/(a+g) ≤ 1 := (div_le_one hb).mpr (by linarith)
    have hi := (exp_le_exp.mpr hc.2).trans (exp_chord (by positivity) hu)
    have lo := add_one_le_exp (logCorrection a g x)
    rw [density,if_pos h,kernel_comparison hap hgp h.1 h.2]
    have hnon : 0 ≤ (x-a/(a+g))^2/((a/(a+g))*(g/(a+g))) := by positivity
    have he : 0<exp 1/(a+g) := by positivity
    have hsmall : (1/(a+g))*(exp 1-1) ≤ exp 1/(a+g) := by
      field_simp; linarith
    have hdiff : |exp (logCorrection a g x)-1| ≤ exp 1/(a+g) +
        (x-a/(a+g))^2/((a/(a+g))*(g/(a+g))) := by
      rw [abs_le]; constructor <;> linarith [hc.1]
    calc
      _ = ordinary r a g x * |exp (logCorrection a g x)-1| := by
        rw [←mul_sub_one,abs_mul,abs_of_nonneg ho]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hdiff ho).trans_eq (by ring)
  · simp [density,h,ordinary_zero h]

theorem variance_integrable {a g : ℝ} (ha : 0<a) (hg : 0<g) (r : Bool) :
    Integrable (fun x => (x-a/(a+g))^2*ordinary r a g x) := by
  have hm := (ordinary_integrable ha hg r).aestronglyMeasurable
  apply (ordinary_integrable ha hg r).mono' ((by fun_prop : Measurable
    (fun x : ℝ => (x-a/(a+g))^2)).aestronglyMeasurable.mul hm)
  apply ae_of_all
  intro x
  by_cases h : 0<x ∧ x<1
  · have hq : 0≤a/(a+g) := by positivity
    have hq' : a/(a+g)≤1 := (div_le_one (add_pos ha hg)).mpr (by linarith)
    have ht : (x-a/(a+g))^2 ≤ 1 := by
      have h1 : 0≤1-(x-a/(a+g)) := by linarith [h.2]
      have h2 : 0≤1+(x-a/(a+g)) := by linarith [h.1]
      nlinarith [mul_nonneg h1 h2]
    change |(x-a/(a+g))^2*ordinary r a g x| ≤ _
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (ordinary_nonneg ha hg r x))]
    simpa using mul_le_mul_of_nonneg_right ht (ordinary_nonneg ha hg r x)
  · simp [ordinary_zero h]

end DelayedUrn
