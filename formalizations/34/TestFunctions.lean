import ErrorIntegral
import FiniteUrn

noncomputable section
namespace DelayedUrn
open Real ProbabilityTheory MeasureTheory Filter

def tested (f : ℝ → ℝ) (r : Bool) (a g : ℝ) := ∫ x, f x*density r a g x

theorem weighted_integrable {f g : ℝ → ℝ} {M : ℝ} (hf : Measurable f)
    (hM : ∀ x, |f x|≤M) (hg : Integrable g) : Integrable (fun x => f x*g x) := by
  apply (hg.norm.const_mul M).mono' (hf.aestronglyMeasurable.mul hg.1)
  exact ae_of_all _ fun x => by
    change |f x*g x|≤M*|g x|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)

private theorem kernel_step (r : Bool) {a g : ℝ} (ha : 0<a) (hg : 0<g) (x : ℝ) :
    step (fun c u v => density c u v x) r a g=density r a g x := by
  by_cases h : 0<x ∧ x<1
  · simpa only [density,if_pos h] using harmonic ha hg h.1 h.2 r
  · simp [density,h,step]

theorem tested_stable {f : ℝ → ℝ} {M : ℝ} (hf : Measurable f) (hM : ∀ x, |f x|≤M)
    (r : Bool) {a g : ℝ} (ha : 1≤a) (hg : 1≤g) :
    step (tested f) r a g=tested f r a g := by
  let u := if r then a+1 else a
  let v := if r then g else g+1
  have hu : 1≤u := by cases r <;> simp [u] <;> linarith
  have hv : 1≤v := by cases r <;> simp [v] <;> linarith
  have hred := weighted_integrable hf hM (density_integrable hu hv true)
  have hgreen := weighted_integrable hf hM (density_integrable hu hv false)
  change a/(a+g)*(∫ x, f x*density true u v x)+g/(a+g)*(∫ x, f x*density false u v x)=_
  rw [←integral_const_mul,←integral_const_mul,←integral_add (hred.const_mul _) (hgreen.const_mul _)]
  apply integral_congr_ae
  apply ae_of_all; intro x
  have h := kernel_step r (by linarith : 0<a) (by linarith : 0<g) x
  change a/(a+g)*density true u v x+g/(a+g)*density false u v x=_ at h
  change a/(a+g)*(f x*density true u v x)+g/(a+g)*(f x*density false u v x)=f x*density r a g x
  rw [←h]; ring

theorem local_error {f : ℝ → ℝ} {M L : ℝ} (hf : Measurable f) (hM : ∀ x, |f x|≤M)
    (hL : 0≤L) (hlip : ∀ x y, |f x-f y|≤L*|x-y|) {a g : ℝ} (ha : 1≤a) (hg : 1≤g)
    (r : Bool) {d : ℝ} (hd : 0<d) :
    |tested f r a g-f (a/(a+g))| ≤ M*((exp 1+3)/(a+g))+L*(d+3/(d*(a+g))) := by
  let q := a/(a+g)
  let R := ordinary r a g
  let K := density r a g
  have h₀ := ordinary_integrable (by linarith : 0<a) (by linarith : 0<g) r
  have hc := ordinary_integral (by linarith : 0<a) (by linarith : 0<g) r
  have he := error_integrable ha hg r
  have hnp (x : ℝ) : 0≤R x := ordinary_nonneg (by linarith) (by linarith) r x
  have hM0 := (abs_nonneg (f 0)).trans (hM 0)
  have hi₁ : Integrable (fun x => f x*(K x-R x)) := weighted_integrable hf hM he
  have hi₂ : Integrable (fun x => (f x-f q)*R x) := by
    apply weighted_integrable (hf.sub measurable_const) (M:=M+M) _ h₀
    intro x; exact (abs_sub _ _).trans (add_le_add (hM x) (hM q))
  have hi₃ : Integrable (fun x => f q*R x) := h₀.const_mul _
  have hi₄ : Integrable (fun x => f x*(K x-R x)+(f x-f q)*R x) := hi₁.add hi₂
  have h₁ : (∫ x, f x*K x) = (∫ x, f x*(K x-R x))+(∫ x, (f x-f q)*R x)+f q := by
    have ha₁ : ∀ x, f x*K x=(f x*(K x-R x)+(f x-f q)*R x)+f q*R x := by intro x; ring
    simp_rw [ha₁]
    rw [integral_add hi₄ hi₃,integral_add hi₁ hi₂,integral_const_mul]
    change _+_+f q*(∫ x, ordinary r a g x)=_
    rw [hc,mul_one]
  change |(∫ x, f x*K x)-f q| ≤ _
  rw [h₁,add_sub_cancel_right]
  apply (abs_add_le ..).trans
  apply add_le_add
  · calc
      _ ≤ ∫ x, |f x*(K x-R x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x, M*|K x-R x| := integral_mono hi₁.abs (he.abs.const_mul M) (fun x => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_abs_error ha hg r) hM0
  · have hdisp : Integrable (fun x => |x-q| *R x) := by
      apply h₀.mono' ((by fun_prop : Measurable (fun x : ℝ => |x-q|)).aestronglyMeasurable.mul h₀.1)
      apply ae_of_all; intro x
      by_cases H : 0<x ∧ x<1
      · have hq : 0≤q := div_nonneg (by linarith) (by linarith)
        have hq' : q≤1 := (div_le_one (by linarith : 0<a+g)).mpr (by linarith)
        have hn : |x-q|≤1 := abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
        change abs (|x-q| *R x) ≤ R x
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (hnp x))]
        simpa using mul_le_mul_of_nonneg_right hn (hnp x)
      · change abs (|x-q| *R x) ≤ R x
        simp [R,ordinary_zero H]
    calc
      _ ≤ ∫ x, |(f x-f q)*R x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, L*(|x-q| *R x) := integral_mono hi₂.abs (hdisp.const_mul L) (fun x => by
        rw [abs_mul,abs_of_nonneg (hnp x),←mul_assoc]
        exact mul_le_mul_of_nonneg_right (hlip x q) (hnp x))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_abs_displacement ha hg r d hd) hL

end DelayedUrn
