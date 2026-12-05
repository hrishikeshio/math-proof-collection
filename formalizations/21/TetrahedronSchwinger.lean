import Mathlib

/-!
# The scalar Schwinger identity in the broken-stick integral

Hrishikesh Huilgolkar. This verifies an analytic input used in Vamshi
Jandhyala's 2026 tetrahedron integral. The proof pairs the substitutions
u ↦ a/u and u ↦ u−a/u in a positive Gaussian integral.
-/
namespace TetrahedronSchwinger
open Real MeasureTheory Set
open scoped ENNReal Topology
private noncomputable def ψ (a u : ℝ) := u-a/u
private noncomputable def gaussian (x : ℝ) := ENNReal.ofReal (Real.exp (-x^2))

private lemma reduce_lintegral {f df : ℝ → ℝ} {target : Set ℝ} (hg : f '' Ioi 0=target)
    (hd : ∀ x : ℝ, 0<x → HasDerivAt f (df x) x) (hj : InjOn f (Ioi 0)) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in target, g x = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (|df u|)*g (f u) := by
  rw [←hg]
  exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (fun u hu => (hd _ hu).hasDerivWithinAt) hj g

private lemma reciprocal_substitution (a : ℝ) (ha : 0<a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi (0:ℝ), g u = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (a/u^2)*g (a/u) := by
  have he : (fun u : ℝ => a/u) '' Ioi 0=Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact div_pos ha hu
    · intro hx
      refine ⟨a/x,div_pos ha hx,?_⟩
      field_simp
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt (fun x : ℝ => a/x) (-(a/x^2)) x := by
    have hdx : HasDerivAt (fun y : ℝ => a/y) ((0*x-a*1)/x^2) x :=
      (hasDerivAt_const x a).div (hasDerivAt_id x) hx.ne'
    simpa only [zero_mul,mul_one,zero_sub,neg_div] using hdx
  have hj : InjOn (fun u : ℝ => a/u) (Ioi 0) := by
    intro x hx y hy h
    have hh := (div_eq_div_iff hx.ne' hy.ne').mp h
    nlinarith
  rw [reduce_lintegral he hd hj g]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp [abs_of_nonpos (neg_nonpos.mpr (div_nonneg ha.le (sq_nonneg u)))]

private theorem psi_range {a : ℝ} (ha : 0<a) : ψ a '' Ioi 0=univ := by
  apply Set.eq_univ_of_forall
  intro y
  let t := Real.sqrt (y^2+4*a)
  have ht : 0≤t := Real.sqrt_nonneg _
  have ht2 : t^2=y^2+4*a := Real.sq_sqrt (by positivity)
  have hy : 0<y+t := by
    by_contra! h
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr (show y≤t by linarith))]
  refine ⟨(y+t)/2,by exact half_pos hy,?_⟩
  unfold ψ
  field_simp
  nlinarith

private lemma psi_deriv (a x : ℝ) (hx : 0<x) :
    HasDerivAt (ψ a) (1+a/x^2) x := by
  have hdx : HasDerivAt (ψ a) (1-(0*x-a*1)/x^2) x :=
    (hasDerivAt_id x).sub ((hasDerivAt_const x a).div (hasDerivAt_id x) hx.ne')
  simpa only [zero_mul,mul_one,zero_sub,neg_div,sub_neg_eq_add] using hdx

private lemma psi_inj (a : ℝ) (ha : 0<a) : InjOn (ψ a) (Ioi 0) := by
  have h : StrictMonoOn (ψ a) (Ioi 0) := by
    intro x hx y hy hxy
    have hd : a/y < a/x := div_lt_div_of_pos_left ha hx hxy
    unfold ψ
    linarith
  exact h.injOn

private theorem gaussian_mass : (∫⁻ x : ℝ, gaussian x)=ENNReal.ofReal (Real.sqrt Real.pi) := by
  have hi := integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)
  have hh := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le)
  have hG : (∫ x : ℝ, Real.exp (-x^2))=Real.sqrt Real.pi := by simpa using integral_gaussian 1
  simpa [gaussian,hG] using hh.symm

/-- The transformed Gaussian on the positive half-line has exactly half
the full Gaussian mass. -/
theorem paired_half_gaussian {a : ℝ} (ha : 0<a) :
    2*(∫⁻ u in Ioi (0:ℝ), gaussian (ψ a u)) = ENNReal.ofReal (Real.sqrt Real.pi) := by
  let g := fun u => gaussian (ψ a u)
  have hm : Measurable g := by unfold g gaussian ψ; fun_prop
  have hg := reciprocal_substitution a ha g
  have hpair : (∫⁻ u in Ioi (0:ℝ), g u) =
      ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (a/u^2)*g u := by
    rw [hg]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hw : ψ a (a/u) = -ψ a u := by unfold ψ; field_simp; ring
    simp [g,gaussian,hw]
  have hh := reduce_lintegral (psi_range ha) (psi_deriv a) (psi_inj a ha) gaussian
  rw [Measure.restrict_univ,gaussian_mass] at hh
  rw [hh]
  calc
    2 * (∫⁻ u in Ioi (0:ℝ), g u) = (∫⁻ u in Ioi (0:ℝ), g u) +
        ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (a/u^2)*g u := by rw [←hpair,two_mul]
    _ = ∫⁻ u in Ioi (0:ℝ), g u+ENNReal.ofReal (a/u^2)*g u := (lintegral_add_left hm _).symm
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hn : 0≤a/u^2 := div_nonneg ha.le (sq_nonneg _)
      change g u+ENNReal.ofReal (a/u^2)*g u=ENNReal.ofReal (|1+a/u^2|)*g u
      rw [abs_of_nonneg (by linarith : 0≤1+a/u^2),ENNReal.ofReal_add (by norm_num) hn,
        add_mul,ENNReal.ofReal_one,one_mul]

/-- The Schwinger representation in the source paper, with its normalizing
factor moved to the right. All integrals in this statement are nonnegative. -/
theorem schwinger (l : ℝ) (hl : 0<l) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((Real.sqrt t)⁻¹*
        Real.exp (-(t*l^2)-1/(4*t)))) =
        ENNReal.ofReal (Real.sqrt Real.pi * Real.exp (-l)/l) := by
  let f := fun u : ℝ => (u/l)^2
  have hmap : f '' Ioi 0=Ioi 0 := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact sq_pos_of_pos (div_pos hu hl)
    · intro ht
      refine ⟨l*Real.sqrt t,mul_pos hl (Real.sqrt_pos.mpr ht),?_⟩
      simp [f,hl.ne',Real.sq_sqrt ht.le]
  have hder (u : ℝ) (_ : 0<u) : HasDerivAt f (2*u/l^2) u := by
    have h1 : HasDerivAt (fun v:ℝ => v/l) (1/l) u := (hasDerivAt_id u).div_const l
    have h2 : HasDerivAt f ((2:ℝ)*(u/l)^(2-1:ℕ)*(1/l)) u := h1.pow 2
    convert h2 using 1
    ring
  have hinj : InjOn f (Ioi 0) := by
    intro u hu v hv hh
    have he : u/l=v/l := by
      have hp := div_pos hu hl
      have hq := div_pos hv hl
      change (u/l)^2=(v/l)^2 at hh
      nlinarith [sq_nonneg (u/l-v/l)]
    exact (div_left_inj' hl.ne').mp he
  rw [reduce_lintegral hmap hder hinj]
  let g := fun u => gaussian (ψ (l/2) u)
  have hg : Measurable g := by unfold g gaussian ψ; fun_prop
  calc
    _ = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-l)/l)*(2*g u) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu' : 0<u := hu
      have hv := div_pos hu' hl
      have hz : -((u/l)^2*l^2)-1/(4*(u/l)^2) = -l-(ψ (l/2) u)^2 := by
        unfold ψ
        field_simp
        ring
      have ha : 0≤2*u/l^2 := by positivity
      change ENNReal.ofReal (|2*u/l^2|)*ENNReal.ofReal
         ((Real.sqrt ((u/l)^2))⁻¹*Real.exp (-((u/l)^2*l^2)-1/(4*(u/l)^2))) = ENNReal.ofReal (Real.exp (-l)/l)*(2*g u)
      rw [abs_of_nonneg ha,Real.sqrt_sq hv.le,hz,sub_eq_add_neg,Real.exp_add]
      unfold g gaussian
      rw [←ENNReal.ofReal_mul ha, show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
        ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = _ := by
      have h2 : Measurable (fun u => 2*g u) := measurable_const.mul hg
      rw [lintegral_const_mul (f:=fun u => 2*g u) _ h2,lintegral_const_mul 2 hg,
        paired_half_gaussian (half_pos hl),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

#print axioms schwinger
end TetrahedronSchwinger



