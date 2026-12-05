import LimitingLaw

/-! Weak convergence of the actual finite-time probability measures. -/
noncomputable section
namespace DelayedUrn
open MeasureTheory Real Filter
open scoped ENNReal Topology

private def mixLaw (a g : ℝ) (ha : 1≤a) (hg : 1≤g) (μ ν : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ := by
  refine ⟨ENNReal.ofReal (a/(a+g)) • (μ : Measure ℝ) + ENNReal.ofReal (g/(a+g)) • (ν : Measure ℝ), ⟨?_⟩⟩
  have hp : 0<a+g := by linarith
  simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_add (div_nonneg (by linarith) hp.le) (div_nonneg (by linarith) hp.le),
    ←add_div,div_self hp.ne',ENNReal.ofReal_one]

/-- Finite law of the active red proportion from a state with one waiting ball.
Each transition samples from the active masses and then incorporates the waiting color. -/
def drawLaw : (n : ℕ) → Bool → (a g : ℝ) → 1≤a → 1≤g → ProbabilityMeasure ℝ
  | 0, _, a, g, _, _ => ⟨Measure.dirac (a/(a+g)),inferInstance⟩
  | n+1, true, a, g, ha, hg =>
    mixLaw a g ha hg (drawLaw n true (a+1) g (by linarith) hg) (drawLaw n false (a+1) g (by linarith) hg)
  | n+1, false, a, g, ha, hg =>
    mixLaw a g ha hg (drawLaw n true a (g+1) ha (by linarith)) (drawLaw n false a (g+1) ha (by linarith))

def urnLaw (n : ℕ) (a g : ℝ) (ha : 1≤a) (hg : 1≤g) : ProbabilityMeasure ℝ :=
  mixLaw a g ha hg (drawLaw n true a g ha hg) (drawLaw n false a g ha hg)

private theorem integrate_mix (f : ℝ → ℝ) (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x|≤M)
    (a g : ℝ) (ha : 1≤a) (hg : 1≤g) (μ ν : ProbabilityMeasure ℝ) :
    ∫ x, f x ∂(mixLaw a g ha hg μ ν) =
      a/(a+g)*(∫ x, f x ∂μ)+g/(a+g)*(∫ x, f x ∂ν) := by
  have i (m : ProbabilityMeasure ℝ) : Integrable f (m : Measure ℝ) :=
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)
  have hap : 0≤a/(a+g) := div_nonneg (by linarith) (by linarith)
  have hgp : 0≤g/(a+g) := div_nonneg (by linarith) (by linarith)
  change (∫ x, f x ∂(ENNReal.ofReal (a/(a+g)) • (μ : Measure ℝ) + ENNReal.ofReal (g/(a+g)) • (ν : Measure ℝ)))=_
  rw [integral_add_measure ((i μ).smul_measure ENNReal.ofReal_ne_top) ((i ν).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal hap,ENNReal.toReal_ofReal hgp,smul_eq_mul]

private theorem integrate_drawLaw (f : ℝ → ℝ) (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x|≤M)
    (n : ℕ) (r : Bool) (a g : ℝ) (ha : 1≤a) (hg : 1≤g) :
    ∫ x, f x ∂(drawLaw n r a g ha hg)=expectation n (observable f) r a g := by
  induction n generalizing r a g with
  | zero => exact integral_dirac f _
  | succ n ih =>
    cases r <;> simp only [drawLaw,integrate_mix f hf hM,ih,expectation,step,if_true,
      Bool.false_eq_true,if_false]

private theorem initial_measurable {a g : ℝ} (ha : 1≤a) (hg : 1≤g) : Measurable (initialDensity a g) := by
  have h : initialDensity a g = fun x =>
      a/(a+g)*density true a g x+g/(a+g)*density false a g x :=
    funext fun x => (initial_mixture (by linarith : 0<a) (by linarith : 0<g) x).symm
  rw [h]
  exact ((measurable_density true a g).const_mul _).add ((measurable_density false a g).const_mul _)

private theorem initial_nonneg {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (x : ℝ) : 0 ≤ initialDensity a g x := by
  by_cases h : 0<x ∧ x<1
  · have g₀ := Gamma_pos_of_pos (show 0<a+g by linarith)
    have g₁ := Gamma_pos_of_pos (show 0<a+1-x by linarith [h.2])
    have g₂ := Gamma_pos_of_pos (show 0<g+1-(1-x) by linarith [h.1])
    have hx := h.1
    have hy : 0<1-x := by linarith [h.2]
    simp only [initialDensity,if_pos h,kernel,factor]
    positivity
  · simp [initialDensity,h]

def limitLaw (a g : ℝ) (ha : 1≤a) (hg : 1≤g) : ProbabilityMeasure ℝ := by
  refine ⟨volume.withDensity (fun x => ENNReal.ofReal (initialDensity a g x)),⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hi : Integrable (initialDensity a g) := by
    by_contra hh
    have h := integral_undef hh
    rw [initialDensity_integral ha hg] at h
    exact one_ne_zero h
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (initial_nonneg ha hg)),
    initialDensity_integral ha hg,ENNReal.ofReal_one]

theorem density_formula (a g x : ℝ) (hx : 0<x) (hx' : x<1) :
    initialDensity a g x = (a*g*Gamma (a+g)/(a+g)) *
      (x^(a-1-x)*(1-x)^(g-2+x))/(Gamma (a+1-x)*Gamma (g+x)) := by
  simp only [initialDensity,if_pos (And.intro hx hx'),kernel,factor,
    show g-1-(1-x)=g-2+x by ring,show g+1-(1-x)=g+x by ring]
  rw [div_mul_eq_div_div]
  ring

/-- The distribution of the active red fraction converges weakly to the
probability measure with the given Gamma density, for every pair of positive
integer initial counts (and all real starting masses at least one). -/
theorem weak_convergence (a g : ℝ) (ha : 1≤a) (hg : 1≤g) :
    Tendsto (fun n => urnLaw n a g ha hg) atTop (𝓝 (limitLaw a g ha hg)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  have hM (x : ℝ) : |f x| ≤ C+|f 0| := by
    have h := hC x 0
    rw [Real.dist_eq] at h
    simpa only [sub_add_cancel] using (abs_add_le (f x-f 0) (f 0)).trans (add_le_add h (le_refl |f 0|))
  have lim := red_fraction_limiting_law ha hg f hL.continuous.measurable hM L.coe_nonneg
    (fun x y => by simpa only [Real.dist_eq] using hL.dist_le_mul x y)
  have he (n : ℕ) : (∫ x, f x ∂(urnLaw n a g ha hg))=urnExpectation n f a g := by
    unfold urnLaw urnExpectation
    rw [integrate_mix f hL.continuous.measurable hM,integrate_drawLaw f hL.continuous.measurable hM,
      integrate_drawLaw f hL.continuous.measurable hM]
  simp_rw [he]
  change Tendsto _ _ (𝓝 (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (initialDensity a g x))))
  rw [integral_withDensity_eq_integral_toReal_smul (initial_measurable ha hg).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  simpa only [ENNReal.toReal_ofReal (initial_nonneg ha hg _),smul_eq_mul,mul_comm] using lim

#print axioms weak_convergence
#print axioms density_formula
end DelayedUrn
