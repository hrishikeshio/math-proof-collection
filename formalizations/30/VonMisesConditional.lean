import VonMises

/-! # Conditional von Mises weights and antipodal chords -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal ComplexConjugate ProbabilityTheory

namespace VonMises

def posterior (T : Circle → Circle) (p : ℝ × ℝ) : Kernel Circle Circle :=
  condDistrib id T (law p)

instance (T : Circle → Circle) (p : ℝ × ℝ) : IsMarkovKernel (posterior T p) :=
  inferInstanceAs (IsMarkovKernel (condDistrib id T (law p)))

theorem joint (T : Circle → Circle) (p : ℝ × ℝ) :
    ((law p).map T) ⊗ₘ (posterior T p) = (law p).map (fun x => (T x, x)) :=
  compProd_map_condDistrib aemeasurable_id

theorem posterior_fiber {T : Circle → Circle} (hm : Measurable T) (p : ℝ × ℝ) :
    ∀ᵐ y ∂((law p).map T), ∀ᵐ x ∂(posterior T p y), T x = y := by
  apply Measure.ae_ae_of_ae_compProd (p:=fun t : Circle × Circle => T t.2 = t.1)
  rw [joint]
  apply (ae_map_iff (hm.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hm.comp measurable_snd) measurable_fst)).2
  exact ae_of_all _ fun _ => rfl

def ell (t : ℝ × ℝ) (μ : Measure Circle) := ∫ x, Real.exp (score t x) ∂μ

theorem ell_pos (t : ℝ × ℝ) (μ : Measure Circle) [IsFiniteMeasure μ] [NeZero μ] :
    0 < ell t μ := integral_exp_pos (score_int t μ)

private theorem tilt_push {T : Circle → Circle} (hm : Measurable T) (p t : ℝ × ℝ) :
    ((law p).tilted (score t)).map T =
      ((law p).map T).withDensity (fun y =>
        ENNReal.ofReal (ell t (posterior T p y) / ell t (law p))) := by
  let W (x : Circle) := ENNReal.ofReal (Real.exp (score t x) / ell t (law p))
  have hW : Measurable W := ((continuous_score t).rexp.measurable.div_const _).ennreal_ofReal
  have hh (y : Circle) : ∫⁻ x, W x ∂(posterior T p y) =
      ENNReal.ofReal (ell t (posterior T p y) / ell t (law p)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((score_int t _).div_const _) (ae_of_all _ fun x => div_nonneg (Real.exp_pos _).le (ell_pos t (law p)).le)]
    rw [integral_div]
    rfl
  ext s hs
  rw [Measure.map_apply hm hs, tilted_apply' _ _ (hm hs), withDensity_apply _ hs]
  change (∫⁻ x in T ⁻¹' s, W x ∂law p) = _
  simp_rw [← hh]
  have h := Measure.setLIntegral_compProd (μ:=(law p).map T) (κ:=posterior T p)
    (f:=fun v : Circle × Circle => W v.2) (hW.comp measurable_snd) hs MeasurableSet.univ
  rw [joint] at h
  have hmap := setLIntegral_map (μ:=law p) (f:=fun v : Circle × Circle => W v.2)
    (g:=fun x : Circle => (T x,x)) (hs.prod MeasurableSet.univ) (hW.comp measurable_snd)
    (hm.prodMk measurable_id)
  rw [hmap] at h
  simpa [Set.preimage,Set.prod] using h

/-- Conditional transform given the output, measured against a fixed positive input law. -/
theorem posterior_exp {T : Circle → Circle} (hm : Measurable T)
    {p q u v : ℝ × ℝ} (hp : (law p).map T = law u) (hq : (law q).map T = law v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ y ∂arc, ell (q-p) (posterior T p y) =
      c * Real.exp (score (v-u) y) := by
  have h := tilt_push hm p (q-p)
  rw [retilt p q, hq, hp, ← retilt u v, Measure.tilted] at h
  have hk : Measurable (fun y => ell (q-p) (posterior T p y)) :=
    ((continuous_score _).rexp.stronglyMeasurable.integral_kernel).measurable
  have h' := (withDensity_eq_iff_of_sigmaFinite
    (((continuous_score _).rexp.measurable.div_const _).ennreal_ofReal.aemeasurable)
    ((hk.div_const _).ennreal_ofReal.aemeasurable)).mp h
  refine ⟨ell (q-p) (law p) / ell (v-u) (law u), div_pos (ell_pos _ _) (ell_pos _ _), ?_⟩
  filter_upwards [(full u).ae_le h'] with y hy
  have hreal := congrArg ENNReal.toReal hy
  change (ENNReal.ofReal (Real.exp (score (v-u) y) / ell (v-u) (law u))).toReal =
    (ENNReal.ofReal (ell (q-p) (posterior T p y) / ell (q-p) (law p))).toReal at hreal
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (ell_pos _ _).le),
    ENNReal.toReal_ofReal (div_nonneg (ell_pos _ _).le (ell_pos _ _).le)] at hreal
  field_simp [(ell_pos (q-p) (law p)).ne', (ell_pos (v-u) (law u)).ne'] at hreal ⊢
  linarith only [hreal]

/-- A nonzero complex chord-sum determines its two unit endpoints up to exchange. -/
theorem chord_unique {x y z w : Circle}
    (hn : (x:ℂ)+(y:ℂ) ≠ 0) (hs : (x:ℂ)+(y:ℂ) = (z:ℂ)+(w:ℂ)) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  have hp (a b : Circle) : (conj ((a:ℂ)+(b:ℂ)))*((a:ℂ)*(b:ℂ)) = (a:ℂ)+(b:ℂ) := by
    rw [map_add, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, Circle.coe_inv, Circle.coe_inv]
    field_simp
    ring
  have hprod : (x:ℂ)*(y:ℂ) = (z:ℂ)*(w:ℂ) := by
    apply mul_left_cancel₀ (a:=conj ((x:ℂ)+(y:ℂ))) ((map_ne_zero (starRingEnd ℂ)).mpr hn)
    rw [hp x y, hs, hp z w]
  have root : ((x:ℂ)-(z:ℂ))*((x:ℂ)-(w:ℂ))=0 := by
    linear_combination (x:ℂ)*hs - hprod
  rcases mul_eq_zero.mp root with h|h
  · have hx := sub_eq_zero.mp h
    exact Or.inl ⟨Circle.ext hx,Circle.ext (by linear_combination hs-hx)⟩
  · have hx := sub_eq_zero.mp h
    exact Or.inr ⟨Circle.ext hx,Circle.ext (by linear_combination hs-hx)⟩

end VonMises
