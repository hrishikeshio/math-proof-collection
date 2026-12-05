import VonMises

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Complex
namespace VonMises

def chord (x : Circle × Circle) : ℂ := (x.1:ℂ)+(x.2:ℂ)
@[fun_prop] theorem continuous_chord : Continuous chord :=
  (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

def chordLaw (μ ν : Measure Circle) : Measure ℂ := (μ.prod ν).map chord

private theorem mgf_chord (μ ν : Measure Circle) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : StrongDual ℝ ℂ) (t : ℝ) :
    mgf (fun x : Circle × Circle => L (chord x)) (μ.prod ν) t =
    (∫ x, Real.exp (score (t*L 1,t*L I) x) ∂μ) *
    (∫ x, Real.exp (score (t*L 1,t*L I) x) ∂ν) := by
  have hL (x : Circle) : t*L (x:ℂ) = score (t*L 1,t*L I) x := by
    have hz : (x:ℂ).re • (1:ℂ) + (x:ℂ).im • I = (x:ℂ) := by
      simpa only [Complex.real_smul,mul_one] using Complex.re_add_im (x:ℂ)
    conv_lhs => rw [← hz, map_add,map_smul,map_smul]
    dsimp [score]
    ring
  rw [mgf, ← integral_prod_mul]
  congr 1
  funext x
  change Real.exp (t * L ((x.1:ℂ)+(x.2:ℂ))) = _
  rw [map_add,mul_add,hL,hL,Real.exp_add]

/-- On the circle, products of all the exponential moments determine the law of the chord sum. -/
theorem chordLaw_eq {μ ν μ' ν' : Measure Circle}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (h : ∀ u : ℝ × ℝ,
      (∫ a, Real.exp (score u a) ∂μ)*(∫ b, Real.exp (score u b) ∂ν) =
      (∫ a, Real.exp (score u a) ∂μ')*(∫ b, Real.exp (score u b) ∂ν')) :
    chordLaw μ ν = chordLaw μ' ν' := by
  let : IsFiniteMeasure (chordLaw μ ν) := inferInstanceAs (IsFiniteMeasure ((μ.prod ν).map chord))
  let : IsFiniteMeasure (chordLaw μ' ν') := inferInstanceAs (IsFiniteMeasure ((μ'.prod ν').map chord))
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  let X := fun x : Circle × Circle => L (chord x)
  have hx : Continuous X := L.continuous.comp continuous_chord
  have hmg : mgf X (μ.prod ν) = mgf X (μ'.prod ν') :=
    funext fun t => (mgf_chord μ ν L t).trans ((h _).trans (mgf_chord μ' ν' L t).symm)
  have hint : integrableExpSet X (μ.prod ν) = univ := by
    ext t
    simp only [mem_univ, iff_true, integrableExpSet, mem_ofPred_eq]
    exact (continuous_const.mul hx).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := eqOn_complexMGF_of_mgf hmg (x := (1:ℝ)*Complex.I) (by simp [hint])
  rw [complexMGF_mul_I hx.aemeasurable,complexMGF_mul_I hx.aemeasurable] at hh
  simpa [chordLaw,Measure.map_map L.continuous.measurable continuous_chord.measurable,Function.comp_def,X] using hh

end VonMises
