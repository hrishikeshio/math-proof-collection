import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# A two-against-two counterexample for beta mixtures and two simplex models

Hrishikesh Huilgolkar, item 36 of the public proof collection.
The underlying question is Nguyen and Gupta, Remark 25, arXiv:2603.21914.
The four components here use mathlib's normalized beta probability densities.
-/

namespace TwoComponentMixtures

open ProbabilityTheory

private theorem gammaValues :
    Real.Gamma 2 = 1 ∧ Real.Gamma 3 = 2 ∧ Real.Gamma 4 = 6 := by
  constructor
  · convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num [Nat.factorial]
  constructor
  · convert Real.Gamma_nat_eq_factorial 2 using 1 <;> norm_num [Nat.factorial]
  · convert Real.Gamma_nat_eq_factorial 3 using 1 <;> norm_num [Nat.factorial]

private theorem components (x : ℝ) (h : 0 < x ∧ x < 1) :
    betaPDFReal 2 1 x = 2*x ∧ betaPDFReal 1 3 x = 3*(1-x)^2 ∧
    betaPDFReal 1 2 x = 2*(1-x) ∧ betaPDFReal 3 1 x = 3*x^2 := by
  obtain ⟨g₂, g₃, g₄⟩ := gammaValues
  norm_num [betaPDFReal, beta, h, g₂, g₃, g₄, Real.Gamma_one, Real.rpow_two]

noncomputable def mix (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (3/5 : ℝ) * f x + (2/5 : ℝ) * g x

/-- Equality holds even off the open unit interval, where both densities vanish. -/
theorem beta_mixture_eq :
    mix (betaPDFReal 2 1) (betaPDFReal 1 3) =
    mix (betaPDFReal 1 2) (betaPDFReal 3 1) := by
  funext x
  by_cases h : 0 < x ∧ x < 1
  · obtain ⟨a,b,c,d⟩ := components x h
    simp only [mix, a, b, c, d]
    ring
  · simp [mix, betaPDFReal, h]

/-- Point evaluations distinguish every pair of component density functions. -/
theorem distinct_components_at_quarter :
    [betaPDFReal 2 1 (1/4), betaPDFReal 1 3 (1/4),
     betaPDFReal 1 2 (1/4), betaPDFReal 3 1 (1/4)].Nodup := by
  obtain ⟨a,b,c,d⟩ := components (1/4) (by norm_num)
  norm_num [a,b,c,d]

theorem normalized_positive_weights :
    (0 : ℝ) < 3/5 ∧ (0 : ℝ) < 2/5 ∧ (3/5 : ℝ) + 2/5 = 1 := by norm_num

/-- Three categories, first stick beta, remaining stick uniform on its remainder. -/
noncomputable def generalizedDirichlet3 (a b : ℝ) (t : ℝ × ℝ) : ℝ :=
  if 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 < 1 then betaPDFReal a b t.1 / (1-t.1) else 0

/-- Three categories, beta total radius and a uniform angular split. -/
noncomputable def betaLiouville3 (a b : ℝ) (t : ℝ × ℝ) : ℝ :=
  if 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 < 1
  then betaPDFReal a b (t.1+t.2) / (t.1+t.2) else 0

theorem simplex_mixtures_eq (model : ℝ → ℝ → (ℝ × ℝ) → ℝ)
    (hm : model = generalizedDirichlet3 ∨ model = betaLiouville3) (t : ℝ × ℝ) :
    (3/5 : ℝ) * model 2 1 t + (2/5 : ℝ) * model 1 3 t =
    (3/5 : ℝ) * model 1 2 t + (2/5 : ℝ) * model 3 1 t := by
  by_cases h : 0 < t.1 ∧ 0 < t.2 ∧ t.1+t.2 < 1
  · rcases hm with rfl | rfl
    · simpa only [generalizedDirichlet3, if_pos h, ← mul_div_assoc, ← add_div, mix] using
        congrArg (fun u : ℝ => u / (1-t.1)) (congrFun beta_mixture_eq t.1)
    · simpa only [betaLiouville3, if_pos h, ← mul_div_assoc, ← add_div, mix] using
        congrArg (fun u : ℝ => u / (t.1+t.2)) (congrFun beta_mixture_eq (t.1+t.2))
  · rcases hm with rfl | rfl <;> simp [generalizedDirichlet3, betaLiouville3, h]

/-- Each simplex model has four pairwise different component densities.
For the stick model we fix the first stick at 1/4. For the radial model
we choose the two observed shares to sum to 1/4. -/
theorem simplex_components_separated (model : ℝ → ℝ → (ℝ × ℝ) → ℝ)
    (hm : model = generalizedDirichlet3 ∨ model = betaLiouville3) :
    ∃ t, 0 < t.1 ∧ 0 < t.2 ∧ t.1 + t.2 < 1 ∧
      [model 2 1 t, model 1 3 t, model 1 2 t, model 3 1 t].Nodup := by
  obtain ⟨a,b,c,d⟩ := components (1/4) (by norm_num)
  rcases hm with rfl | rfl
  · refine ⟨(1/4, 1/4), ?_⟩
    norm_num [generalizedDirichlet3, a, b, c, d]
  · refine ⟨(1/8, 1/8), ?_⟩
    norm_num [betaLiouville3, a, b, c, d]

open MeasureTheory
open scoped ENNReal

private theorem beta_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ betaPDFReal a b x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · simp [betaPDFReal, h]

private theorem real_mix_measure {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    volume.withDensity (fun x => ENNReal.ofReal (mix (betaPDFReal a b) (betaPDFReal c d) x)) =
    ENNReal.ofReal (3/5 : ℝ) • betaMeasure a b + ENNReal.ofReal (2/5 : ℝ) • betaMeasure c d := by
  have hmeas (u v : ℝ) : Measurable (betaPDF u v) :=
    (measurable_betaPDFReal u v).ennreal_ofReal
  have hfun : (fun x => ENNReal.ofReal (mix (betaPDFReal a b) (betaPDFReal c d) x)) =
      ENNReal.ofReal (3/5 : ℝ) • betaPDF a b + ENNReal.ofReal (2/5 : ℝ) • betaPDF c d := by
    funext x
    rw [mix, ENNReal.ofReal_add (mul_nonneg (by norm_num) (beta_nonneg ha hb x))
                                (mul_nonneg (by norm_num) (beta_nonneg hc hd x))]
    simp only [ENNReal.ofReal_mul (show (0:ℝ) ≤ 3/5 by norm_num),
      ENNReal.ofReal_mul (show (0:ℝ) ≤ 2/5 by norm_num), betaPDF, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hfun, withDensity_add_left ((hmeas a b).const_smul _) _,
    withDensity_smul _ (hmeas a b), withDensity_smul _ (hmeas c d)]
  rfl

/-- The two mixtures coincide as measures on all Borel sets. -/
theorem beta_probability_mixtures_eq :
    ENNReal.ofReal (3/5 : ℝ) • betaMeasure 2 1 + ENNReal.ofReal (2/5 : ℝ) • betaMeasure 1 3 =
    ENNReal.ofReal (3/5 : ℝ) • betaMeasure 1 2 + ENNReal.ofReal (2/5 : ℝ) • betaMeasure 3 1 := by
  rw [← real_mix_measure (a := 2) (b := 1) (c := 1) (d := 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ← real_mix_measure (a := 1) (b := 2) (c := 3) (d := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), beta_mixture_eq]

/-- The mixing distributions themselves differ as measures on ordered shape pairs.
The singleton {(2,1)} has positive mass only on the left. -/
theorem different_parameter_measures :
    ENNReal.ofReal (3/5 : ℝ) • Measure.dirac ((2,1) : ℝ × ℝ) +
        ENNReal.ofReal (2/5 : ℝ) • Measure.dirac (1,3) ≠
    ENNReal.ofReal (3/5 : ℝ) • Measure.dirac (1,2) +
        ENNReal.ofReal (2/5 : ℝ) • Measure.dirac (3,1) := by
  intro h
  have v := congrArg (fun μ : Measure (ℝ × ℝ) => μ {((2,1) : ℝ × ℝ)}) h
  norm_num [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply, smul_eq_mul, ENNReal.ofReal_eq_zero] at v

/-- The classical adjacent beta splitting identity, with the normalizing
constants proved from Gamma recurrence. -/
theorem adjacent_beta_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (a+b) * betaPDFReal a b x =
    a * betaPDFReal (a+1) b x + b * betaPDFReal a (b+1) x := by
  by_cases hx : 0 < x ∧ x < 1
  · have hs : 0 < a+b := by positivity
    have hxb : 0 < 1-x := by linarith [hx.2]
    have ba : beta (a+1) b = a/(a+b) * beta a b := by
      unfold beta
      rw [show a+1+b=a+b+1 by ring, Real.Gamma_add_one ha.ne', Real.Gamma_add_one hs.ne']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have bb : beta a (b+1) = b/(a+b) * beta a b := by
      unfold beta
      rw [show a+(b+1)=a+b+1 by ring, Real.Gamma_add_one hb.ne', Real.Gamma_add_one hs.ne']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    have xp : x ^ (a+1-1) = x^(a-1) * x := by
      rw [show a+1-1=(a-1)+1 by ring, Real.rpow_add hx.1, Real.rpow_one]
    have yp : (1-x) ^ (b+1-1) = (1-x)^(b-1) * (1-x) := by
      rw [show b+1-1=(b-1)+1 by ring, Real.rpow_add hxb, Real.rpow_one]
    simp only [betaPDFReal, if_pos hx, ba, bb, xp, yp]
    field_simp [(beta_pos ha hb).ne']
    ring
  · simp [betaPDFReal, hx]

/-- The four components of the counterexample vary over every positive real
shape pair. Both sides have total coefficient a²+ab+b²+a+b. -/
theorem two_against_two_identity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    a*(a+b+1) * betaPDFReal (a+1) b x + b*(b+1) * betaPDFReal a (b+2) x =
    b*(a+b+1) * betaPDFReal a (b+1) x + a*(a+1) * betaPDFReal (a+2) b x := by
  have h₁ := adjacent_beta_split (show 0 < a+1 by positivity) hb x
  have h₂ := adjacent_beta_split ha (show 0 < b+1 by positivity) x
  rw [show a+1+1=a+2 by ring] at h₁
  rw [show b+1+1=b+2 by ring] at h₂
  linear_combination a*h₁ - b*h₂

/-- Adding common independent randomness and applying any measurable observation
preserves the mixture identity as an equality of measures. -/
theorem randomized_observation_eq {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (ν : Measure A) [IsProbabilityMeasure ν] (g : ℝ × A → Y) (hg : Measurable g) :
    let M := fun a b => ((betaMeasure a b).prod ν).map g
    ENNReal.ofReal (3/5 : ℝ) • M 2 1 + ENNReal.ofReal (2/5 : ℝ) • M 1 3 =
    ENNReal.ofReal (3/5 : ℝ) • M 1 2 + ENNReal.ofReal (2/5 : ℝ) • M 3 1 := by
  let := isProbabilityMeasureBeta (α := 2) (by norm_num) (show (0:ℝ) < 1 by norm_num)
  let := isProbabilityMeasureBeta (α := 1) (by norm_num) (show (0:ℝ) < 3 by norm_num)
  let := isProbabilityMeasureBeta (α := 1) (by norm_num) (show (0:ℝ) < 2 by norm_num)
  let := isProbabilityMeasureBeta (α := 3) (by norm_num) (show (0:ℝ) < 1 by norm_num)
  have h := congrArg (fun μ : Measure ℝ => (μ.prod ν).map g) beta_probability_mixtures_eq
  simpa only [Measure.add_prod, Measure.prod_smul_left, Measure.map_add _ _ hg, Measure.map_smul]
    using h

/-- With J=m+2 categories, write the first m+1 coordinates of a point in the open
simplex explicitly. For the inverted model the input lies in the positive orthant. -/
inductive Family where
  | generalizedDirichlet
  | betaLiouville
  | invertedBetaLiouville

/-- The varying beta coordinate, and its common density multiplier in Lebesgue
coordinates, in the three models. The remaining simplex split is uniform. -/
noncomputable def coordinateAndFactor (family : Family) (m : ℕ) (scale : ℝ)
    (x : Fin (m+1) → ℝ) : ℝ × ℝ := by
  classical
  let s := ∑ i, x i
  let interior := (∀ i, 0 < x i) ∧ s < 1
  exact match family with
  | .generalizedDirichlet => (x 0, if interior then m.factorial / (1-x 0)^m else 0)
  | .betaLiouville => (s, if interior then m.factorial / s^m else 0)
  | .invertedBetaLiouville =>
      let r := s/(scale+s)
      (r, if 0 < scale ∧ ∀ i, 0 < x i
          then (m.factorial / r^m) * (scale/(scale+s)^(m+2)) else 0)

noncomputable def modelDensity (family : Family) (m : ℕ) (scale a b : ℝ)
    (x : Fin (m+1) → ℝ) : ℝ :=
  let z := coordinateAndFactor family m scale x
  z.2 * betaPDFReal a b z.1

/-- Simultaneous equality of the two two-component densities in all three
families and every dimension, including any positive inversion scale. -/
theorem all_model_mixtures_eq (family : Family) (m : ℕ) (scale : ℝ)
    (x : Fin (m+1) → ℝ) :
    (3/5 : ℝ) * modelDensity family m scale 2 1 x +
        (2/5 : ℝ) * modelDensity family m scale 1 3 x =
    (3/5 : ℝ) * modelDensity family m scale 1 2 x +
        (2/5 : ℝ) * modelDensity family m scale 3 1 x := by
  let z := coordinateAndFactor family m scale x
  have h := congrArg (fun t : ℝ => z.2*t) (congrFun beta_mixture_eq z.1)
  dsimp only [mix] at h
  dsimp only [modelDensity]
  linear_combination h

private theorem separated_by_factor {u : ℝ} (hu : 0 < u) :
    [u*betaPDFReal 2 1 (1/4), u*betaPDFReal 1 3 (1/4),
     u*betaPDFReal 1 2 (1/4), u*betaPDFReal 3 1 (1/4)].Nodup := by
  simpa only [List.map_cons, List.map_nil] using distinct_components_at_quarter.map
    (f := fun v : ℝ => u*v) (mul_right_injective₀ hu.ne')

/-- An interior witness at which the varying beta coordinate is 1/4 and every
common factor is positive. For the stick model put x₀=1/4 and all other
coordinates small. For the radial models divide the required total equally. -/
theorem model_separating_coordinate (family : Family) (m : ℕ) {scale : ℝ} (hs : 0 < scale) :
    ∃ x : Fin (m+1) → ℝ, (coordinateAndFactor family m scale x).1 = 1/4 ∧
      0 < (coordinateAndFactor family m scale x).2 := by
  classical
  have hn : (0:ℝ) < m+1 := by positivity
  have hf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  cases family with
  | generalizedDirichlet =>
    let x : Fin (m+1) → ℝ := Fin.cons (1/4) (fun _ => 1/(4*((m:ℝ)+1)))
    have hpos : ∀ i, 0 < x i := by
      intro i
      cases i using Fin.cases <;> simp [x]
      positivity
    have hsum : (∑ i, x i) < 1 := by
      rw [Fin.sum_univ_succ]
      simp [x]
      field_simp
      linarith
    refine ⟨x, ?_, ?_⟩
    · simp [coordinateAndFactor, x]
    · simp only [coordinateAndFactor, if_pos (And.intro hpos hsum)]
      change 0 < (m.factorial:ℝ) / (1-(1/4:ℝ))^m
      norm_num
      positivity
  | betaLiouville =>
    let x : Fin (m+1) → ℝ := fun _ => (1/4)/((m:ℝ)+1)
    have hpos : ∀ i, 0 < x i := fun _ => div_pos (by norm_num) hn
    have hsum : (∑ i, x i) = 1/4 := by simp [x]; field_simp
    refine ⟨x, ?_, ?_⟩
    · simp [coordinateAndFactor, hsum]
    · simp only [coordinateAndFactor, hsum, if_pos (And.intro hpos (show (1/4:ℝ) < 1 by norm_num))]
      positivity
  | invertedBetaLiouville =>
    let x : Fin (m+1) → ℝ := fun _ => (scale/3)/((m:ℝ)+1)
    have hpos : ∀ i, 0 < x i := fun _ => div_pos (div_pos hs (by norm_num)) hn
    have hsum : (∑ i, x i) = scale/3 := by simp [x]; field_simp
    have hrad : scale/3/(scale+scale/3) = 1/4 := by field_simp; ring
    refine ⟨x, ?_, ?_⟩
    · simp [coordinateAndFactor, hsum, hrad]
    · simp only [coordinateAndFactor, hsum, hrad, if_pos (And.intro hs hpos)]
      positivity

/-- The four components have pairwise distinct densities in every displayed
model, so this equality cannot be explained by relabeling two components. -/
theorem all_model_components_separated (family : Family) (m : ℕ) {scale : ℝ}
    (hs : 0 < scale) :
    ∃ x : Fin (m+1) → ℝ, [modelDensity family m scale 2 1 x, modelDensity family m scale 1 3 x,
      modelDensity family m scale 1 2 x, modelDensity family m scale 3 1 x].Nodup := by
  obtain ⟨x,hx,hp⟩ := model_separating_coordinate family m hs
  exact ⟨x, by simpa [modelDensity, hx] using separated_by_factor hp⟩

end TwoComponentMixtures

#print axioms TwoComponentMixtures.beta_probability_mixtures_eq
#print axioms TwoComponentMixtures.simplex_mixtures_eq
#print axioms TwoComponentMixtures.simplex_components_separated
#print axioms TwoComponentMixtures.randomized_observation_eq
#print axioms TwoComponentMixtures.all_model_mixtures_eq
#print axioms TwoComponentMixtures.all_model_components_separated
#print axioms TwoComponentMixtures.different_parameter_measures
#print axioms TwoComponentMixtures.two_against_two_identity
