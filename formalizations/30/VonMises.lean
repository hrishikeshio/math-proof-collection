import Mathlib

/-! # Three von Mises tests for a common transformation of the circle

Author: Hrishikesh Huilgolkar. Based on the three-input argument in
`von-mises-transformations/circle.md`, responding to Igor's MathOverflow question 173099.
-/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal

namespace VonMises

scoped instance circleMeas : MeasurableSpace Circle := borel Circle
scoped instance circleBorel : BorelSpace Circle := ⟨rfl⟩

/-- Haar measure on the unit circle. Its scale disappears upon exponential tilting. -/
abbrev arc : Measure Circle := Measure.haar

/-- The log weight in Cartesian natural parameters. -/
def score (p : ℝ × ℝ) (x : Circle) := p.1 * (x : ℂ).re + p.2 * (x : ℂ).im

theorem continuous_score (p : ℝ × ℝ) : Continuous (score p) :=
  (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)).add
    (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val))

/-- The actual normalized von Mises probability, including uniform at parameter zero. -/
def law (p : ℝ × ℝ) : Measure Circle := arc.tilted (score p)

theorem score_int (p : ℝ × ℝ) (μ : Measure Circle) [IsFiniteMeasure μ] :
    Integrable (fun x => Real.exp (score p x)) μ :=
  (continuous_score p).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

instance (p : ℝ × ℝ) : IsProbabilityMeasure (law p) :=
  isProbabilityMeasure_tilted (score_int p arc)

theorem retilt (p q : ℝ × ℝ) :
    (law p).tilted (score (q-p)) = law q := by
  rw [law, tilted_tilted (score_int p arc)]
  congr 1
  ext x
  simp [score]
  ring

private theorem logratio (p q : ℝ × ℝ) :
    ∃ k : ℝ, (fun x => Real.log (((law q).rnDeriv (law p) x).toReal)) =ᵐ[law p]
      fun x => score (q-p) x + k := by
  obtain h := log_rnDeriv_tilted_left_self (score_int (q-p) (law p))
  rw [retilt] at h
  exact ⟨_, h.trans <| ae_of_all _ fun x => sub_eq_add_neg _ _⟩

/-- Equality of genuinely pushed-forward laws gives the two log likelihoods up to an
additive constant. Measurable embeddings suffice. -/
theorem likelihood_contrast {T : Circle → Circle} (hT : MeasurableEmbedding T)
    {p q u v : ℝ × ℝ} (hp : (law p).map T = law u) (hq : (law q).map T = law v) :
    ∃ k : ℝ, ∀ᵐ (x : Circle) ∂arc, score (q-p) x = k + score (v-u) (T x) := by
  obtain ⟨a, ha⟩ := logratio p q
  obtain ⟨b, hb⟩ := logratio u v
  have hmap := hT.rnDeriv_map (law q) (law p)
  rw [hp, hq] at hmap
  rw [← hp, Filter.EventuallyEq, hT.ae_map_iff] at hb
  refine ⟨b-a, (absolutelyContinuous_tilted (score_int p arc)).ae_le ?_⟩
  filter_upwards [ha, hb, hmap] with x hx hy hz
  rw [hp] at hy
  rw [hz] at hy
  linarith

private def pt (u v : ℝ) (h : u^2+v^2=1) : Circle :=
  ⟨⟨u,v⟩, mem_sphere_zero_iff_norm.mpr <| by
    have h' : Complex.normSq ⟨u,v⟩ = 1 := by simpa [Complex.normSq_apply, pow_two] using h
    rw [Complex.normSq_eq_norm_sq] at h'
    nlinarith [norm_nonneg (⟨u,v⟩ : ℂ)]⟩

private theorem norm_identity (x : Circle) : (x : ℂ).re^2+(x : ℂ).im^2=1 := by
  simpa [Complex.normSq_apply, pow_two] using x.normSq_coe

theorem full (p : ℝ × ℝ) : arc ≪ law p :=
  absolutelyContinuous_tilted (score_int p arc)

/-- An almost-everywhere affine inverse on the unit circle, with full-support input
and output laws, comes from a rotation or a reflection. -/
theorem affine_rigidity (T : Circle → Circle) (hT : Measurable T)
    {p u : ℝ × ℝ} (hpush : (law p).map T = law u)
    (a b c d e f : ℝ)
    (hx : ∀ᵐ (x : Circle) ∂arc,
        (x:ℂ).re = a + c*(T x:ℂ).re + e*(T x:ℂ).im ∧
        (x:ℂ).im = b + d*(T x:ℂ).re + f*(T x:ℂ).im) :
    ∃ w : Circle, (∀ᵐ (x : Circle) ∂arc, T x = w*x) ∨ (∀ᵐ (x : Circle) ∂arc, T x = w*x⁻¹) := by
  let F (y : Circle) := (a+c*(y:ℂ).re+e*(y:ℂ).im)^2 + (b+d*(y:ℂ).re+f*(y:ℂ).im)^2
  have hF : ∀ y, F y = 1 := by
    have hy : ∀ᵐ x ∂(law p), F (T x) = 1 := by
      filter_upwards [(tilted_absolutelyContinuous arc (score p)).ae_le hx] with x h
      simpa only [F, ← h.1, ← h.2] using norm_identity x
    have hy' : ∀ᵐ y ∂((law p).map T), F y = 1 := (ae_map_iff hT.aemeasurable (measurableSet_eq_fun (show Measurable F by dsimp [F]; fun_prop) measurable_const)).mpr hy
    rw [hpush] at hy'
    have hall : F = fun _ => 1 := Measure.eq_of_ae_eq ((full u).ae_le hy')
      (by dsimp [F]; fun_prop) continuous_const
    exact congrFun hall
  have hm := hF (pt (-1) 0 (by norm_num))
  have hp' := hF (pt 1 0 (by norm_num))
  have hj := hF (pt 0 1 (by norm_num))
  have hn := hF (pt 0 (-1) (by norm_num))
  have hh := hF (pt (3/5) (4/5) (by norm_num))
  dsimp [F,pt] at hm hp' hj hn hh
  have hac : a*c+b*d=0 := by nlinarith only [hp',hm]
  have hae : a*e+b*f=0 := by nlinarith only [hj,hn]
  have hcenter : ∀ x : Circle, a*(x:ℂ).re+b*(x:ℂ).im = a^2+b^2 := by
    have hf : (fun x : Circle => a*(x:ℂ).re+b*(x:ℂ).im) = fun _ => a^2+b^2 := by
      apply Measure.eq_of_ae_eq (μ:=arc) _ (by fun_prop) continuous_const
      filter_upwards [hx] with x h
      rw [h.1, h.2]
      linear_combination (T x:ℂ).re * hac + (T x:ℂ).im * hae
    exact congrFun hf
  have ha := hcenter (pt 1 0 (by norm_num))
  have hb := hcenter (pt (-1) 0 (by norm_num))
  dsimp [pt] at ha hb
  have ha0 : a = 0 := by linarith
  subst a
  have hb0 : b = 0 := by nlinarith
  subst b
  have hc : c^2+d^2=1 := by nlinarith only [hp']
  have he : e^2+f^2=1 := by nlinarith only [hj]
  have ho : c*e+d*f=0 := by nlinarith only [hh,hc,he]
  let s := c*f-d*e
  have hs : s^2=1 := by
    dsimp [s]
    linear_combination (e^2+f^2)*hc + he - (c*e+d*f)*ho
  have h1 : s*c=f := by dsimp [s]; linear_combination f*hc - d*ho
  have h2 : s*d= -e := by dsimp [s]; linear_combination c*ho + (-e)*hc
  have hsign : (s-1)*(s+1)=0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp hsign with hs'|hs'
  · have hs' : s=1 := by linarith only [hs']
    rw [hs',one_mul] at h1 h2
    refine ⟨pt c (-d) (by nlinarith), Or.inl ?_⟩
    filter_upwards [hx] with x h
    apply Circle.ext
    rw [Circle.coe_mul]
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;>
      dsimp [pt] <;> rw [h.1,h.2] <;> rw [← h1, ← (show -d=e by linarith only [h2])] <;>
      first | linear_combination (-(T x:ℂ).re)*hc | linear_combination (-(T x:ℂ).im)*hc
  · have hs' : s= -1 := by linarith only [hs']
    rw [hs',neg_one_mul] at h1 h2
    refine ⟨pt c d hc, Or.inr ?_⟩
    filter_upwards [hx] with x h
    apply Circle.ext
    rw [Circle.coe_mul,Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;>
      dsimp [pt] <;> rw [h.1,h.2] <;> rw [← h1, ← neg_inj.mp h2] <;>
      first | linear_combination (-(T x:ℂ).re)*hc | linear_combination (-(T x:ℂ).im)*hc
/-- Three actual von Mises laws with affinely independent natural parameters
determine any injective Borel preserver up to one orthogonal motion, almost surely. -/
theorem three_laws {T : Circle → Circle} (hm : Measurable T) (hi : Function.Injective T)
    {p q r u v w : ℝ × ℝ}
    (indep : (q-p).1*(r-p).2 - (q-p).2*(r-p).1 ≠ 0)
    (hp : (law p).map T = law u) (hq : (law q).map T = law v)
    (hr : (law r).map T = law w) :
    ∃ z : Circle, (∀ᵐ (x : Circle) ∂arc, T x = z*x) ∨ (∀ᵐ (x : Circle) ∂arc, T x = z*x⁻¹) := by
  have hT := hm.measurableEmbedding hi
  obtain ⟨a,ha⟩ := likelihood_contrast hT hp hq
  obtain ⟨b,hb⟩ := likelihood_contrast hT hp hr
  let D := (q-p).1*(r-p).2 - (q-p).2*(r-p).1
  let solveX (A B : ℝ) := (A*(r-p).2 - B*(q-p).2)/D
  let solveY (A B : ℝ) := ((q-p).1*B - (r-p).1*A)/D
  apply affine_rigidity T hm hp (solveX a b) (solveY a b)
    (solveX (v-u).1 (w-u).1) (solveY (v-u).1 (w-u).1)
    (solveX (v-u).2 (w-u).2) (solveY (v-u).2 (w-u).2)
  filter_upwards [ha,hb] with x h1 h2
  dsimp only [score] at h1 h2
  constructor
  · trans ((a + score (v-u) (T x))*(r-p).2 - (b + score (w-u) (T x))*(q-p).2)/D
    · apply (eq_div_iff (show D ≠ 0 from indep)).2
      dsimp only [D,score]
      linear_combination (r-p).2*h1 - (q-p).2*h2
    · dsimp only [solveX,score]; ring
  · trans ((b + score (w-u) (T x))*(q-p).1 - (a + score (v-u) (T x))*(r-p).1)/D
    · apply (eq_div_iff (show D ≠ 0 from indep)).2
      dsimp only [D,score]
      linear_combination (q-p).1*h2 - (r-p).1*h1
    · dsimp only [solveY,score]; ring

/-- Tilts transported by an arclength-preserving embedding. -/
private theorem transport_score {T : Circle → Circle} (hT : MeasurableEmbedding T)
    (h : MeasurePreserving T arc arc) {p q : ℝ × ℝ}
    (hs : ∀ x, score q (T x) = score p x) : (law p).map T = law q := by
  have hn := h.integral_comp hT (fun x => Real.exp (score q x))
  simp_rw [hs] at hn
  ext s hsm
  rw [hT.map_apply, law, tilted_apply' _ _ (hT.measurable hsm), law, tilted_apply' _ _ hsm]
  rw [hn]
  conv_rhs => rw [← h.map_eq]
  rw [setLIntegral_map hsm]
  · simp_rw [hs, h.map_eq]
  · exact (((continuous_score q).rexp.measurable).div_const _).ennreal_ofReal
  · exact hT.measurable

private def rotated (w : Circle) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((w:ℂ).re*p.1-(w:ℂ).im*p.2, (w:ℂ).im*p.1+(w:ℂ).re*p.2)

theorem rotation_law (w : Circle) (p : ℝ × ℝ) :
    (law p).map (fun x => w*x) = law (rotated w p) := by
  apply transport_score ((MeasurableEquiv.mulLeft w).measurableEmbedding) (measurePreserving_mul_left arc w)
  intro x
  change score (rotated w p) (w*x) = score p x
  simp only [rotated,score,Circle.coe_mul,Complex.mul_re,Complex.mul_im]
  linear_combination (p.1*(x:ℂ).re+p.2*(x:ℂ).im)*norm_identity w

theorem inversion_law (p : ℝ × ℝ) :
    (law p).map (fun x => x⁻¹) = law (p.1,-p.2) := by
  apply transport_score (MeasurableEquiv.inv Circle).measurableEmbedding (Measure.measurePreserving_inv arc)
  intro x
  change score (p.1,-p.2) x⁻¹ = score p x
  simp [score]

theorem reflection_law (w : Circle) (p : ℝ × ℝ) :
    (law p).map (fun x => w*x⁻¹) = law (rotated w (p.1,-p.2)) := by
  rw [← rotation_law, ← inversion_law, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- A fixed measurable injection preserves the whole positive-concentration family exactly
when it agrees arclength-almost everywhere with a rotation or a reflection. -/
theorem common_injective_iff {T : Circle → Circle} (hm : Measurable T)
    (hi : Function.Injective T) :
    (∀ p : ℝ × ℝ, p ≠ 0 → ∃ q : ℝ × ℝ, q ≠ 0 ∧ (law p).map T = law q) ↔
    ∃ w : Circle, (∀ᵐ (x : Circle) ∂arc, T x = w*x) ∨
      (∀ᵐ (x : Circle) ∂arc, T x = w*x⁻¹) := by
  constructor
  · intro all
    obtain ⟨u,_,hu⟩ := all (1,1) (by norm_num)
    obtain ⟨v,_,hv⟩ := all (2,1) (by norm_num)
    obtain ⟨w,_,hw⟩ := all (1,2) (by norm_num)
    exact three_laws hm hi (by norm_num) hu hv hw
  · rintro ⟨w,h|h⟩ p hp
    · refine ⟨rotated w p, ?_, (Measure.map_congr ((tilted_absolutelyContinuous arc _).ae_le h)).trans
        (rotation_law w p)⟩
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp [rotated] at h1 h2
      apply hp
      apply Prod.ext
      · change p.1 = 0
        linear_combination (w:ℂ).re*h1 + (w:ℂ).im*h2 - p.1*norm_identity w
      · change p.2 = 0
        linear_combination (w:ℂ).re*h2 - (w:ℂ).im*h1 - p.2*norm_identity w
    · refine ⟨rotated w (p.1,-p.2), ?_, (Measure.map_congr ((tilted_absolutelyContinuous arc _).ae_le h)).trans
        (reflection_law w p)⟩
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp [rotated] at h1 h2
      apply hp
      apply Prod.ext
      · change p.1 = 0
        linear_combination (w:ℂ).re*h1 + (w:ℂ).im*h2 - p.1*norm_identity w
      · change p.2 = 0
        linear_combination (w:ℂ).im*h1 - (w:ℂ).re*h2 - p.2*norm_identity w

#print axioms common_injective_iff
#print axioms three_laws
end VonMises
