import VonMisesConditional
import VonMisesChord

/-! # Measurable maps preserving the von Mises family

Compare the chord laws of conditional draws at two distinct antipodal pairs.
Their common law must concentrate at zero. This forces almost every
conditional input law to concentrate at a single point.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal ProbabilityTheory

namespace VonMises

private def chordFiber (T : Circle → Circle) (a : Circle) :=
  {v : Circle × Circle | T v.1 = a ∧ T v.2 = -a ∧ chord v ≠ 0}

private theorem chordFiber_meas {T : Circle → Circle} (hm : Measurable T) (a : Circle) :
    MeasurableSet (chordFiber T a) :=
  (measurableSet_eq_fun (hm.comp measurable_fst) measurable_const).inter
    ((measurableSet_eq_fun (hm.comp measurable_snd) measurable_const).inter
    (measurableSet_eq_fun continuous_chord.measurable measurable_const).compl)

private theorem chordFiber_inj (T : Circle → Circle) (a : Circle) : InjOn chord (chordFiber T a) := by
  intro x hx y hy he
  obtain h|h := chord_unique hx.2.2 he
  · exact Prod.ext h.1 h.2
  · exact False.elim <| (Circle.neg_ne_self a) <| hy.2.1.symm.trans ((congrArg T h.1).symm.trans hx.1)

private def visibleChords (T : Circle → Circle) (a : Circle) := insert (0:ℂ) (chord '' chordFiber T a)

private theorem visibleChords_meas {T : Circle → Circle} (hm : Measurable T) (a : Circle) :
    MeasurableSet (visibleChords T a) :=
  ((chordFiber_meas hm a).image_of_measurable_injOn continuous_chord.measurable (chordFiber_inj _ _)).insert _

private theorem fibers_visible {T : Circle → Circle} (hm : Measurable T) (a : Circle)
    (μ ν : Measure Circle) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : ∀ᵐ x ∂μ, T x = a) (hy : ∀ᵐ y ∂ν, T y = -a) :
    ∀ᵐ s ∂(chordLaw μ ν), s ∈ visibleChords T a := by
  apply (ae_map_iff continuous_chord.measurable.aemeasurable (visibleChords_meas hm a)).2
  filter_upwards [((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).ae hx),
    ((Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae hy)] with v hv hw
  by_cases h : chord v = 0
  · exact Or.inl h
  · exact Or.inr ⟨v,⟨hv,hw,h⟩,rfl⟩

private theorem separates (T : Circle → Circle) {a b : Circle} (h : b ≠ a) (h' : b ≠ -a)
    {v : ℂ} (hx : v ∈ visibleChords T a) (hy : v ∈ visibleChords T b) : v=0 := by
  rcases hx with e|⟨x,hx,hxs⟩
  · exact e
  rcases hy with e|⟨y,hy,hys⟩
  · exact e
  obtain e|e := chord_unique hx.2.2 (hxs.trans hys.symm)
  · exact False.elim <| h (hy.1.symm.trans ((congrArg T e.1).symm.trans hx.1))
  · exact False.elim <| h' (hy.1.symm.trans ((congrArg T e.2).symm.trans hx.2.1))

private theorem ell_cont (μ : Measure Circle) [IsFiniteMeasure μ] :
    Continuous (fun t => ell t μ) := by
  have h : Continuous (fun v : (ℝ × ℝ) × Circle => Real.exp (score v.1 v.2)) := by
    unfold score
    fun_prop
  simpa [ell] using (continuous_parametric_integral_of_continuous (μ:=μ)
    (f:=fun t x => Real.exp (score t x)) h (isCompact_univ (X:=Circle)))

private def base : ℝ × ℝ := (Real.pi,0)
private def coord (q : ℚ × ℚ) : ℝ × ℝ := (q.1,q.2)

private theorem base_ne (q : ℚ × ℚ) : base + coord q ≠ 0 := by
  intro h
  have h' := congrArg Prod.fst h
  change Real.pi + (q.1:ℝ) = 0 at h'
  apply (irrational_pi.ne_rat (-q.1))
  push_cast
  linarith

/-- Countable set of nonzero tests, a rational translate of (π,0) in natural-parameter space. -/
def testParameter (q : ℚ × ℚ) := base + coord q

private theorem posterior_is_point_mass {T : Circle → Circle} (hm : Measurable T)
    (all : ∀ q : ℚ × ℚ, ∃ v, (law (testParameter q)).map T = law v) {u : ℝ × ℝ}
    (hp : (law base).map T = law u) :
    ∀ᵐ y ∂arc, ∃ z : Circle, ∀ᵐ x ∂posterior T base y, x=z := by
  let K := posterior T base
  have hq (q : ℚ × ℚ) : ∃ (c : ℝ) (v : ℝ × ℝ),
      ∀ᵐ y ∂arc, ell (coord q) (K y) = c * Real.exp (score v y) := by
    obtain ⟨v,hv⟩ := all q
    change (law (base+coord q)).map T = law v at hv
    obtain ⟨c,_,h⟩ := posterior_exp hm hp hv
    exact ⟨c,v-u,by simpa [K] using h⟩
  choose C B hC using hq
  have hneg : MeasurePreserving (fun x : Circle => -x) arc arc := by
    convert measurePreserving_mul_left arc (-1 : Circle) using 1
    ext x
    simp
  have hA := ae_all_iff.2 hC
  let g (y : Circle) := ∀ q : ℚ × ℚ,
    ell (coord q) (K y) * ell (coord q) (K (-y)) = C q ^ 2
  have hg : ∀ᵐ y ∂arc, g y := by
    filter_upwards [hA,hneg.quasiMeasurePreserving.ae hA] with y hy hy'
    intro q
    rw [hy q, hy' q]
    have hscore : score (B q) (-y) = -score (B q) y := by
      simp [score]; ring
    rw [hscore,Real.exp_neg]
    field_simp
  have hF : ∀ᵐ y ∂arc, ∀ᵐ x ∂(K y), T x = y := by
    have h := posterior_fiber hm base
    rw [hp] at h
    exact (full u).ae_le h
  have hh := hg.and (hF.and (hneg.quasiMeasurePreserving.ae hF))
  filter_upwards [hh] with y hy
  let : Nontrivial Circle := ⟨⟨-1,1,Circle.neg_ne_self _⟩⟩
  obtain ⟨z,hz,hzy,hza⟩ := (hh.and ((arc.ae_ne y).and (arc.ae_ne (-y)))).exists
  have he : chordLaw (K y) (K (-y)) = chordLaw (K z) (K (-z)) := by
    apply chordLaw_eq
    intro t
    have hd : DenseRange coord :=
      (Rat.denseRange_cast (𝕜:=ℝ)).prodMap (Rat.denseRange_cast (𝕜:=ℝ))
    exact hd.induction_on t
      (isClosed_eq ((ell_cont (K y)).mul (ell_cont (K (-y))))
        ((ell_cont (K z)).mul (ell_cont (K (-z)))))
      (fun q => (hy.1 q).trans (hz.1 q).symm)
  have yvis := fibers_visible hm y (K y) (K (-y)) hy.2.1 hy.2.2
  have zvis := fibers_visible hm z (K z) (K (-z)) hz.2.1 hz.2.2
  rw [← he] at zvis
  have hf : ∀ᵐ v ∂chordLaw (K y) (K (-y)), v=0 := by
    filter_upwards [yvis,zvis] with v h1 h2 using separates T hzy hza h1 h2
  have hzero := (ae_map_iff continuous_chord.measurable.aemeasurable (measurableSet_singleton (0:ℂ))).1 hf
  have hrev := (Measure.ae_ae_comm (p:=fun x z : Circle => chord (x,z)=0)
    (measurableSet_eq_fun continuous_chord.measurable measurable_const)).1
      (Measure.ae_ae_of_ae_prod hzero)
  obtain ⟨v,hv⟩ := hrev.exists
  refine ⟨-v, ?_⟩
  filter_upwards [hv] with x hx
  exact Circle.ext (show (x:ℂ) = -(v:ℂ) by
    change (x:ℂ)+(v:ℂ)=0 at hx
    linear_combination hx)

private theorem raw_contrast {T : Circle → Circle} (hm : Measurable T) {u : ℝ × ℝ}
    (hp : (law base).map T = law u)
    (hdir : ∀ᵐ y ∂arc, ∃ z : Circle, ∀ᵐ x ∂posterior T base y, x=z)
    (t v : ℝ × ℝ) (hq : (law (base+t)).map T = law v) :
    ∃ a : ℝ, ∀ᵐ x ∂arc, score t x = a+score (v-u) (T x) := by
  obtain ⟨c,hpos,hc⟩ := posterior_exp hm hp hq
  simp only [add_sub_cancel_left] at hc
  have hpost : ∀ᵐ y ∂((law base).map T), ∀ᵐ x ∂posterior T base y,
      score t x = Real.log c + score (v-u) y := by
    rw [hp]
    apply (tilted_absolutelyContinuous arc (score u)).ae_le
    filter_upwards [hc,hdir] with y hy ⟨z,hz⟩
    have hval : ell t (posterior T base y) = Real.exp (score t z) := by
      unfold ell
      calc
        _ = ∫ _ : Circle, Real.exp (score t z) ∂posterior T base y := by
          apply integral_congr_ae
          filter_upwards [hz] with x hx using by rw [hx]
        _ = _ := by simp
    rw [hval] at hy
    have hlog := congrArg Real.log hy
    rw [Real.log_exp,Real.log_mul hpos.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
    filter_upwards [hz] with x hx using hx ▸ hlog
  have hpair := Measure.ae_compProd_of_ae_ae (p:=fun z : Circle × Circle =>
    score t z.2 = Real.log c + score (v-u) z.1)
    (measurableSet_eq_fun ((continuous_score t).measurable.comp measurable_snd)
      (measurable_const.add ((continuous_score _).measurable.comp measurable_fst))) hpost
  rw [joint] at hpair
  exact ⟨Real.log c, (full base).ae_le (ae_of_ae_map (hm.prodMk measurable_id).aemeasurable hpair)⟩

/-- Necessity for every Borel measurable deterministic map, with no invertibility hypothesis.
Outputs may even include the uniform member of the natural exponential family. -/
theorem countable_tests_rigid {T : Circle → Circle} (hm : Measurable T)
    (all : ∀ q : ℚ × ℚ, ∃ v, (law (testParameter q)).map T = law v) :
    ∃ w : Circle, (∀ᵐ (x : Circle) ∂arc, T x = w*x) ∨
      (∀ᵐ (x : Circle) ∂arc, T x = w*x⁻¹) := by
  obtain ⟨u,hu⟩ := all (0,0)
  have hzero : testParameter (0,0) = base := by simp [testParameter,coord, Prod.mk_zero_zero]
  rw [hzero] at hu
  have hd := posterior_is_point_mass hm all hu
  obtain ⟨v,hv⟩ := all (1,0)
  obtain ⟨w,hw⟩ := all (0,1)
  simp only [testParameter, coord, Rat.cast_zero, Rat.cast_one] at hv hw
  obtain ⟨a,ha⟩ := raw_contrast hm hu hd (1,0) v hv
  obtain ⟨b,hb⟩ := raw_contrast hm hu hd (0,1) w hw
  apply affine_rigidity T hm hu a b (v-u).1 (w-u).1 (v-u).2 (w-u).2
  filter_upwards [ha,hb] with x hx hy
  constructor <;> simp [score] at hx hy ⊢ <;> linarith

theorem common_map_rigid {T : Circle → Circle} (hm : Measurable T)
    (all : ∀ q : ℝ × ℝ, q ≠ 0 → ∃ v, (law q).map T = law v) :
    ∃ w : Circle, (∀ᵐ (x : Circle) ∂arc, T x = w*x) ∨
      (∀ᵐ (x : Circle) ∂arc, T x = w*x⁻¹) :=
  countable_tests_rigid hm (fun q => all _ (base_ne q))

/-- The full family-preservation equivalence for the positive-concentration circle laws. -/
theorem common_map_iff {T : Circle → Circle} (hm : Measurable T) :
    (∀ p : ℝ × ℝ, p ≠ 0 → ∃ q : ℝ × ℝ, q ≠ 0 ∧ (law p).map T = law q) ↔
    ∃ w : Circle, (∀ᵐ (x : Circle) ∂arc, T x = w*x) ∨
      (∀ᵐ (x : Circle) ∂arc, T x = w*x⁻¹) := by
  constructor
  · intro all
    apply common_map_rigid hm
    intro q hq
    obtain ⟨v,_,hv⟩ := all q hq
    exact ⟨v,hv⟩
  · rintro ⟨w,h|h⟩ p hp
    · have hsym := (common_injective_iff (T:=fun x : Circle => w*x) (by fun_prop)
        (mul_right_injective w)).2 ⟨w,Or.inl EventuallyEq.rfl⟩ p hp
      obtain ⟨q,hq,he⟩ := hsym
      exact ⟨q,hq,(Measure.map_congr ((tilted_absolutelyContinuous arc _).ae_le h)).trans he⟩
    · have hsym := (common_injective_iff (T:=fun x : Circle => w*x⁻¹) (by fun_prop)
        ((mul_right_injective w).comp inv_injective)).2 ⟨w,Or.inr EventuallyEq.rfl⟩ p hp
      obtain ⟨q,hq,he⟩ := hsym
      exact ⟨q,hq,(Measure.map_congr ((tilted_absolutelyContinuous arc _).ae_le h)).trans he⟩

/-- The Cartesian natural parameter of a circle law is identifiable. -/
theorem law_injective : Function.Injective law := by
  intro p q h
  have hp := log_rnDeriv_tilted_left_self (score_int p arc)
  have hq := log_rnDeriv_tilted_left_self (score_int q arc)
  change (fun x => Real.log (((law p).rnDeriv arc x).toReal)) =ᵐ[arc] _ at hp
  change (fun x => Real.log (((law q).rnDeriv arc x).toReal)) =ᵐ[arc] _ at hq
  rw [h] at hp
  have eq := Measure.eq_of_ae_eq (hp.symm.trans hq)
    ((continuous_score p).sub continuous_const) ((continuous_score q).sub continuous_const)
  have re1 := congrFun eq (1:Circle)
  have ren := congrFun eq (-1:Circle)
  let i : Circle := ⟨I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have im1 := congrFun eq i
  have imn := congrFun eq (-i)
  simp [score,i] at re1 ren im1 imn
  exact Prod.ext (by linarith) (by linarith)

/-- In any one-map preservation of the family, each input and output have equal
squared concentration. -/
theorem concentration_preserved {T : Circle → Circle} (hm : Measurable T)
    (all : ∀ p : ℝ × ℝ, p ≠ 0 → ∃ q, (law p).map T = law q) {p q : ℝ × ℝ}
    (hpush : (law p).map T = law q) : q.1^2+q.2^2=p.1^2+p.2^2 := by
  obtain ⟨w,hw|hw⟩ := common_map_rigid hm all
  all_goals
    have hn : (w:ℂ).re^2+(w:ℂ).im^2=1 := by
      simpa [Complex.normSq_apply,pow_two] using Circle.normSq_coe w
    have hmap := (Measure.map_congr (mβ:=circleMeas) ((tilted_absolutelyContinuous arc (score p)).ae_le hw))
    change (law p).map T = _ at hmap
    rw [hpush] at hmap
  · have hz := law_injective (hmap.trans (rotation_law w p))
    change q = ((w:ℂ).re*p.1-(w:ℂ).im*p.2,(w:ℂ).im*p.1+(w:ℂ).re*p.2) at hz
    rw [hz]
    dsimp only
    linear_combination (p.1^2+p.2^2)*hn
  · have hz := law_injective (hmap.trans (reflection_law w p))
    change q = ((w:ℂ).re*p.1-(w:ℂ).im*(-p.2),(w:ℂ).im*p.1+(w:ℂ).re*(-p.2)) at hz
    rw [hz]
    dsimp only
    linear_combination (p.1^2+p.2^2)*hn

#print axioms concentration_preserved
#print axioms countable_tests_rigid
#print axioms common_map_rigid
#print axioms common_map_iff
end VonMises
