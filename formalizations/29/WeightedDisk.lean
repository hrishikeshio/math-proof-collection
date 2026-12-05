import WeightedChords
import PointPairs
import Mathlib.Analysis.Normed.Module.Convex

/-! # The weighted mean for independent area-uniform disk points

Hrishikesh Huilgolkar. This file connects the disk point-pair disintegration to
the comparison at penalties zero and sixteen.
-/

noncomputable section
namespace WeightedDisk
open MeasureTheory Set DiskPointPairs WeightedChords
open scoped ENNReal

def observable (c : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-c*(chord p.1-p.2)) * p.2 ^ j)

private theorem measurable_observable (c : ℝ) (j : ℕ) : Measurable (observable c j) := by
  unfold observable chord; fun_prop

private def integrand (c : ℝ) (j : ℕ) (r h : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r * (ENNReal.ofReal (chord h-r) * observable c j (h,r))

private theorem at_radius (c : ℝ) (j : ℕ) (h : ℝ) :
    (∫⁻ r in Ioi (0:ℝ), integrand c j r h) = ENNReal.ofReal (kernel c (j+1) (chord h)) := by
  let l := chord h
  have hl : 0 ≤ l := chord_nonneg h
  have supp : (fun r => integrand c j r h).support ⊆ Ioc 0 l := by
    intro r hr
    change integrand c j r h ≠ 0 at hr
    constructor
    · by_contra! hn
      exact hr (by simp [integrand, ENNReal.ofReal_eq_zero.mpr hn])
    · by_contra! hn
      exact hr (by simp [integrand, ENNReal.ofReal_eq_zero.mpr (show chord h-r ≤ 0 by linarith)])
  rw [setLIntegral_eq_of_support_subset (supp.trans Ioc_subset_Ioi_self),
    ← setLIntegral_eq_of_support_subset supp]
  let f := fun r : ℝ => Real.exp (-c*(l-r))*(l-r)*r^(j+1)
  have hc : Continuous f := by unfold f; fun_prop
  have hnn {r : ℝ} (hr : r ∈ Ioc 0 l) : 0 ≤ f r := by
    unfold f; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hr.2))
      (pow_nonneg hr.1.le _)
  have hf : (∫ r in (0:ℝ)..l, f r) = kernel c (j+1) l := by
    let g := fun s : ℝ => Real.exp (-c*s)*s*(l-s)^(j+1)
    have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := l) (f := g) l
    simpa [g,f,kernel,sub_sub_cancel] using hs
  calc
    _ = ∫⁻ r in Ioc 0 l, ENNReal.ofReal (f r) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro r hr
      unfold integrand observable f
      dsimp only
      rw [← ENNReal.ofReal_mul (show 0 ≤ chord h-r from sub_nonneg.mpr hr.2),
        ← ENNReal.ofReal_mul hr.1.le]
      congr 1
      dsimp [l]; ring
    _ = ENNReal.ofReal (∫ r in (0:ℝ)..l, f r) := by
      rw [intervalIntegral.integral_of_le hl]
      exact (ofReal_integral_eq_lintegral_ofReal (hc.intervalIntegrable 0 l).1
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun _ hr => hnn hr))).symm
    _ = _ := congrArg ENNReal.ofReal hf

private theorem mass_nonneg (c : ℝ) (j : ℕ) : 0 ≤ mass c j := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro h _
  apply intervalIntegral.integral_nonneg (chord_nonneg h)
  intro s hs
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hs.1) (pow_nonneg (sub_nonneg.mpr hs.2) _)

theorem pairIntegral_eq_mass (c : ℝ) (j : ℕ) (hc : c = 0 ∨ c = 16) (hj : j = 0 ∨ j = 1) :
    pairIntegral (observable c j) = ENNReal.ofReal (2*Real.pi) * ENNReal.ofReal (mass c (j+1)) := by
  rw [pairIntegral_eq_radial (measurable_observable c j)]
  congr 1
  have hi : Measurable (Function.uncurry (integrand c j)) := by
    unfold integrand Function.uncurry observable chord; fun_prop
  have hs (r : ℝ) : ENNReal.ofReal r *
      (∫⁻ h : ℝ, ENNReal.ofReal (2*Real.sqrt (1-h^2)-r)*observable c j (h,r)) =
      ∫⁻ h : ℝ, integrand c j r h := by
    unfold integrand chord
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [hs]
  rw [lintegral_lintegral_swap hi.aemeasurable]
  simp_rw [at_radius]
  have supp : (fun h => ENNReal.ofReal (kernel c (j+1) (chord h))).support ⊆ Ioc (-1) 1 := by
    intro h hh
    by_contra hbad
    have hh0 : 1-h^2 ≤ 0 := by
      by_cases h1 : -1 < h
      · have h2 : 1 < h := lt_of_not_ge (fun h2 => hbad ⟨h1,h2⟩)
        nlinarith [mul_nonneg (sub_nonneg.mpr h2.le) (show 0 ≤ h+1 by linarith)]
      · have h2 := le_of_not_gt h1
        nlinarith [mul_nonneg (show 0 ≤ -1-h by linarith) (show 0 ≤ 1-h by linarith)]
    exact hh (by simp [chord, Real.sqrt_eq_zero_of_nonpos hh0, kernel])
  rw [← setLIntegral_eq_of_support_subset supp]
  have hj' : j+1 = 1 ∨ j+1 = 2 := by omega
  have hcont : Continuous (fun h => kernel c (j+1) (chord h)) :=
    (kernel_cont c _ hc hj').comp (by unfold chord; fun_prop)
  unfold mass
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  apply (ofReal_integral_eq_lintegral_ofReal (hcont.intervalIntegrable (-1) 1).1 _).symm
  apply ae_of_all; intro h
  apply intervalIntegral.integral_nonneg (chord_nonneg h)
  intro s hs
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hs.1) (pow_nonneg (sub_nonneg.mpr hs.2) _)

def disk : Set ℂ := Metric.closedBall 0 1

theorem disk_geometry : IsCompact disk ∧ Convex ℝ disk ∧ (interior disk).Nonempty := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, 0, ?_⟩
  exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))

theorem disk_boundary_null : volume (Metric.sphere (0:ℂ) 1) = 0 :=
  Measure.addHaar_sphere volume 0 1

private theorem mem_disk {p : ℂ} : p ∈ disk ↔ ‖p‖ ≤ 1 := by simp [disk]

/-- Normalized planar area measure on the unit disk. -/
def uniformDisk : Measure ℂ := (volume disk)⁻¹ • volume.restrict disk

private theorem area_pos : 0 < volume disk := Metric.measure_closedBall_pos volume 0 zero_lt_one
private theorem area_finite : volume disk ≠ ∞ := measure_closedBall_lt_top.ne

instance : IsProbabilityMeasure uniformDisk where
  measure_univ := by
    simp [uniformDisk, ENNReal.inv_mul_cancel area_pos.ne' area_finite]

instance : NullSingletonClass uniformDisk := ⟨fun x => by simp [uniformDisk]⟩

theorem distinct_ae : ∀ᵐ pq : ℂ × ℂ ∂uniformDisk.prod uniformDisk, pq.1 ≠ pq.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact ae_of_all _ fun p => (uniformDisk.ae_ne p).mono fun _ h => h.symm

def lineEnds (p q : ℂ) : ℝ × ℝ :=
  let z := p / (q-p) * (‖q-p‖ : ℂ)
  (-Real.sqrt (1-z.im^2)-z.re, Real.sqrt (1-z.im^2)-z.re)

def linePoint (p q : ℂ) (t : ℝ) : ℂ :=
  p+(t:ℂ)*((q-p)/(‖q-p‖:ℂ))

private theorem horizontal_norm (z : ℂ) : ‖z‖ ≤ 1 ↔ z.re^2+z.im^2 ≤ 1 := by
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

/-- The two parameters bound the entire intersection of the line through
`p,q` with the closed unit disk. The parameter has unit speed. -/
theorem linePoint_mem_disk_iff {p q : ℂ} (hp : p ∈ disk) (hqp : p ≠ q) (t : ℝ) :
    linePoint p q t ∈ disk ↔ t ∈ Icc (lineEnds p q).1 (lineEnds p q).2 := by
  let v := q-p
  let u := v/(‖v‖:ℂ)
  let z := p/v*(‖v‖:ℂ)
  have hv : v ≠ 0 := sub_ne_zero.mpr hqp.symm
  have hn : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  have hu : ‖u‖ = 1 := by simp [u, div_self (norm_ne_zero_iff.mpr hv)]
  have hpz : p = z*u := by dsimp [z,u]; field_simp
  have hzm : ‖z‖ ≤ 1 := by
    have h := mem_disk.mp hp
    rwa [hpz, norm_mul, hu, mul_one] at h
  have hzs := (horizontal_norm z).mp hzm
  have hh : 0 ≤ 1-z.im^2 := by nlinarith [sq_nonneg z.re]
  have hs := Real.sq_sqrt hh
  have hsn := Real.sqrt_nonneg (1-z.im^2)
  have hpt : linePoint p q t = (z+t)*u := by
    change p+(t:ℂ)*u = (z+t)*u
    rw [add_mul, ← hpz]
  rw [mem_disk, hpt, norm_mul, hu, mul_one, horizontal_norm]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  change _ ↔ (-Real.sqrt (1-z.im^2)-z.re ≤ t ∧ t ≤ Real.sqrt (1-z.im^2)-z.re)
  constructor
  · intro h
    constructor <;> by_contra! hc
    · nlinarith [mul_pos_of_neg_of_neg (show z.re+t+Real.sqrt (1-z.im^2)<0 by linarith)
        (show z.re+t-Real.sqrt (1-z.im^2)<0 by linarith)]
    · nlinarith [mul_pos (show 0<z.re+t-Real.sqrt (1-z.im^2) by linarith)
        (show 0<z.re+t+Real.sqrt (1-z.im^2) by linarith)]
  · rintro ⟨ha,hb⟩
    nlinarith [mul_nonneg (show 0 ≤ z.re+t+Real.sqrt (1-z.im^2) by linarith)
      (show 0 ≤ Real.sqrt (1-z.im^2)-(z.re+t) by linarith)]

theorem linePoint_dist {p q : ℂ} (hqp : p ≠ q) (a b : ℝ) :
    dist (linePoint p q a) (linePoint p q b) = |a-b| := by
  have hv : q-p ≠ 0 := sub_ne_zero.mpr hqp.symm
  rw [dist_eq_norm, linePoint, linePoint, add_sub_add_left_eq_sub, ← sub_mul,
    norm_mul, norm_div, ← Complex.ofReal_sub]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (q-p)),
    div_self (norm_ne_zero_iff.mpr hv), mul_one]

def wholeChord (p q : ℂ) : ℝ := (lineEnds p q).2 - (lineEnds p q).1

theorem wholeChord_eq (p q : ℂ) : wholeChord p q = chord (offset p (q-p)) := by
  unfold wholeChord lineEnds chord offset
  dsimp only
  ring

theorem dist_le_wholeChord {p q : ℂ} (hp : p ∈ disk) (hq : q ∈ disk) :
    ‖q-p‖ ≤ wholeChord p q := by
  by_cases he : p = q
  · subst q; simpa only [sub_self, norm_zero, wholeChord_eq] using chord_nonneg (offset p 0)
  have hv : q-p ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have hn : (‖q-p‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  have hq' : linePoint p q ‖q-p‖ = q := by unfold linePoint; field_simp; ring
  have hi := (linePoint_mem_disk_iff hp he 0).mp (by simpa [linePoint] using hp)
  have hj := (linePoint_mem_disk_iff hp he ‖q-p‖).mp (by rw [hq']; exact hq)
  unfold wholeChord
  linarith [hi.1, hj.2]

theorem wholeChord_endpoints {p q : ℂ} (he : p ≠ q) :
    wholeChord p q = dist (linePoint p q (lineEnds p q).1)
      (linePoint p q (lineEnds p q).2) := by
  have hnon : 0 ≤ wholeChord p q := by rw [wholeChord_eq]; exact chord_nonneg _
  rw [linePoint_dist he, abs_sub_comm]
  exact (abs_of_nonneg hnon).symm

/-- Weighted moment for two independent normalized area draws, where the
penalty is the total extension to the ends of the chord. -/
def weightedMoment (c : ℝ) (j : ℕ) : ℝ :=
  (∫⁻ pq : ℂ × ℂ, ENNReal.ofReal
    (Real.exp (-c*(wholeChord pq.1 pq.2-‖pq.2-pq.1‖)) * ‖pq.2-pq.1‖^j)
      ∂uniformDisk.prod uniformDisk).toReal

def meanDistance (c : ℝ) : ℝ := weightedMoment c 1 / weightedMoment c 0

def weight (c : ℝ) (pq : ℂ × ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-c*(wholeChord pq.1 pq.2-‖pq.2-pq.1‖)))

private theorem weight_measurable (c : ℝ) : Measurable (weight c) := by
  unfold weight; simp_rw [wholeChord_eq]
  unfold chord offset; fun_prop

def normalizer (c : ℝ) : ℝ≥0∞ := ∫⁻ pq, weight c pq ∂uniformDisk.prod uniformDisk

/-- The product law tilted by the actual chord penalty and normalized. -/
def tiltedLaw (c : ℝ) : Measure (ℂ × ℂ) :=
  (normalizer c)⁻¹ • (uniformDisk.prod uniformDisk).withDensity (weight c)

private theorem pair_in_disk :
    ∀ᵐ pq : ℂ × ℂ ∂uniformDisk.prod uniformDisk, pq.1 ∈ disk ∧ pq.2 ∈ disk := by
  have hu : ∀ᵐ p ∂uniformDisk, p ∈ disk :=
    Measure.ae_smul_measure (ae_restrict_mem Metric.isClosed_closedBall.measurableSet) _
  apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet (disk ×ˢ disk) from
    Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)).mpr
  exact hu.mono fun _ hp => hu.mono fun _ hq => ⟨hp,hq⟩

theorem normalizer_bounds {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (Real.exp (-2*c)) ≤ normalizer c ∧ normalizer c ≤ 1 := by
  constructor
  · calc
      _ = ∫⁻ _ : ℂ × ℂ, ENNReal.ofReal (Real.exp (-2*c)) ∂uniformDisk.prod uniformDisk := by simp
      _ ≤ _ := by
        apply lintegral_mono
        intro pq
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hb' : wholeChord pq.1 pq.2 ≤ 2 := by rw [wholeChord_eq]; exact chord_le_two _
        nlinarith [mul_nonneg hc (sub_nonneg.mpr hb'), mul_nonneg hc (norm_nonneg (pq.2-pq.1))]
  · calc
      _ ≤ ∫⁻ _ : ℂ × ℂ, (1:ℝ≥0∞) ∂uniformDisk.prod uniformDisk := by
        apply lintegral_mono_ae
        filter_upwards [pair_in_disk] with pq h
        change ENNReal.ofReal _ ≤ 1
        rw [ENNReal.ofReal_le_one]
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
          (sub_nonneg.mpr (dist_le_wholeChord h.1 h.2))
      _ = _ := by simp

theorem tilted_probability {c : ℝ} (hc : 0 ≤ c) : IsProbabilityMeasure (tiltedLaw c) := by
  have h := normalizer_bounds hc
  have hp : normalizer c ≠ 0 := ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le h.1).ne'
  have ht : normalizer c ≠ ∞ := (h.2.trans_lt ENNReal.one_lt_top).ne
  constructor
  simpa [tiltedLaw, withDensity_apply _ MeasurableSet.univ, normalizer] using
    ENNReal.inv_mul_cancel hp ht

theorem distance_integrable {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun pq : ℂ × ℂ => dist pq.1 pq.2) (tiltedLaw c) := by
  let _ := tilted_probability hc
  have hb : ∀ᵐ pq : ℂ × ℂ ∂tiltedLaw c, pq.1 ∈ disk ∧ pq.2 ∈ disk :=
    Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le pair_in_disk) _
  apply (integrable_const (2:ℝ)).mono' (by fun_prop)
  filter_upwards [hb] with pq h
  change ‖dist pq.1 pq.2‖ ≤ 2
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_norm]
  calc
    _ ≤ ‖pq.1‖ + ‖pq.2‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith [mem_disk.mp h.1, mem_disk.mp h.2]

theorem expectation_eq_meanDistance (c : ℝ) :
    (∫ pq : ℂ × ℂ, dist pq.1 pq.2 ∂tiltedLaw c) = meanDistance c := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => dist_nonneg)
    (by fun_prop : AEStronglyMeasurable (fun p : ℂ × ℂ => dist p.1 p.2) (tiltedLaw c))]
  unfold tiltedLaw meanDistance weightedMoment
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (weight_measurable c) (by fun_prop)]
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, pow_zero, mul_one, pow_one,
    div_eq_inv_mul]
  apply congrArg₂ (· * ·) rfl
  congr 1
  apply lintegral_congr
  intro pq
  simp only [Pi.mul_apply]
  rw [dist_comm, dist_eq_norm, weight, ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem restricted_pair (F : ℝ × ℝ → ℝ≥0∞) :
    pairIntegral F = ∫⁻ p in disk, ∫⁻ q in disk, F (offset p (q-p),‖q-p‖) := by
  have hset : MeasurableSet disk := Metric.isClosed_closedBall.measurableSet
  unfold pairIntegral
  rw [← lintegral_indicator hset]
  apply lintegral_congr; intro p
  by_cases hp : p ∈ disk
  · rw [indicator_of_mem hp, ← lintegral_indicator hset]
    apply lintegral_congr; intro q
    by_cases hq : q ∈ disk <;> simp [pairValue, mem_disk.mp hp, hq, ← mem_disk]
  · simp [pairValue, ← mem_disk, hp]

theorem weightedMoment_eq (c : ℝ) (j : ℕ) (hc : c = 0 ∨ c = 16) (hj : j = 0 ∨ j = 1) :
    weightedMoment c j = ((volume disk)⁻¹).toReal^2 * (2*Real.pi) * mass c (j+1) := by
  let F := observable c j
  let g := fun pq : ℂ × ℂ => F (offset pq.1 (pq.2-pq.1),‖pq.2-pq.1‖)
  have hg : Measurable g := by
    apply (measurable_observable c j).comp
    unfold offset
    fun_prop
  have hn : (volume disk)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr area_pos.ne'
  unfold weightedMoment
  simp_rw [wholeChord_eq]
  change (∫⁻ pq, g pq ∂uniformDisk.prod uniformDisk).toReal = _
  rw [lintegral_prod g hg.aemeasurable]
  unfold uniformDisk
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hn]
  change ((volume disk)⁻¹*((volume disk)⁻¹ *
    ∫⁻ p in disk, ∫⁻ q in disk, F (offset p (q-p), ‖q-p‖))).toReal = _
  rw [← restricted_pair, pairIntegral_eq_mass c j hc hj]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mass_nonneg _ _),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

theorem meanDistance_eq (c : ℝ) (hc : c = 0 ∨ c = 16) : meanDistance c = diskMean c := by
  have ha := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr area_finite) (ENNReal.inv_ne_top.mpr area_pos.ne')
  unfold meanDistance diskMean
  rw [weightedMoment_eq c 1 hc (Or.inr rfl), weightedMoment_eq c 0 hc (Or.inl rfl)]
  exact mul_div_mul_left _ _ (by positivity)

theorem meanDistance_zero_lt_sixteen : meanDistance 0 < meanDistance 16 := by
  rw [meanDistance_eq 0 (Or.inl rfl), meanDistance_eq 16 (Or.inr rfl)]
  exact diskMean_zero_lt_sixteen

theorem not_antitone_meanDistance : ¬ AntitoneOn meanDistance (Ici 0) := by
  intro h
  exact meanDistance_zero_lt_sixteen.not_ge (h (by simp) (by norm_num) (by norm_num))

/-- The source question stated directly as an ordinary expectation under the
normalized weighted law on pairs of planar points. -/
theorem not_antitone_expected_distance :
    ¬ AntitoneOn (fun c => ∫ pq : ℂ × ℂ, dist pq.1 pq.2 ∂tiltedLaw c) (Ici 0) := by
  simpa only [expectation_eq_meanDistance] using not_antitone_meanDistance

theorem expected_distances_straddle_one :
    (∫ pq : ℂ × ℂ, dist pq.1 pq.2 ∂tiltedLaw 0) ≤ 1 ∧
    1 < ∫ pq : ℂ × ℂ, dist pq.1 pq.2 ∂tiltedLaw 16 := by
  simp only [expectation_eq_meanDistance, meanDistance_eq 0 (Or.inl rfl), meanDistance_eq 16 (Or.inr rfl)]
  exact ⟨diskMean_zero_le_one,one_lt_diskMean_sixteen⟩

#print axioms linePoint_mem_disk_iff
#print axioms pairIntegral_eq_radial
#print axioms not_antitone_meanDistance
#print axioms tilted_probability
#print axioms not_antitone_expected_distance

end WeightedDisk
