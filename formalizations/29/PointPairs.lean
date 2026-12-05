import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! # Disintegration of area-uniform point pairs in a unit disk

Hrishikesh Huilgolkar. Translation, polar coordinates for the difference,
rotation of the first point, and integration along a horizontal chord.
-/

noncomputable section
namespace DiskPointPairs
open MeasureTheory Set Real
open scoped ENNReal

def offset (p v : ℂ) : ℝ := (p / v * (‖v‖ : ℂ)).im

def pairValue (F : ℝ × ℝ → ℝ≥0∞) (p q : ℂ) : ℝ≥0∞ :=
  if ‖p‖ ≤ 1 ∧ ‖q‖ ≤ 1 then F (offset p (q-p), ‖q-p‖) else 0

def pairIntegral (F : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p : ℂ, ∫⁻ q : ℂ, pairValue F p q

private theorem measurable_value {F : ℝ × ℝ → ℝ≥0∞} (hf : Measurable F) :
    Measurable fun p : ℂ × ℂ => pairValue F p.1 p.2 := by
  unfold pairValue offset
  apply Measurable.ite
  · exact (measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const)
  · apply hf.comp; fun_prop
  · exact measurable_const

private theorem translated {F : ℝ × ℝ → ℝ≥0∞} (hf : Measurable F) :
    pairIntegral F = ∫⁻ v : ℂ, ∫⁻ p : ℂ, pairValue F p (p+v) := by
  unfold pairIntegral
  calc
    _ = ∫⁻ p : ℂ, ∫⁻ v : ℂ, pairValue F p (p+v) := by
      apply lintegral_congr; intro p
      exact (lintegral_add_left_eq_self _ p).symm
    _ = _ := by
      apply lintegral_lintegral_swap
      exact ((measurable_value hf).comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).aemeasurable

private theorem disk_horizontal (x h : ℝ) :
    ‖(⟨x,h⟩ : ℂ)‖ ≤ 1 ↔ x^2+h^2 ≤ 1 := by
  have he := Complex.sq_norm (⟨x,h⟩ : ℂ)
  simp only [Complex.normSq_apply] at he
  constructor <;> intro hz <;> nlinarith [norm_nonneg (⟨x,h⟩ : ℂ)]

private theorem disk_interval {x h r : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ 1 - h^2) :
    (x^2+h^2 ≤ 1 ∧ (x+r)^2+h^2 ≤ 1) ↔
      x ∈ Icc (-Real.sqrt (1-h^2)) (Real.sqrt (1-h^2) - r) := by
  have hs := Real.sq_sqrt hh
  have hp := Real.sqrt_nonneg (1-h^2)
  constructor
  · rintro ⟨hx,hy⟩
    constructor <;> by_contra! hbad
    · nlinarith [sq_nonneg (x+Real.sqrt (1-h^2)),
        mul_pos_of_neg_of_neg (by linarith : x+Real.sqrt (1-h^2)<0)
          (by linarith : x-Real.sqrt (1-h^2)<0)]
    · nlinarith [mul_pos (by linarith : 0 < x+r-Real.sqrt (1-h^2))
        (by linarith : 0 < x+r+Real.sqrt (1-h^2))]
  · rintro ⟨hx,hy⟩
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ x+Real.sqrt (1-h^2) by linarith)
        (show 0 ≤ Real.sqrt (1-h^2)-x by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ x+r+Real.sqrt (1-h^2) by linarith)
        (show 0 ≤ Real.sqrt (1-h^2)-(x+r) by linarith)]

private theorem horizontal_slice (h r : ℝ) (hr : 0 ≤ r) (k : ℝ≥0∞) :
    (∫⁻ x : ℝ, if x^2+h^2 ≤ 1 ∧ (x+r)^2+h^2 ≤ 1 then k else 0) =
      ENNReal.ofReal (2*Real.sqrt (1-h^2)-r)*k := by
  by_cases hh : 0 ≤ 1-h^2
  · simp_rw [disk_interval hr hh]
    let s := Icc (-Real.sqrt (1-h^2)) (Real.sqrt (1-h^2)-r)
    have hi (x : ℝ) : (if x ∈ s then k else 0) = s.indicator (fun _ => k) x := by
      by_cases hx : x ∈ s <;> simp [hx]
    change (∫⁻ x : ℝ, if x ∈ s then k else 0) = _
    simp_rw [hi]
    dsimp [s]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm k]
    congr 2
    ring
  · have ht (x : ℝ) : ¬(x^2+h^2 ≤ 1 ∧ (x+r)^2+h^2 ≤ 1) := by
      rintro ⟨hx,_⟩; nlinarith [sq_nonneg x]
    simp [ht, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hh), ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hr)]

private theorem aligned_value (F : ℝ × ℝ → ℝ≥0∞) (u : Circle) (r : ℝ)
    (hr : 0 < r) (z : ℂ) :
    pairValue F ((u:ℂ)*z) ((u:ℂ)*z + r*(u:ℂ)) =
      if ‖z‖ ≤ 1 ∧ ‖z+(r:ℂ)‖ ≤ 1 then F (z.im,r) else 0 := by
  have hu : (u:ℂ) ≠ 0 := Circle.coe_ne_zero u
  have hn : ‖(r:ℂ)*(u:ℂ)‖ = r := by simp [abs_of_pos hr, Circle.norm_coe]
  have ho : offset ((u:ℂ)*z) ((r:ℂ)*(u:ℂ)) = z.im := by
    unfold offset
    rw [hn]
    congr 1
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  rw [pairValue, add_sub_cancel_left, hn, ho, show (u:ℂ)*z+r*(u:ℂ)=(u:ℂ)*(z+r) by ring]
  simp [Circle.norm_coe]

private theorem radial_slice {F : ℝ × ℝ → ℝ≥0∞} (hf : Measurable F) (u : Circle)
    (r : ℝ) (hr : 0 < r) :
    (∫⁻ p : ℂ, pairValue F p (p+r*(u:ℂ))) =
      ∫⁻ h : ℝ, ENNReal.ofReal (2*Real.sqrt (1-h^2)-r)*F (h,r) := by
  let g := fun p : ℂ => pairValue F p (p+r*(u:ℂ))
  have hg : Measurable g := (measurable_value hf).comp (measurable_id.prodMk (by fun_prop))
  rw [show (∫⁻ p : ℂ, pairValue F p (p+r*(u:ℂ))) = ∫⁻ z : ℂ, g (rotation u z) from
    ((rotation u).measurePreserving.lintegral_comp hg).symm]
  simp_rw [g, rotation_apply, aligned_value F u r hr]
  let G := fun z : ℂ => if ‖z‖ ≤ 1 ∧ ‖z+(r:ℂ)‖ ≤ 1 then F (z.im,r) else 0
  have hG : Measurable G := by
    dsimp only [G]
    apply Measurable.ite
    · exact (measurableSet_le measurable_norm measurable_const).inter
        (measurableSet_le (measurable_id.add measurable_const).norm measurable_const)
    · exact hf.comp (Complex.measurable_im.prodMk measurable_const)
    · exact measurable_const
  change (∫⁻ z : ℂ, G z) = _
  rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hG]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    lintegral_prod_symm (fun p => G (Complex.measurableEquivRealProd.symm p))
      (hG.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  apply lintegral_congr; intro h
  convert horizontal_slice h r hr.le (F (h,r)) using 1
  apply lintegral_congr; intro x
  simp only [G, Complex.measurableEquivRealProd_symm_apply]
  rw [show (⟨x,h⟩:ℂ)+(r:ℂ) = ⟨x+r,h⟩ by apply Complex.ext <;> simp]
  simp only [disk_horizontal]

private theorem polar_angle (r t : ℝ) :
    Complex.polarCoord.symm (r,t) = (r:ℂ)*(Circle.exp t:ℂ) := by
  simp [Circle.coe_exp, Complex.exp_mul_I]

/-- Joint chord-offset and separation formula for two area points in the unit disk.
The orientation of their difference is integrated out explicitly. -/
theorem pairIntegral_eq_radial {F : ℝ × ℝ → ℝ≥0∞} (hf : Measurable F) :
    pairIntegral F = ENNReal.ofReal (2*π) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        ∫⁻ h : ℝ, ENNReal.ofReal (2*Real.sqrt (1-h^2)-r)*F (h,r) := by
  let g := fun v : ℂ => ∫⁻ p : ℂ, pairValue F p (p+v)
  have hg : Measurable g := by
    apply Measurable.lintegral_prod_right
    exact (measurable_value hf).comp (measurable_snd.prodMk (measurable_snd.add measurable_fst))
  rw [translated hf]
  change (∫⁻ v : ℂ, g v) = _
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  let integrand := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p)
  have hi : Measurable integrand := by
    dsimp only [integrand]; simp only [Complex.polarCoord_symm_apply]
    apply Measurable.mul (by fun_prop) (hg.comp (by fun_prop))
  change (∫⁻ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, integrand p) = _
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setLIntegral_prod integrand hi.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have ha (t : ℝ) : integrand (r,t) = ENNReal.ofReal r *
      ∫⁻ h : ℝ, ENNReal.ofReal (2*Real.sqrt (1-h^2)-r)*F (h,r) := by
    unfold integrand g
    rw [polar_angle, radial_slice hf _ _ hr]
  simp_rw [ha]
  rw [setLIntegral_const, Real.volume_Ioo, mul_comm, show π - -π = 2*π by ring]

end DiskPointPairs
