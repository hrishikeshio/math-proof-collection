import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

/-! An increasing reshaping of the height coordinate that is flat precisely at the turns. -/
noncomputable section
namespace Slicing
open Set Filter MeasureTheory
open scoped Topology Interval

def density (m y : ℝ) := min 1 (max (min |y| |m-y| / m) (min (y-1) (m-1-y)))
def height (m y : ℝ) := ∫ t in (0:ℝ)..y, density m t

theorem density_cont (m : ℝ) : Continuous (density m) := by unfold density; fun_prop
theorem height_deriv (m y : ℝ) : HasDerivAt (height m) (density m y) y :=
  intervalIntegral.integral_hasDerivAt_right ((density_cont m).intervalIntegrable ..)
    (density_cont m).stronglyMeasurable.stronglyMeasurableAtFilter (density_cont m).continuousAt
theorem height_cont (m : ℝ) : Continuous (height m) :=
  continuous_iff_continuousAt.mpr (fun y => (height_deriv m y).continuousAt)
theorem density_nonneg {m : ℝ} (hm : 0<m) (y : ℝ) : 0 ≤ density m y :=
  le_min (by norm_num) (le_max_of_le_left (div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hm.le))
theorem density_pos {m y : ℝ} (hm : 0<m) (h0 : y≠0) (h1 : y≠m) : 0<density m y :=
  lt_min (by norm_num) ((div_pos (lt_min (abs_pos.mpr h0)
    (abs_pos.mpr (sub_ne_zero.mpr h1.symm))) hm).trans_le (le_max_left ..))
theorem density_le (m y : ℝ) : density m y ≤ 1 := min_le_left ..
theorem density_zero {m : ℝ} (_hm : 0<m) : density m 0=0 := by
  unfold density; rw [abs_zero,min_eq_left (a:=0) (abs_nonneg _),zero_div,
    max_eq_left (le_trans (min_le_left ..) (by norm_num)),min_eq_right (by norm_num)]
theorem density_end {m : ℝ} (_hm : 0<m) : density m m=0 := by
  unfold density; rw [sub_self,abs_zero,min_eq_right (b:=0) (abs_nonneg _),zero_div,
    max_eq_left (le_trans (min_le_right ..) (by linarith)),min_eq_right (by norm_num)]

theorem height_sub (m a b : ℝ) : height m b-height m a = ∫ t in a..b, density m t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((density_cont m).intervalIntegrable (μ:=volume) 0 a) ((density_cont m).intervalIntegrable (μ:=volume) a b)
  unfold height; linarith

theorem height_strict {m : ℝ} (hm : 0<m) : StrictMono (height m) := by
  intro a b hab
  rw [←sub_pos,height_sub,intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (density_nonneg hm)) ((density_cont m).intervalIntegrable ..)]
  have he : (Function.support (density m) ∩ Ioc a b : Set ℝ) =ᵐ[volume] (Ioc a b : Set ℝ) := by
    filter_upwards [Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume m] with t ht ht'
    apply propext
    change (density m t ≠ 0 ∧ t ∈ Ioc a b) ↔ t ∈ Ioc a b
    simp [(density_pos hm ht ht').ne']
  rw [measure_congr he, Real.volume_Ioc]; exact ⟨hab,ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)⟩

theorem height_upper {m a b K : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b,density m t ≤ K) :
    height m b-height m a ≤ (b-a)*K := by
  rw [height_sub]
  have hc := intervalIntegral.integral_mono_on hab ((density_cont m).intervalIntegrable ..)
    (intervalIntegrable_const (μ:=volume) (c:=K)) h
  simpa using hc

theorem height_lower {m a b K : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b,K ≤ density m t) :
    (b-a)*K ≤ height m b-height m a := by
  rw [height_sub]
  have hc := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ:=volume) (c:=K))
    ((density_cont m).intervalIntegrable ..) h
  simpa using hc

theorem height_middle {m a b δ : ℝ} (hδ : δ ≤ 1) (ha : 1+δ ≤ a)
    (hab : a ≤ b) (hb : b ≤ m-1-δ) :
    (b-a)*δ ≤ height m b-height m a := by
  apply height_lower hab
  rintro t ⟨ht,ht'⟩
  exact le_min hδ (le_max_of_le_right (le_min (by linarith) (by linarith)))

theorem height_lipschitz {m a b : ℝ} (hab : a ≤ b) : height m b-height m a ≤ b-a := by
  simpa using height_upper hab (m:=m) (K:=1) (fun t _ => density_le _ _)

theorem height_wall_bot {m : ℝ} (hm : 1 ≤ m) :
    height m 1-height m (-1) ≤ 2/m := by
  have hm' : 0<m := by linarith
  have h := height_upper (show (-1:ℝ) ≤ 1 by norm_num) (m:=m) (K:=1/m) (by
    rintro t ⟨ht,ht'⟩
    apply min_le_of_right_le; apply max_le
    · exact div_le_div_of_nonneg_right ((min_le_left ..).trans (abs_le.mpr ⟨ht,ht'⟩)) hm'.le
    · exact (min_le_left ..).trans (le_trans (by linarith : t-1 ≤ 0) (by positivity)))
  convert h using 1; ring

theorem density_reflect (m t : ℝ) : density m (m-t) = density m t := by
  unfold density
  rw [show m-(m-t)=t by ring,show m-1-(m-t)=t-1 by ring,show m-t-1=m-1-t by ring,
    min_comm |m-t|,min_comm (m-1-t)]

theorem height_wall_top {m : ℝ} (hm : 1 ≤ m) :
    height m (m+1)-height m (m-1) ≤ 2/m := by
  have he := intervalIntegral.integral_comp_sub_left (a:=(-1:ℝ)) (b:=1) (density m) m
  simp only [density_reflect,sub_neg_eq_add] at he
  simpa only [height_sub,←he] using height_wall_bot hm

theorem height_reflect_sub (m a b : ℝ) :
    height m (m-a)-height m (m-b) = height m b-height m a := by
  rw [height_sub,height_sub,←intervalIntegral.integral_comp_sub_left (density m) m]
  simp only [density_reflect]

theorem height_wall_positive {m : ℝ} (hm : 1 ≤ m) :
    1/(4*m) ≤ height m 0-height m (-1) := by
  have hm' : 0<m := by linarith
  have hh := height_lower (m:=m) (show (-1:ℝ) ≤ -(1/2) by norm_num) (K:=1/(2*m)) (by
    rintro y ⟨hy,hy'⟩
    apply le_min
    · apply (div_le_iff₀ (by positivity)).2; linarith
    · apply le_max_of_le_left
      rw [show 1/(2*m)=(1/2)/m by ring]
      apply div_le_div_of_nonneg_right _ hm'.le
      rw [abs_of_nonpos (by linarith : y ≤ 0),abs_of_nonneg (by linarith : 0 ≤ m-y)]
      exact le_min (by linarith) (by linarith))
  have hmono := (height_strict hm').monotone (show -(1/2:ℝ) ≤ 0 by norm_num)
  calc
    1/(4*m) = (-(1/2)-(-1))*(1/(2*m)) := by ring
    _ ≤ _ := hh.trans (sub_le_sub_right hmono _)

theorem height_surj {m : ℝ} (hm : 0<m) : Function.Surjective (height m) := by
  intro y
  apply mem_range_of_exists_le_of_exists_ge (height_cont m)
  · let a := min (-m) (y-height m (-m)-m)
    have ha : a ≤ -m := min_le_left ..
    have ha' : a ≤ y-height m (-m)-m := min_le_right ..
    refine ⟨a,?_⟩
    have h := height_lower (m:=m) ha (K:=1) (by
      rintro t ⟨_,ht⟩; apply le_min le_rfl (le_max_of_le_left _)
      rw [le_div_iff₀ hm,abs_of_nonpos (by linarith : t ≤ 0),abs_of_nonneg (by linarith : 0 ≤ m-t)]
      exact le_min (by linarith) (by linarith))
    linarith
  · let b := max (2*m) (y-height m (2*m)+2*m)
    have hb : 2*m ≤ b := le_max_left ..
    have hb' : y-height m (2*m)+2*m ≤ b := le_max_right ..
    refine ⟨b,?_⟩
    have h := height_lower (m:=m) hb (K:=1) (by
      rintro t ⟨ht,_⟩; apply le_min le_rfl (le_max_of_le_left _)
      rw [le_div_iff₀ hm,abs_of_nonneg (by linarith : 0 ≤ t),abs_of_nonpos (by linarith : m-t ≤ 0)]
      exact le_min (by linarith) (by linarith))
    linarith

noncomputable def heightIso {m : ℝ} (hm : 0<m) : ℝ ≃o ℝ :=
  (height_strict hm).orderIsoOfSurjective _ (height_surj hm)

end Slicing

