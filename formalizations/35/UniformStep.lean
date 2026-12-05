import Greedy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
namespace JointRatios
open Set Finset MeasureTheory
open scoped unitInterval Interval BigOperators Classical Topology

def hit (a x : ℝ) : ℝ := if Int.fract x < a then 1 else 0
theorem hit_bounds (a x : ℝ) : 0 ≤ hit a x ∧ hit a x ≤ 1 := by unfold hit; split <;> norm_num
@[fun_prop] theorem hit_measurable (a : ℝ) : Measurable (hit a) :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const) measurable_const measurable_const

private theorem uniform_shift {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (d : ℝ) :
    (∫ x : I, hit a ((x:ℝ)+d)) = a := by
  have hp : Function.Periodic (hit a) 1 := fun x => by simp [hit,Int.fract_add_one]
  rw [integral_subtype (s:=Icc (0:ℝ) 1) measurableSet_Icc (fun x => hit a (x+d)),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_right]
  rw [zero_add, add_comm 1 d, hp.intervalIntegral_add_eq d 0, zero_add,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ x in Ioo (0:ℝ) 1, (Ioo 0 a).indicator (fun _ => (1:ℝ)) x := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      simp [hit,Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩,Set.indicator, hx.1]
    _ = a := by
      rw [setIntegral_indicator measurableSet_Ioo]
      have hsub : Ioo (0:ℝ) a ⊆ Ioo 0 1 := fun x hx => ⟨hx.1,hx.2.trans_le h1⟩
      rw [inter_eq_right.mpr hsub,setIntegral_const, Real.volume_real_Ioo_of_le h0]; simp

abbrev State := Set.Icc (2:ℝ) 4
abbrev Cut := {a : ℚ // 0 ≤ a ∧ a ≤ 1}
abbrev Obs := Cut ⊕ (Cut × Cut)
def threshold (a : Cut) : ℝ := (a.1 : ℝ)
theorem threshold_mem (a : Cut) : 0 ≤ threshold a ∧ threshold a ≤ 1 := by
  unfold threshold
  constructor
  · exact_mod_cast a.2.1
  · exact_mod_cast a.2.2

def feature : Obs → State → State → ℝ
  | .inl a, _, s => hit (threshold a) s - threshold a
  | .inr (a,b), r, s => hit (threshold a) r * (hit (threshold b) (r.1*s.1) - threshold b)

private theorem feature_bound (o : Obs) (r s : State) : |feature o r s| ≤ 1 := by
  cases o with
  | inl a =>
    rw [feature,abs_le]; have := threshold_mem a; have := hit_bounds (threshold a) s
    constructor <;> linarith
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    rw [feature,abs_mul,abs_of_nonneg (hit_bounds _ _).1]
    apply mul_le_one₀ (hit_bounds _ _).2 (abs_nonneg _)
    rw [abs_le]; have := threshold_mem b; have := hit_bounds (threshold b) (r.1*s.1)
    constructor <;> linarith

private def nextState (r : State) (uv : I × I) : State :=
  ⟨2+(uv.1:ℝ)+(uv.2:ℝ)/r, by
    have hr := r.2.1
    have h0 : 0 ≤ (uv.2:ℝ)/r := div_nonneg uv.2.2.1 (by linarith)
    have h1 : (uv.2:ℝ)/r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [uv.2.2.2])
    constructor <;> linarith [uv.1.2.1,uv.1.2.2]⟩

private theorem feature_integrable (o : Obs) (r : State) :
    Integrable (fun uv : I × I => feature o r (nextState r uv)) := by
  apply Integrable.of_bound _ 1 (ae_of_all _ fun t => by
    rw [Real.norm_eq_abs]; exact feature_bound ..)
  apply Measurable.aestronglyMeasurable
  have hm : Measurable fun uv : I × I => (nextState r uv).1 := by
    dsimp [nextState]; fun_prop
  cases o with
  | inl a => exact ((hit_measurable _).comp hm).sub measurable_const
  | inr ab => exact measurable_const.mul (((hit_measurable _).comp (hm.const_mul _)).sub measurable_const)

private theorem shifted_integrable (a : Cut) (d : ℝ) :
    Integrable (fun x : I => hit (threshold a) ((x:ℝ)+d)) := by
  exact Integrable.of_bound (((hit_measurable _).comp (measurable_subtype_coe.add_const d)).aestronglyMeasurable) 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hit_bounds _ _).1]; exact (hit_bounds _ _).2)

private theorem feature_mean (o : Obs) (r : State) :
    (∫ uv : I × I, feature o r (nextState r uv)) = 0 := by
  cases o with
  | inl a =>
    rw [show (volume : Measure (I × I)) = volume.prod volume from rfl,
      integral_prod_symm _ (feature_integrable (.inl a) r)]
    have hi (v : I) : (∫ u : I, feature (.inl a) r (nextState r (u,v))) = 0 := by
      have eq (u : I) : feature (.inl a) r (nextState r (u,v)) =
          hit (threshold a) ((u:ℝ)+(2+(v:ℝ)/r))-threshold a := by
        simp [feature,nextState,add_left_comm,add_comm]
      simp_rw [eq]
      rw [integral_sub (shifted_integrable a _) (integrable_const _),uniform_shift
        (threshold_mem a).1 (threshold_mem a).2]; simp
    simp [hi]
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    rw [show (volume : Measure (I × I)) = volume.prod volume from rfl,
      integral_prod _ (feature_integrable (.inr (a,b)) r)]
    have hi (u : I) : (∫ v : I, feature (.inr (a,b)) r (nextState r (u,v))) = 0 := by
      have hr : (r:ℝ) ≠ 0 := by have := r.2.1; linarith
      have eq (v : I) : feature (.inr (a,b)) r (nextState r (u,v)) =
          hit (threshold a) r * (hit (threshold b) ((v:ℝ)+(2*r+r*(u:ℝ)))-threshold b) := by
        dsimp [feature,nextState]
        congr 3; field_simp; ring
      simp_rw [eq]
      rw [integral_const_mul,integral_sub (shifted_integrable b _) (integrable_const _),
        uniform_shift (threshold_mem b).1 (threshold_mem b).2]; simp
    simp [hi]

private noncomputable def obsAt (i : ℕ) : Obs :=
  (Encodable.decode (α:=Obs) i).getD (.inl ⟨0,by norm_num⟩)

theorem exists_balanced_ratios : ∃ r : ℕ → State, ∀ o : Obs,
    Filter.Tendsto (fun n => (∑ j ∈ range n, feature o (r j) (r (j+1)))/(n:ℝ))
      Filter.atTop (𝓝 0) := by
  let f := fun i => feature (obsAt i)
  have hc : Centerable f := by
    intro r n c
    let g := fun v : I × I => ∑ i ∈ range n, c i * f i r (nextState r v)
    have hi (i) : Integrable (fun v : I × I => c i * f i r (nextState r v)) :=
      (feature_integrable (obsAt i) r).const_mul _
    have h0 : (∫ v, g v) = 0 := by
      unfold g
      rw [integral_finsetSum _ (fun i _ => hi i)]
      simp [f,integral_const_mul,feature_mean]
    obtain ⟨v,hv⟩ := exists_le_integral (integrable_finsetSum _ (fun i _ => hi i))
    exact ⟨nextState r v,h0 ▸ hv⟩
  obtain ⟨r,hr⟩ := exists_centered_path f ⟨2,by norm_num⟩ hc (fun i => feature_bound (obsAt i))
  refine ⟨r,fun o => ?_⟩
  have he : obsAt (Encodable.encode o) = o := by
    unfold obsAt; rw [Encodable.encodek]; rfl
  simpa only [f,he] using hr (Encodable.encode o)

end JointRatios
