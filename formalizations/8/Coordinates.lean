import BouncingCurves
import DiamondBounds
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
namespace Slicing
open Set Real

private def affIso (s o : ℝ) (hs : 0<s) : ℝ ≃o ℝ where
  toFun x := s*x+o
  invFun y := (y-o)/s
  left_inv x := by dsimp; field_simp; ring
  right_inv y := by dsimp; field_simp; ring
  map_rel_iff' := by intro x y; change s*x+o ≤ s*y+o ↔ x ≤ y; simp [hs]

def xScale (N : ℕ) := π/width N
def yScale (N : ℕ) := 2/(height (width N) (width N+1)-height (width N) (-1))
theorem xScale_pos {N : ℕ} (hm : 0<width N) : 0<xScale N := div_pos pi_pos hm
theorem yScale_pos {N : ℕ} (hm : 0<width N) : 0<yScale N :=
  div_pos (by norm_num) (sub_pos.mpr (height_strict hm (by linarith)))
def xOffset (N : ℕ) := -xScale N/2
def yOffset (N : ℕ) := -1-yScale N*height (width N) (-1)
def xAxis {N : ℕ} (hm : 0<width N) := affIso (xScale N) (xOffset N) (xScale_pos hm)
def yAxis {N : ℕ} (hm : 0<width N) := (heightIso hm).trans (affIso (yScale N) (yOffset N) (yScale_pos hm))
def chart {N : ℕ} (hm : 0<width N) : (ℝ×ℝ) ≃ₜ (ℝ×ℝ) :=
  (xAxis hm).toHomeomorph.prodCongr (yAxis hm).toHomeomorph
theorem chart_eq {N : ℕ} (hm : 0<width N) (p : ℝ×ℝ) :
    chart hm p=reshape (width N) (xScale N) (yScale N) (xOffset N) (yOffset N) p := rfl

theorem xFirst {N : ℕ} (hm : 0<width N) : xAxis hm (1/2)=0 := by
  change xScale N*(1/2)+(-xScale N/2)=0; ring
theorem xLast {N : ℕ} (hm : 0<width N) : xAxis hm (width N+1/2)=π := by
  change π/width N*(width N+1/2)+(-(π/width N)/2)=π
  field_simp [hm.ne']; ring
theorem yBottom {N : ℕ} (hm : 0<width N) : yAxis hm (-1) = -1 := by
  change yScale N*height _ _ +(-1-yScale N*height _ _)= -1; ring
theorem yTop {N : ℕ} (hm : 0<width N) : yAxis hm (width N+1)=1 := by
  have h := sub_pos.mpr (height_strict hm (show -1<width N+1 by linarith))
  change 2/(height _ _-height _ _)*height _ _ +(-1-2/(height _ _-height _ _)*height _ _)=1
  field_simp [h.ne']; ring

def graph {N : ℕ} (hm : 0<width N) (c : Curve N) (x : ℝ) : ℝ :=
  yAxis hm (raw N c ((xAxis hm).symm x))

theorem graph_range {N : ℕ} (hm : 0<width N) (c : Curve N) {x : ℝ} (hx : x ∈ Icc 0 π) :
    graph hm c x ∈ Ioo (-1) 1 := by
  let t := (xAxis hm).symm x
  have ht : t ∈ Icc (1/2) (width N+1/2) :=
    ⟨(xAxis hm).le_symm_apply.mpr (by rw [xFirst]; exact hx.1),
     (xAxis hm).symm_apply_le.mpr (by rw [xLast]; exact hx.2)⟩
  have hh := raw_bounds (idx_pos c.2) (idx_le c.2) ht.1 ht.2
  have hb : -1 < raw N c t ∧ raw N c t < width N+1 := by
    rcases c with ⟨b,i⟩; cases b <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true,peak] <;>
      constructor <;> linarith [hh.1,hh.2]
  exact ⟨(yBottom hm) ▸ (yAxis hm).strictMono hb.1,(yTop hm) ▸ (yAxis hm).strictMono hb.2⟩

theorem graph_diff {N : ℕ} (hm : 0<width N) (c : Curve N) : Differentiable ℝ (graph hm c) := by
  change Differentiable ℝ (fun x => yScale N*smoothRaw N c ((x-xOffset N)/xScale N)+yOffset N)
  apply Differentiable.add_const; apply Differentiable.const_mul
  exact (smooth_diff hm c).comp ((differentiable_id.sub_const _).div_const _)

theorem only_one_turn {N : ℕ} (hm : 0<width N) (c : Curve N) {x : ℝ} (hx : x ∈ Ioo 0 π)
    (h : IsLocalExtr (graph hm c) x) : x=xAxis hm (2*(idx c.2:ℝ)) := by
  let t := (xAxis hm).symm x
  have ht : t ∈ Icc (1/2) (width N+1/2) :=
    ⟨(xAxis hm).le_symm_apply.mpr (by rw [xFirst]; exact hx.1.le),
     (xAxis hm).symm_apply_le.mpr (by rw [xLast]; exact hx.2.le)⟩
  by_contra hne
  have hn : t≠2*(idx c.2:ℝ) := fun he => hne ((xAxis hm).symm_apply_eq.mp he)
  have hd := (smooth_diff hm c t).hasDerivAt
  have ha : HasDerivAt (fun x : ℝ => (x-xOffset N)/xScale N) (1/xScale N) x :=
    ((hasDerivAt_id x).sub_const _).div_const _
  have HH : HasDerivAt (smoothRaw N c) (deriv (smoothRaw N c) t) ((x-xOffset N)/xScale N) := hd
  have H := (HasDerivAt.const_mul (yScale N) (HH.comp x ha)).add_const (yOffset N)
  change HasDerivAt (graph hm c) _ x at H
  have heq := H.deriv.symm.trans h.deriv_eq_zero
  exact (mul_ne_zero (yScale_pos hm).ne' (mul_ne_zero (smooth_regular hm c ht hn)
    (div_ne_zero one_ne_zero (xScale_pos hm).ne'))) heq

theorem graph_no_triple {N : ℕ} (hm : 0<width N) {a b c : Curve N}
    (hab : a≠b) (hbc : b≠c) (hac : a≠c) (x : ℝ) :
    ¬(graph hm a x=graph hm b x ∧ graph hm b x=graph hm c x) := by
  rintro ⟨h1,h2⟩
  exact no_triple hab hbc hac _ ⟨(yAxis hm).injective h1,(yAxis hm).injective h2⟩

def crosses {ι : Type*} (f : ι → ℝ → ℝ) (i j : ι) : Prop :=
  ∃ x ∈ Ioo 0 π, f i x=f j x ∧
    (∀ y ∈ Icc 0 π, f i y=f j y → y=x) ∧
    ∀ u ∈ Ico 0 x, ∀ v ∈ Ioc x π, (f i u-f j u)*(f i v-f j v)<0

theorem graph_crosses {N : ℕ} (hm : 0<width N) (c d : Curve N) (hne : c≠d) :
    crosses (graph hm) c d := by
  have hn : 0<N := by
    by_contra! h
    have e : N=0 := by omega
    simp [e,width] at hm
  obtain ⟨t,ht,he,hu,hp⟩ := proper_crossing hn c d hne
  set X := xAxis hm
  set Y := yAxis hm
  have left : X (1/2)=0 := xFirst hm
  have right : X (width N+1/2)=π := xLast hm
  refine ⟨X t,⟨left ▸ X.strictMono ht.1,right ▸ X.strictMono ht.2⟩,?_,?_,?_⟩
  · change Y (raw N c (X.symm (X t)))=Y (raw N d (X.symm (X t)))
    rw [X.symm_apply_apply,he]
  · intro y hy h
    have h1 : 1/2 ≤ X.symm y := X.le_symm_apply.mpr (left ▸ hy.1)
    have h2 : X.symm y ≤ width N+1/2 := X.symm_apply_le.mpr (right ▸ hy.2)
    exact X.symm_apply_eq.mp (hu _ ⟨h1,h2⟩ (Y.injective h))
  · intro u hu' v hv'
    have rawu : X.symm u ∈ Ico (1/2) t :=
      ⟨X.le_symm_apply.mpr (left ▸ hu'.1),X.symm_apply_lt.mpr hu'.2⟩
    have rawv : X.symm v ∈ Ioc t (width N+1/2) :=
      ⟨X.lt_symm_apply.mpr hv'.1,X.symm_apply_le.mpr (right ▸ hv'.2)⟩
    rcases mul_neg_iff.mp (hp _ rawu _ rawv) with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr (Y.strictMono (sub_pos.mp h1))) (sub_neg.mpr (Y.strictMono (sub_neg.mp h2)))
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr (Y.strictMono (sub_neg.mp h1))) (sub_pos.mpr (Y.strictMono (sub_pos.mp h2)))

end Slicing
