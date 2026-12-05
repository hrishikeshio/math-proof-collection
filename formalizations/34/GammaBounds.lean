import UrnKernel

/-! Uniform estimates for the correction to an ordinary beta density. -/
noncomputable section
namespace DelayedUrn
open Real

def logRatio (y u : ℝ) := log (Gamma (y+1)) - log (Gamma (y+1-u))

theorem gamma_bounds {y u : ℝ} (hy : 0<y) (hu : 0<u) (hv : u<1) :
    u*log y ≤ logRatio y u ∧ logRatio y u ≤ u*log (y+1-u) := by
  have hyu : 0<y+1-u := by linarith
  have interp (s t a b : ℝ) (hs : 0<s) (ht : 0<t) (ha : 0≤a) (hb : 0≤b)
      (hsum : a+b=1) : log (Gamma (a*s+b*t)) ≤ a*log (Gamma s)+b*log (Gamma t) :=
    convexOn_log_Gamma.2 hs ht ha hb hsum
  have lo := interp y (y+1) u (1-u) hy (by linarith) hu.le (by linarith) (by ring)
  rw [show u*y+(1-u)*(y+1)=y+1-u by ring,Gamma_add_one hy.ne',
      log_mul hy.ne' (Gamma_pos_of_pos hy).ne'] at lo
  have hi := interp (y+1-u) ((y+1-u)+1) (1-u) u hyu (by linarith) (by linarith) hu.le (by ring)
  rw [show (1-u)*(y+1-u)+u*((y+1-u)+1)=y+1 by ring,Gamma_add_one hyu.ne',
      log_mul hyu.ne' (Gamma_pos_of_pos hyu).ne'] at hi
  unfold logRatio
  constructor
  · rw [Gamma_add_one hy.ne',log_mul hy.ne' (Gamma_pos_of_pos hy).ne']
    nlinarith
  · nlinarith

def logCorrection (a g x : ℝ) :=
  logRatio a x - x*log ((a+g)*x) + logRatio g (1-x) - (1-x)*log ((a+g)*(1-x))

private theorem weighted_log_le (y b u : ℝ) (hy : 0<y) (hb : 0<b) (hu : 0<u) :
    u*(log y-log (b*u)) ≤ y/b-u := by
  have hr := log_le_sub_one_of_pos (div_pos hy (mul_pos hb hu))
  rw [log_div hy.ne' (mul_pos hb hu).ne'] at hr
  calc
    _ ≤ u*(y/(b*u)-1) := mul_le_mul_of_nonneg_left hr hu.le
    _ = _ := by field_simp

theorem correction_bounds {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1) :
    -((x-a/(a+g))^2/((a/(a+g))*(g/(a+g)))) ≤ logCorrection a g x ∧
    logCorrection a g x ≤ 1/(a+g) := by
  let b := a+g
  have hb : 0<b := add_pos ha hg
  have hy : 0<1-x := by linarith
  obtain ⟨la,ua⟩ := gamma_bounds ha hx hx'
  obtain ⟨lg,ug⟩ := gamma_bounds hg hy (show 1-x<1 by linarith)
  have low (c u : ℝ) (hc : 0<c) (hu : 0<u) :
      u*(log c-log (b*u)) ≥ u*(1-(b*u)/c) := by
    have h := log_le_sub_one_of_pos (div_pos (mul_pos hb hu) hc)
    rw [log_div (mul_pos hb hu).ne' hc.ne'] at h
    exact mul_le_mul_of_nonneg_left (by linarith : 1-b*u/c ≤ log c-log (b*u)) hu.le
  have lo₁ := low a x ha hx
  have lo₂ := low g (1-x) hg hy
  have up₁ := weighted_log_le (a+1-x) b x (by linarith) hb hx
  have up₂ := weighted_log_le (g+1-(1-x)) b (1-x) (by linarith) hb hy
  change -( (x-a/b)^2 / ((a/b)*(g/b))) ≤ _ ∧ _ ≤ 1/b
  have id₁ : -((x-a/b)^2 / ((a/b)*(g/b))) =
      x*(1-b*x/a)+(1-x)*(1-b*(1-x)/g) := by
    dsimp [b]; field_simp [ha.ne',hg.ne',show a+g≠0 by positivity]; ring
  have id₂ : (a+1-x)/b-x + ((g+1-(1-x))/b-(1-x))=1/b := by
    dsimp [b]; field_simp [show a+g≠0 by positivity]; ring
  rw [id₁,←id₂]
  change _ ≤ logRatio a x - x*log (b*x) + logRatio g (1-x) - (1-x)*log (b*(1-x)) ∧ _ ≤ _
  constructor
  · linarith
  · change logRatio a x - x*log (b*x) + logRatio g (1-x) - (1-x)*log (b*(1-x)) ≤ _
    linarith

#print axioms correction_bounds
end DelayedUrn
