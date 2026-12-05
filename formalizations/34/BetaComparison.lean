import GammaBounds
import BetaMoments

/-! The pending-color kernel as a perturbation of a beta distribution. -/
noncomputable section
namespace DelayedUrn
open Real ProbabilityTheory

def ordinary (r : Bool) (a g x : ℝ) := if r then betaPDFReal (a+1) g x else betaPDFReal a (g+1) x

theorem logCorrection_symm (a g x : ℝ) : logCorrection g a (1-x)=logCorrection a g x := by
  unfold logCorrection; rw [show 1-(1-x)=x by ring,add_comm g a]; ring

private theorem beta_symm (a g x : ℝ) : betaPDFReal g a (1-x)=betaPDFReal a g x := by
  by_cases h : 0<x ∧ x<1
  · have h' : 0<1-x ∧ 1-x<1 := by constructor <;> linarith [h.1,h.2]
    simp only [betaPDFReal,if_pos h,if_pos h',beta,show 1-(1-x)=x by ring,
      add_comm g a, mul_comm (Gamma g) (Gamma a)]; ring
  · have hn : ¬(0<1-x ∧ 1-x<1) := by intro hp; exact h ⟨by linarith [hp.2],by linarith [hp.1]⟩
    simp only [betaPDFReal,if_neg h,if_neg hn]

private theorem red_comparison {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1) :
    pending true a g x = betaPDFReal (a+1) g x * exp (logCorrection a g x) := by
  have hy : 0<1-x := by linarith
  have hs : 0<a+g := by positivity
  have h₁ : 0<a+1-x := by linarith
  have h₂ : 0<g+1-(1-x) := by linarith
  have g₁ := Gamma_pos_of_pos h₁
  have g₂ := Gamma_pos_of_pos h₂
  have ga := Gamma_pos_of_pos ha
  have gg := Gamma_pos_of_pos hg
  have gs := Gamma_pos_of_pos hs
  simp only [pending,if_true,kernel,factor,betaPDFReal,if_pos (And.intro hx hx'),beta,
    show a+1+g=(a+g)+1 by ring, Gamma_add_one ha.ne',Gamma_add_one hs.ne']
  refine strictMonoOn_log.injOn ?_ ?_ ?_
  · exact Set.mem_Ioi.mpr (by positivity)
  · exact Set.mem_Ioi.mpr (by positivity)
  simp (disch := positivity) only [log_mul,log_div,log_rpow,log_exp,log_one,logCorrection,logRatio,
    Gamma_add_one ha.ne',Gamma_add_one hg.ne']
  ring

theorem kernel_comparison {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1)
    (r : Bool) : pending r a g x = ordinary r a g x * exp (logCorrection a g x) := by
  cases r
  · have h := red_comparison hg ha (show 0<1-x by linarith) (show 1-x<1 by linarith)
    simpa only [pending,ordinary,if_true,Bool.false_eq_true,if_false,kernel_symm,logCorrection_symm,
      beta_symm,add_comm g a] using h
  · exact red_comparison ha hg hx hx'

#print axioms kernel_comparison
end DelayedUrn
