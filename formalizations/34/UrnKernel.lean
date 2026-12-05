import Mathlib

/-! The positive-density kernel for the Pólya urn with a two-draw delay.
The color drawn today is pending for one more draw. -/
noncomputable section
namespace DelayedUrn
open Real

def factor (a x : ℝ) : ℝ := a * x ^ (a-1-x) / Gamma (a+1-x)

def kernel (a g x : ℝ) : ℝ := Gamma (a+g)/(a+g)*factor a x*factor g (1-x)

def pending (r : Bool) (a g x : ℝ) : ℝ :=
  if r then (a+g)*x/a*kernel a g x else (a+g)*(1-x)/g*kernel a g x

theorem kernel_symm (a g x : ℝ) : kernel g a (1-x)=kernel a g x := by
  unfold kernel; rw [show 1-(1-x)=x by ring,add_comm g a]; ring

private theorem factor_succ {a x : ℝ} (ha : 0<a) (hx : 0<x) (hx' : x<1) :
    factor (a+1) x = ((a+1)*x/(a*(a+1-x)))*factor a x := by
  have hp : 0<a+1-x := by linarith
  unfold factor
  rw [show a+1-1-x=(a-1-x)+1 by ring, rpow_add_one hx.ne',
      show a+1+1-x=(a+1-x)+1 by ring, Gamma_add_one hp.ne']
  field_simp [ha.ne',hp.ne',(Gamma_pos_of_pos hp).ne']

theorem kernel_add_red {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1) :
    kernel (a+1) g x=((a+g)^2/(a+g+1))*((a+1)*x/(a*(a+1-x)))*kernel a g x := by
  unfold kernel
  have hs : 0<a+g := by positivity
  rw [show a+1+g=(a+g)+1 by ring,Gamma_add_one hs.ne',factor_succ ha hx hx']
  field_simp [ha.ne',hs.ne',show a+1-x≠0 by linarith,show a+g+1≠0 by linarith]

def step (f : Bool → ℝ → ℝ → ℝ) (r : Bool) (a g : ℝ) : ℝ :=
  let a' := if r then a+1 else a
  let g' := if r then g else g+1
  a/(a+g)*f true a' g' + g/(a+g)*f false a' g'

private theorem red_step {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1) :
    step (fun r a g => pending r a g x) true a g = pending true a g x := by
  simp only [step,pending,if_true,Bool.false_eq_true,if_false]
  rw [kernel_add_red ha hg hx hx']
  field_simp [ha.ne',hg.ne',show a+g≠0 by linarith,show a+1-x≠0 by linarith,
      show a+g+1≠0 by linarith,show a+1≠0 by linarith]
  ring

theorem harmonic {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1)
    (r : Bool) : step (fun c a g => pending c a g x) r a g = pending r a g x := by
  cases r
  · have h := red_step hg ha (show 0<1-x by linarith) (show 1-x<1 by linarith)
    simp only [step,pending,if_true,Bool.false_eq_true,if_false] at h ⊢
    simpa only [kernel_symm,show 1-(1-x)=x by ring,add_comm g a,add_comm (g+1) a,
      add_comm (g/(a+g)*_) (a/(a+g)*_)] using h
  · exact red_step ha hg hx hx'

theorem first_draw {a g : ℝ} (ha : 0<a) (hg : 0<g) (x : ℝ) :
    a/(a+g)*pending true a g x + g/(a+g)*pending false a g x = kernel a g x := by
  simp only [pending,if_true,Bool.false_eq_true,if_false]
  field_simp [ha.ne',hg.ne',show a+g≠0 by linarith]
  ring

/-- Conditioning on the next draw uses the active masses. The waiting ball
enters only after that draw, and the drawn color then becomes pending. -/
def expectation (n : ℕ) (f : Bool → ℝ → ℝ → ℝ) : Bool → ℝ → ℝ → ℝ :=
  Nat.rec f (fun _ v => step v) n

theorem harmonic_iterate (n : ℕ) {a g x : ℝ} (ha : 0<a) (hg : 0<g)
    (hx : 0<x) (hx' : x<1) (r : Bool) :
    expectation n (fun c a g => pending c a g x) r a g = pending r a g x := by
  induction n generalizing a g r with
  | zero => rfl
  | succ n ih =>
    change step (expectation n _) r a g = _
    rw [←harmonic ha hg hx hx' r]
    cases r <;> simp only [step,if_true,Bool.false_eq_true,if_false]
    all_goals rw [ih (by positivity) (by positivity),ih (by positivity) (by positivity)]

#print axioms harmonic_iterate
end DelayedUrn
