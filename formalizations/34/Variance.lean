import BetaComparison

namespace DelayedUrn
open Real ProbabilityTheory MeasureTheory

private theorem shifted_variance {a g : ℝ} (ha : 1≤a) (hg : 1≤g) :
    let b := a+g
    ((a+1)/(b+1))*(g/(b+1))/(b+2)+((a+1)/(b+1)-a/b)^2 ≤
      (3/b)*((a/b)*(g/b)) := by
  dsimp
  have h₁ : 0<a+g := by linarith
  have h₂ : 0<a+g+1 := by linarith
  have h₃ : 0<a+g+2 := by linarith
  field_simp
  obtain ⟨u,hu⟩ := exists_add_of_le ha
  obtain ⟨v,hv⟩ := exists_add_of_le hg
  have h₄ : 0≤u := by linarith
  have h₅ : 0≤v := by linarith
  subst a; subst g
  rw [←sub_nonneg]
  ring_nf
  positivity

theorem ordinary_variance {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) :
    let b := a+g
    (∫ x, (x-a/b)^2 * ordinary r a g x) ≤ (3/b)*((a/b)*(g/b)) := by
  dsimp
  cases r
  · simp only [ordinary,Bool.false_eq_true,if_false]
    rw [beta_variance_at (by linarith) (by linarith)]
    have h := shifted_variance hg ha
    dsimp at h
    have h₁ : 0<a+g := by linarith
    have h₂ : 0<a+g+1 := by linarith
    have he : a/(a+(g+1))-a/(a+g) = -((g+1)/(g+a+1)-g/(g+a)) := by
      rw [add_comm g a]; field_simp [h₁.ne',h₂.ne',show a+(g+1)≠0 by linarith]; ring
    rw [he,neg_sq]
    simpa only [add_comm g a,show a+(g+1)=a+g+1 by ring,
      show a+g+1+1=a+g+2 by ring,mul_comm (a/_) ((g+1)/_),mul_comm (g/(a+g)) (a/(a+g))] using h
  · simp only [ordinary,if_true]
    rw [beta_variance_at (by linarith) (by linarith)]
    simpa only [show a+1+g=a+g+1 by ring,show a+g+1+1=a+g+2 by ring] using shifted_variance ha hg

end DelayedUrn
