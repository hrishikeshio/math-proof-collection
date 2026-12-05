import UrnKernel

/-! Stability of finite-horizon expectations under the actual delayed transition. -/
noncomputable section
namespace DelayedUrn

theorem equal_mass_bound (n : ℕ) (f h : Bool → ℝ → ℝ → ℝ) (L : ℝ)
    {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool)
    (H : ∀ c u v, 1≤u → 1≤v → u+v=a+g+n → |f c u v-h c u v| ≤ L) :
    |expectation n f r a g-expectation n h r a g| ≤ L := by
  induction n generalizing a g r with
  | zero => exact H r a g ha hg (by simp)
  | succ n ih =>
    have hb : 0<a+g := by linarith
    have hsum : a/(a+g)+g/(a+g)=1 := by rw [←add_div,div_self hb.ne']
    have comb (i j k l : ℝ) (hi : |i-k| ≤ L) (hj : |j-l| ≤ L) :
        |a/(a+g)*i+g/(a+g)*j-(a/(a+g)*k+g/(a+g)*l)| ≤ L := by
      have ha' : 0≤a/(a+g) := div_nonneg (by linarith) hb.le
      have hg' : 0≤g/(a+g) := div_nonneg (by linarith) hb.le
      rw [show a/(a+g)*i+g/(a+g)*j-(a/(a+g)*k+g/(a+g)*l)=
          a/(a+g)*(i-k)+g/(a+g)*(j-l) by ring]
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ a/(a+g)*L+g/(a+g)*L := by
          rw [abs_mul,abs_mul,abs_of_nonneg ha',abs_of_nonneg hg']
          exact add_le_add (mul_le_mul_of_nonneg_left hi ha') (mul_le_mul_of_nonneg_left hj hg')
        _ = L := by rw [←add_mul,hsum,one_mul]
    cases r
    · change |step (expectation n f) false a g-step (expectation n h) false a g| ≤ L
      simp only [step,Bool.false_eq_true,if_false]
      apply comb <;> apply ih ha (by linarith) <;>
        intro c u v hu hv hh <;> apply H c u v hu hv <;> push_cast <;> linarith
    · change |step (expectation n f) true a g-step (expectation n h) true a g| ≤ L
      simp only [step,if_true]
      apply comb <;> apply ih (by linarith) hg <;>
        intro c u v hu hv hh <;> apply H c u v hu hv <;> push_cast <;> linarith

theorem iterate_stable {f : Bool → ℝ → ℝ → ℝ}
    (H : ∀ c a g, 1≤a → 1≤g → step f c a g=f c a g)
    (n : ℕ) (r : Bool) {a g : ℝ} (ha : 1≤a) (hg : 1≤g) :
    expectation n f r a g=f r a g := by
  induction n generalizing a g r with
  | zero => rfl
  | succ n ih =>
    change step (expectation n f) r a g=_
    rw [←H r a g ha hg]
    cases r <;> simp only [step,Bool.false_eq_true,if_false,if_true]
    all_goals rw [ih _ (by linarith) (by linarith),ih _ (by linarith) (by linarith)]

theorem expect_one (n : ℕ) (r : Bool) {a g : ℝ} (ha : 1≤a) (hg : 1≤g) :
    expectation n (fun _ _ _ => 1) r a g=1 := by
  apply iterate_stable _ n r ha hg
  intro c u v hu hv
  simp [step,←add_div,show u+v≠0 by linarith]

end DelayedUrn
