import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# A finite comparison for exponentially weighted distances in a unit disk

Hrishikesh Huilgolkar. The line-coordinate integral weights an ordered point pair
by its separation (the polar Jacobian) and by its allowed starting interval.
With `s` equal to the total extension to the endpoints, these factors are
`l - s` and `s`. Increasing the penalty from zero to sixteen increases the
resulting mean distance.
-/

namespace WeightedChords

open MeasureTheory intervalIntegral Set

noncomputable def kernel (c : ℝ) (j : ℕ) (l : ℝ) : ℝ :=
  ∫ s in 0..l, Real.exp (-c * s) * s * (l - s) ^ j

noncomputable def chord (h : ℝ) : ℝ := 2 * Real.sqrt (1 - h ^ 2)

noncomputable def mass (c : ℝ) (j : ℕ) : ℝ :=
  ∫ h in (-1 : ℝ)..1, kernel c j (chord h)

noncomputable def diskMean (c : ℝ) : ℝ := mass c 2 / mass c 1

private theorem quartic_deriv (A B C D E x : ℝ) :
    HasDerivAt (fun t => A*t^4 + B*t^3 + C*t^2 + D*t + E)
      (4*A*x^3 + 3*B*x^2 + 2*C*x + D) x := by
  have hx := hasDerivAt_id x
  apply ((((((hx.pow 4).const_mul A).add ((hx.pow 3).const_mul B)).add
    ((hx.pow 2).const_mul C)).add (hx.const_mul D)).add_const E).congr_deriv
  dsimp
  ring

private theorem exp_quartic_deriv (c A B C D E x : ℝ) :
    HasDerivAt (fun t => Real.exp (-c*t) * (A*t^4+B*t^3+C*t^2+D*t+E))
      (Real.exp (-c*x) * (4*A*x^3+3*B*x^2+2*C*x+D-c*(A*x^4+B*x^3+C*x^2+D*x+E))) x := by
  have hx := hasDerivAt_id x
  apply (((hx.const_mul (-c)).exp).mul (quartic_deriv A B C D E x)).congr_deriv
  dsimp
  ring

private theorem primitive (c l A B C D E : ℝ) (j : ℕ)
    (hp : ∀ x : ℝ, x*(l-x)^j =
        4*A*x^3+3*B*x^2+2*C*x+D-c*(A*x^4+B*x^3+C*x^2+D*x+E)) :
    kernel c j l = Real.exp (-c*l)*(A*l^4+B*l^3+C*l^2+D*l+E)-E := by
  let F := fun t : ℝ => Real.exp (-c*t)*(A*t^4+B*t^3+C*t^2+D*t+E)
  have hd (t : ℝ) : HasDerivAt F (Real.exp (-c*t)*t*(l-t)^j) t := by
    rw [mul_assoc, hp]
    exact exp_quartic_deriv c A B C D E t
  have hc : Continuous (fun s : ℝ => Real.exp (-c*s)*s*(l-s)^j) := by fun_prop
  simpa [kernel, F] using
    (integral_eq_sub_of_hasDerivAt (a := 0) (b := l) (fun t _ => hd t)
      (hc.intervalIntegrable 0 l))

theorem kernel_zero_one (l : ℝ) : kernel 0 1 l = l^3/6 := by
  rw [primitive 0 l 0 (-1/3) (l/2) 0 0 1 (by intro x; ring)]
  simp
  ring

theorem kernel_zero_two (l : ℝ) : kernel 0 2 l = l^4/12 := by
  rw [primitive 0 l (1/4) (-2*l/3) (l^2/2) 0 0 2 (by intro x; ring)]
  simp
  ring

theorem kernel_sixteen_one (l : ℝ) :
    256 * kernel 16 1 l = l - 1/8 + Real.exp (-16*l)*(l+1/8) := by
  rw [primitive 16 l 0 0 (1/16) (1/128-l/16) (1/2048-l/256) 1 (by intro x; ring)]
  ring

theorem kernel_sixteen_two (l : ℝ) :
    256 * kernel 16 2 l = l^2-l/4+3/128-Real.exp (-16*l)*(l/8+3/128) := by
  rw [primitive 16 l 0 (-1/16) (l/8-3/256) (-l^2/16+l/64-3/2048)
    (-l^2/256+l/1024-3/32768) 2 (by intro x; ring)]
  ring

private theorem kernel_one_bounds {l : ℝ} (hl : 0 ≤ l) :
    l-1/8 ≤ 256 * kernel 16 1 l ∧ 256 * kernel 16 1 l ≤ l := by
  rw [kernel_sixteen_one]
  have he := Real.add_one_le_exp (16*l)
  have hi : Real.exp (-16*l)*(16*l+1) ≤ 1 := by
    rw [show -16*l = -(16*l) by ring, Real.exp_neg, ← div_eq_inv_mul]
    exact (div_le_one (Real.exp_pos _)).mpr he
  have hz := Real.exp_pos (-16*l)
  constructor
  · nlinarith [mul_nonneg hz.le (show 0 ≤ l+1/8 by linarith)]
  · nlinarith [mul_nonneg hz.le hl]

private theorem kernel_two_lower {l : ℝ} (hl : 0 ≤ l) :
    l^2-l/4 ≤ 256 * kernel 16 2 l := by
  rw [kernel_sixteen_two]
  have he := Real.add_one_le_exp (16*l)
  have hi : Real.exp (-16*l)*(16*l+1) ≤ 1 := by
    rw [show -16*l = -(16*l) by ring, Real.exp_neg, ← div_eq_inv_mul]
    exact (div_le_one (Real.exp_pos _)).mpr he
  nlinarith [mul_nonneg (Real.exp_pos (-16*l)).le hl]

theorem chord_nonneg (h : ℝ) : 0 ≤ chord h := by unfold chord; positivity

theorem chord_le_two (h : ℝ) : chord h ≤ 2 := by
  have hs : Real.sqrt (1 - h ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg h])
  unfold chord
  linarith

theorem chord_sq {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) : chord h ^ 2 = 4*(1-h^2) := by
  have ht : 0 ≤ 1-h^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hh.1)]
  rw [chord, mul_pow, Real.sq_sqrt ht]
  ring

private theorem chord_cont : Continuous chord := by unfold chord; fun_prop

theorem kernel_cont (c : ℝ) (j : ℕ) (hc : c = 0 ∨ c = 16)
    (hj : j = 1 ∨ j = 2) : Continuous (kernel c j) := by
  rcases hc with rfl | rfl <;> rcases hj with rfl | rfl
  · simp_rw [show kernel 0 1 = fun l => l^3/6 by funext; exact kernel_zero_one _]
    fun_prop
  · simp_rw [show kernel 0 2 = fun l => l^4/12 by funext; exact kernel_zero_two _]
    fun_prop
  · have hf : kernel 16 1 = fun l => (l-1/8+Real.exp (-16*l)*(l+1/8))/256 := by
      funext l; linarith [kernel_sixteen_one l]
    rw [hf]; fun_prop
  · have hf : kernel 16 2 = fun l => (l^2-l/4+3/128-Real.exp (-16*l)*(l/8+3/128))/256 := by
      funext l; linarith [kernel_sixteen_two l]
    rw [hf]; fun_prop

private theorem compare_integrals (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ h ∈ Icc (-1 : ℝ) 1, f h ≤ g h) :
    (∫ h in (-1 : ℝ)..1, f h) ≤ ∫ h in (-1 : ℝ)..1, g h :=
  integral_mono_on (by norm_num) (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hle

theorem chord_second_moment : (∫ h in (-1 : ℝ)..1, chord h ^ 2) = 16/3 := by
  calc
    _ = ∫ h in (-1 : ℝ)..1, 4*(1-h^2) := by
      apply integral_congr
      intro h hh
      exact chord_sq (by simpa only [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hh)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (f := fun _ : ℝ => (1:ℝ)) (g := fun h : ℝ => h^2) (continuous_const.intervalIntegrable _ _)
        ((continuous_id.pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
      norm_num

theorem diskMean_zero_le_one : diskMean 0 ≤ 1 := by
  have h1 := (kernel_cont 0 1 (Or.inl rfl) (Or.inl rfl)).comp chord_cont
  have h2 := (kernel_cont 0 2 (Or.inl rfl) (Or.inr rfl)).comp chord_cont
  have hn : 0 ≤ mass 0 1 := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    rw [kernel_zero_one]
    positivity [chord_nonneg t]
  have hle : mass 0 2 ≤ mass 0 1 := by
    apply compare_integrals _ _ h2 h1
    intro t _
    change kernel 0 2 (chord t) ≤ kernel 0 1 (chord t)
    rw [kernel_zero_one, kernel_zero_two]
    nlinarith [mul_nonneg (show 0 ≤ chord t^3 by positivity [chord_nonneg t])
      (sub_nonneg.mpr (chord_le_two t))]
  by_cases hp : 0 < mass 0 1
  · exact (div_le_one hp).mpr hle
  · simp [diskMean, le_antisymm (le_of_not_gt hp) hn]

theorem one_lt_diskMean_sixteen : 1 < diskMean 16 := by
  let L := ∫ h in (-1 : ℝ)..1, chord h
  have hL := chord_cont.intervalIntegrable (μ := volume) (-1) 1
  have hL2 := (chord_cont.pow 2).intervalIntegrable (μ := volume) (-1) 1
  have h16 (j : ℕ) (hj : j = 1 ∨ j = 2) :
      Continuous (fun h => (256:ℝ)*kernel 16 j (chord h)) :=
    continuous_const.mul ((kernel_cont 16 j (Or.inr rfl) hj).comp chord_cont)
  have hLmax : L ≤ 4 := by
    have hz := compare_integrals chord (fun _ => 2) chord_cont continuous_const (fun h _ => chord_le_two h)
    norm_num [intervalIntegral.integral_const] at hz
    exact hz
  have hLmin : 16/3 ≤ 2*L := by
    have hz := compare_integrals (fun h => chord h^2) (fun h => 2*chord h) (chord_cont.pow 2)
      (continuous_const.mul chord_cont) (fun h _ => by
        nlinarith [mul_nonneg (chord_nonneg h) (sub_nonneg.mpr (chord_le_two h))])
    rw [chord_second_moment, intervalIntegral.integral_const_mul] at hz
    exact hz
  have h1 := compare_integrals (fun h => chord h - 1/8) _ (chord_cont.sub continuous_const)
    (h16 1 (Or.inl rfl)) (fun h _ => (kernel_one_bounds (chord_nonneg h)).1)
  have h2 := compare_integrals _ chord (h16 1 (Or.inl rfl)) chord_cont
    (fun h _ => (kernel_one_bounds (chord_nonneg h)).2)
  have h3 := compare_integrals (fun h => chord h ^ 2 - (1/4:ℝ)*chord h) _
    ((chord_cont.pow 2).sub (continuous_const.mul chord_cont)) (h16 2 (Or.inr rfl))
    (fun h _ => by linarith [kernel_two_lower (chord_nonneg h)])
  rw [intervalIntegral.integral_sub hL (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul] at h1
  rw [intervalIntegral.integral_const_mul] at h2
  rw [intervalIntegral.integral_sub (f := fun h => chord h^2) (g := fun h => (1/4:ℝ)*chord h)
    hL2 ((continuous_const.mul chord_cont).intervalIntegrable _ _),
    chord_second_moment, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h3
  unfold diskMean
  dsimp [L, mass] at *
  norm_num at h1
  apply (one_lt_div ?_).mpr
  · linarith
  · linarith

theorem diskMean_zero_lt_sixteen : diskMean 0 < diskMean 16 :=
  diskMean_zero_le_one.trans_lt one_lt_diskMean_sixteen

theorem not_antitone_diskMean : ¬ AntitoneOn diskMean (Ici 0) := by
  intro h
  exact diskMean_zero_lt_sixteen.not_ge (h (by simp) (by norm_num) (by norm_num))

end WeightedChords
