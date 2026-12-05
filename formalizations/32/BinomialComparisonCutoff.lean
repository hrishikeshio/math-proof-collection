import Mathlib

/-!
# Exact tests for the two-coin cutoff of Addona, Wagon and Wilf

Hrishikesh Huilgolkar. The authors proved eventual decrease at each fixed
index and asked for estimates on the first permanent decrease, suggesting
the upper bound 3j². The probability below is their independent-binomial
strict-win probability, with ties awarded to the stronger coin.
https://arxiv.org/pdf/1002.1763#page=38
-/

namespace BinomialComparisonCutoff
open Finset

/-- A binomial mass before dividing by the nth power of a common denominator. -/
def mass {R : Type*} [CommRing R] (n k : ℕ) (head tail : R) : R :=
  (n.choose k : R) * head^k * tail^(n-k)

def winWeight {R : Type*} [CommRing R] (n : ℕ) (qh qt ph pt : R) : R :=
  ∑ i ∈ range (n+1), mass n i qh qt * ∑ k ∈ range i, mass n k ph pt

noncomputable def win (n : ℕ) (q p : ℝ) : ℝ := winWeight n q (1-q) p (1-p)

noncomputable def weak (j : ℕ) : ℝ := (1 - Real.sqrt (j / ((j:ℝ)+1))) / 2
noncomputable def strong (j n : ℕ) : ℝ := weak j + 1 / (2*(n:ℝ)+2*j-1)
def rounds (j n : ℕ) := n + 2*j - 1

def success (j n : ℕ) : Prop :=
  win (rounds j n + 1) (weak j) (strong j n) < win (rounds j n) (weak j) (strong j n)

def IsCutoff (j N : ℕ) : Prop :=
  1 ≤ N ∧ (∀ n ≥ N, success j n) ∧ ∀ k, 1 ≤ k → k < N → ∃ n ≥ k, ¬ success j n

private lemma map_weight {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (u v w z : R) :
    f (winWeight n u v w z) = winWeight n (f u) (f v) (f w) (f z) := by
  simp [winWeight, mass, map_sum]

private lemma scale_mass (n i : ℕ) (hi : i ≤ n) (c h t : ℝ) :
    mass n i (c*h) (c*t) = c^n * mass n i h t := by
  unfold mass
  rw [mul_pow, mul_pow, ← Nat.add_sub_of_le hi, Nat.add_sub_cancel_left]
  ring

private lemma scale_weight (n : ℕ) (c u v w z : ℝ) :
    winWeight n (c*u) (c*v) (c*w) (c*z) = (c^n)^2 * winWeight n u v w z := by
  unfold winWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa using hi
  rw [scale_mass n i hin, show (∑ k ∈ range i, mass n k (c*w) (c*z)) =
      c^n * ∑ k ∈ range i, mass n k w z from by
    rw [mul_sum]
    exact sum_congr rfl (fun k hk => scale_mass n k (by have := mem_range.mp hk; omega) _ _ _)]
  ring

/-- Exact arithmetic in the quadratic field of the two coin biases. -/
def rad (j : ℕ) : ℤ := j*(j+1)
def gapDen (j n : ℕ) : ℤ := 2*n+2*j-1
def den (j n : ℕ) : ℤ := 2*(j+1)*gapDen j n
def weakNum (j n : ℕ) : Zsqrtd (rad j) := ⟨(j+1)*gapDen j n, -gapDen j n⟩
def strongNum (j n : ℕ) := weakNum j n + ((2*((j:ℤ)+1) : ℤ) : Zsqrtd (rad j))

noncomputable def eval (j : ℕ) : Zsqrtd (rad j) →+* ℝ := Zsqrtd.toReal (by unfold rad; positivity)

private lemma eval_eq (j : ℕ) (a : Zsqrtd (rad j)) :
    eval j a = (a.re : ℝ) + (a.im : ℝ) * √(rad j : ℝ) := rfl

private lemma bias_scaled (j n : ℕ) (hn : 1 ≤ n) :
    eval j (weakNum j n) = (den j n : ℝ) * weak j ∧
    eval j (strongNum j n) = (den j n : ℝ) * strong j n := by
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hd : 0 < 2*(n:ℝ)+2*j-1 := by exact_mod_cast (show (0:ℤ) < 2*n+2*j-1 by omega)
  have hr : Real.sqrt ((j:ℝ)/((j:ℝ)+1)) = Real.sqrt ((j:ℝ)*((j:ℝ)+1))/((j:ℝ)+1) := by
    have h₁ := Real.sq_sqrt (show (0:ℝ) ≤ j/((j:ℝ)+1) by positivity)
    have h₂ := Real.sq_sqrt (show (0:ℝ) ≤ j*((j:ℝ)+1) by positivity)
    apply (eq_div_iff hj.ne').2
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, h₁, div_mul_eq_mul_div]
    field_simp
    nlinarith
  have hq : eval j (weakNum j n) = (den j n : ℝ) * weak j := by
    rw [eval_eq, weak, hr]
    dsimp [weakNum, den, gapDen, rad]
    push_cast
    field_simp [hj.ne']
    ring
  refine ⟨hq, ?_⟩
  rw [strongNum, map_add, map_intCast, hq]
  have hc : (den j n : ℝ) = 2*((j:ℝ)+1)*(2*(n:ℝ)+2*j-1) := by
    unfold den gapDen
    push_cast
    ring
  rw [hc, strong]
  push_cast
  generalize hz : 2*(n:ℝ)+2*j-1 = z at hd ⊢
  field_simp [hd.ne']

def raw (j n m : ℕ) : Zsqrtd (rad j) :=
  let c : Zsqrtd (rad j) := den j n
  winWeight m (weakNum j n) (c-weakNum j n) (strongNum j n) (c-strongNum j n)

def delta (j n : ℕ) : Zsqrtd (rad j) :=
  raw j n (rounds j n + 1) - (den j n : Zsqrtd (rad j))^2 * raw j n (rounds j n)

private lemma eval_raw (j n m : ℕ) (hn : 1 ≤ n) :
    eval j (raw j n m) = ((den j n : ℝ)^m)^2 * win m (weak j) (strong j n) := by
  have h := bias_scaled j n hn
  simp only [raw, map_weight, map_sub, map_intCast, h.1, h.2]
  dsimp [win]
  convert scale_weight m (den j n) (weak j) (1-weak j) (strong j n) (1-strong j n) using 2 <;> ring

theorem eval_delta (j n : ℕ) (hn : 1 ≤ n) :
    eval j (delta j n) = ((den j n : ℝ)^(rounds j n+1))^2 *
      (win (rounds j n+1) (weak j) (strong j n) - win (rounds j n) (weak j) (strong j n)) := by
  simp only [delta, map_sub, map_mul, map_pow, map_intCast, eval_raw _ _ _ hn, pow_succ]
  ring

private def positiveCert (j : ℕ) (a : Zsqrtd (rad j)) : Prop :=
  (0 < a.re ∧ rad j * a.im^2 < a.re^2) ∨
  (0 ≤ a.im ∧ a.re^2 < rad j * a.im^2) ∨ (0 < a.re ∧ 0 ≤ a.im)

private instance (j) (a : Zsqrtd (rad j)) : Decidable (positiveCert j a) := by
  unfold positiveCert
  infer_instance

private lemma eval_pos {j : ℕ} {a : Zsqrtd (rad j)} (h : positiveCert j a) : 0 < eval j a := by
  rw [eval_eq]
  have hs : (√(rad j : ℝ)) ^ 2 = (rad j : ℝ) := Real.sq_sqrt (by unfold rad; positivity)
  have hp : ((a.im:ℝ)*√(rad j : ℝ))^2 = (rad j : ℝ)*(a.im:ℝ)^2 := by rw [mul_pow, hs, mul_comm]
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have hi : (0:ℝ) < a.re := by exact_mod_cast h₁
    have hsq : (rad j : ℝ)*(a.im:ℝ)^2 < (a.re:ℝ)^2 := by exact_mod_cast h₂
    rw [← hp, sq_lt_sq] at hsq
    linarith [neg_abs_le ((a.im:ℝ)*√(rad j : ℝ)), abs_of_pos hi]
  · have hi : (0:ℝ) ≤ a.im := by exact_mod_cast h₁
    have hsq : (a.re:ℝ)^2 < (rad j : ℝ)*(a.im:ℝ)^2 := by exact_mod_cast h₂
    rw [← hp, sq_lt_sq, abs_of_nonneg (mul_nonneg hi (Real.sqrt_nonneg _))] at hsq
    linarith [neg_abs_le (a.re:ℝ)]
  · exact add_pos_of_pos_of_nonneg (by exact_mod_cast h₁)
      (mul_nonneg (by exact_mod_cast h₂) (Real.sqrt_nonneg _))

private lemma failure_of_cert (j n : ℕ) (hn : 1 ≤ n) (h : positiveCert j (delta j n)) :
    win (rounds j n) (weak j) (strong j n) < win (rounds j n+1) (weak j) (strong j n) := by
  have hd := eval_pos h
  rw [eval_delta _ _ hn] at hd
  exact sub_pos.mp (pos_of_mul_pos_right hd (sq_nonneg _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem suggested_bound_counterexample :
    win 15 (weak 2) (strong 2 12) < win 16 (weak 2) (strong 2 12) := by
  apply failure_of_cert 2 12 (by decide)
  unfold delta raw winWeight mass
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

private lemma cutoff_lower_of_failure {j n N : ℕ} (h : ¬ success j n) (hc : IsCutoff j N) :
    n < N := by
  by_contra! hn
  exact h (hc.2.1 n hn)

theorem suggested_bound_false :
    ∀ N, IsCutoff 2 N → ¬ N < 3 * 2^2 := by
  intro N h
  have hf : ¬ success 2 12 := not_lt_of_gt suggested_bound_counterexample
  have := cutoff_lower_of_failure hf h
  omega

private lemma last_failure {j n : ℕ} (hn : 1 ≤ n) (h : positiveCert j (delta j n)) :
    ¬ success j n := not_lt_of_gt (failure_of_cert j n hn h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem small_cutoff_lower_bounds :
    (∀ N, IsCutoff 2 N → 16 ≤ N) ∧
    (∀ N, IsCutoff 3 N → 31 ≤ N) ∧
    (∀ N, IsCutoff 4 N → 48 ≤ N) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro N h
  · exact cutoff_lower_of_failure (last_failure (j:=2) (n:=15) (by decide) (by
      unfold delta raw winWeight mass
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel)) h
  · exact cutoff_lower_of_failure (last_failure (j:=3) (n:=30) (by decide) (by
      unfold delta raw winWeight mass
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel)) h
  · exact cutoff_lower_of_failure (last_failure (j:=4) (n:=47) (by decide) (by
      unfold delta raw winWeight mass
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel)) h

#print axioms suggested_bound_false
#print axioms small_cutoff_lower_bounds

section Transition
variable {R : Type*} [CommRing R]

private lemma mass_zero (n : ℕ) (h t : R) : mass n 0 h t = t^n := by simp [mass]

private lemma mass_out (n k : ℕ) (h t : R) (hk : n < k) : mass n k h t = 0 := by
  simp [mass, Nat.choose_eq_zero_of_lt hk]

private lemma mass_step (n k : ℕ) (h t : R) :
    mass (n+1) (k+1) h t = t*mass n (k+1) h t + h*mass n k h t := by
  by_cases hk : k < n
  · have he : n-k = n-(k+1)+1 := by omega
    simp only [mass, Nat.choose_succ_succ, Nat.add_sub_add_right, Nat.cast_add]
    rw [he, pow_succ h, pow_succ t]
    ring
  · rcases eq_or_lt_of_le (le_of_not_gt hk) with rfl | hkn
    · simp [mass, pow_succ]
      ring
    · rw [mass_out _ _ _ _ (by omega), mass_out n (k+1) _ _ (by omega), mass_out n k _ _ hkn]
      ring

private lemma binomial_step_sum (n : ℕ) (h t : R) (F : ℕ → R) :
    ∑ k ∈ range (n+2), mass (n+1) k h t * F k =
      ∑ k ∈ range (n+1), mass n k h t * (t*F k + h*F (k+1)) := by
  have ht (k : ℕ) : mass (n+1) (k+1) h t * F (k+1) =
      t * (mass n (k+1) h t * F (k+1)) + h * (mass n k h t * F (k+1)) := by
    rw [mass_step]; ring
  rw [sum_range_succ', mass_zero]
  simp only [ht, sum_add_distrib, ← mul_sum]
  simp only [mul_add, sum_add_distrib]
  have h₁ : ∑ k ∈ range (n+1), mass n k h t * (t * F k) =
      t * ∑ k ∈ range (n+1), mass n k h t * F k := by
    rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  have h₂ : ∑ k ∈ range (n+1), mass n k h t * (h * F (k+1)) =
      h * ∑ k ∈ range (n+1), mass n k h t * F (k+1) := by
    rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  rw [h₁, h₂]
  have hf := sum_range_succ' (fun k => mass n k h t * F k) (n+1)
  rw [sum_range_succ, mass_out _ _ _ _ (Nat.lt_succ_self _), zero_mul, add_zero] at hf
  rw [hf, mass_zero, pow_succ]
  ring

private def below (n i : ℕ) (p : R) := ∑ k ∈ range i, mass n k p (1-p)
private def prev (n : ℕ) (p : R) : ℕ → R
  | 0 => 0
  | k+1 => mass n k p (1-p)

private lemma below_step (n i : ℕ) (p : R) :
    below (n+1) i p = below n i p - p * prev n p i := by
  induction i with
  | zero => simp [below, prev]
  | succ i ih =>
    simp only [below, sum_range_succ] at ih ⊢
    rw [ih]
    cases i with
    | zero => simp [prev, mass_zero, pow_succ]; ring
    | succ i => rw [mass_step]; simp only [prev]; ring

/-- Only a tie won in the last toss, or a one-point lead lost in that toss, can change a win. -/
theorem one_step (n : ℕ) (q p : ℝ) :
    win (n+1) q p - win n q p =
      q*(1-p) * (∑ k ∈ range (n+1), mass n k q (1-q) * mass n k p (1-p)) -
      (1-q)*p * (∑ k ∈ range (n+1), mass n k q (1-q) * prev n p k) := by
  change (∑ k ∈ range (n+2), mass (n+1) k q (1-q) * below (n+1) k p) -
    (∑ k ∈ range (n+1), mass n k q (1-q) * below n k p) = _
  rw [binomial_step_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  simp only [below_step, prev]
  simp only [below, sum_range_succ]
  ring

end Transition
#print axioms one_step

open Real MeasureTheory
open scoped Interval

/-- Arcsine moments, after the smooth substitution x=1−cos θ. -/
noncomputable def moment (K : ℝ) (m i : ℕ) : ℝ :=
  ∫ x in 0..π, (1-cos x)^i * (1-K*(1-cos x))^m

private lemma moment_pos (K : ℝ) (h₀ : 0 ≤ K) (h₁ : K < 1/2) (m i : ℕ) :
    0 < moment K m i := by
  apply intervalIntegral.integral_pos Real.pi_pos (by fun_prop)
  · intro x _
    have h := mul_le_mul_of_nonneg_left (show 1-cos x ≤ 2 by linarith [neg_one_le_cos x]) h₀
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (cos_le_one _)) _) (pow_nonneg (by linarith) _)
  · refine ⟨π/2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [cos_pi_div_two, sub_zero, one_pow, mul_one, one_mul]
    exact pow_pos (by linarith) _

private lemma moment_lt_two (K : ℝ) (h₀ : 0 ≤ K) (h₁ : K < 1/2) (m i : ℕ) :
    moment K m (i+1) < 2*moment K m i := by
  unfold moment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      Real.pi_pos (by fun_prop) (by fun_prop)
  · intro x _
    have hx : 1-cos x ≤ 2 := by linarith [neg_one_le_cos x]
    have ha : 0 ≤ 1-K*(1-cos x) := by linarith [mul_le_mul_of_nonneg_left hx h₀]
    have hm := mul_le_mul_of_nonneg_right hx
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr (cos_le_one x)) i) (pow_nonneg ha m))
    rw [pow_succ]
    linarith
  · refine ⟨π/2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [cos_pi_div_two, sub_zero, one_pow, mul_one, one_mul]
    linarith [pow_pos (show 0 < 1-K by linarith) m]

/-- Integration by parts, including the boundary terms for i=0 and m=0. -/
theorem moment_recurrence (K : ℝ) (m i : ℕ) :
    (2*i+1 : ℝ)*moment K m i -
      ((i:ℝ)+1+(2*m+2*i+3)*K)*moment K m (i+1) +
      ((m:ℝ)+i+2)*K*moment K m (i+2) = 0 := by
  let g (s : ℕ) (x : ℝ) := (1-cos x)^s * (1-K*(1-cos x))^m
  let f (x : ℝ) := sin x * (1-cos x)^i * (1-K*(1-cos x))^(m+1)
  let f' (x : ℝ) := (2*i+1 : ℝ)*g i x -
      ((i:ℝ)+1+(2*m+2*i+3)*K)*g (i+1) x + ((m:ℝ)+i+2)*K*g (i+2) x
  have hd (x : ℝ) : HasDerivAt f (f' x) x := by
    have hy : HasDerivAt (fun z => 1-cos z) (sin x) x := by
      simpa using (hasDerivAt_cos x).const_sub 1
    have hz : HasDerivAt (fun z => 1-K*(1-cos z)) (-(K*sin x)) x := by
      simpa using (hy.const_mul K).const_sub 1
    have hh := ((hasDerivAt_sin x).mul (hy.pow i)).mul (hz.pow (m+1))
    apply hh.congr_deriv
    dsimp [f', g]
    cases i <;> simp only [Nat.cast_succ, Nat.cast_zero, pow_zero, Nat.succ_sub_one,
      zero_mul, zero_add, one_mul, mul_one, Nat.zero_sub, pow_succ] <;>
      ring_nf <;> rw [Real.sin_sq] <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ [[(0:ℝ),π]]) => hd x)
    (show IntervalIntegrable f' volume 0 π from
      (show Continuous f' by dsimp [f',g]; fun_prop).intervalIntegrable ..)
  dsimp [f', f] at hi
  simp only [sin_pi, sin_zero, zero_mul, sub_zero] at hi
  have hg (i : ℕ) : Continuous (g i) := by dsimp [g]; fun_prop
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub] at hi
  · simpa only [intervalIntegral.integral_const_mul, moment, g] using hi
  all_goals apply Continuous.intervalIntegrable; fun_prop

noncomputable def momentRatio (K : ℝ) (m i : ℕ) := moment K m (i+1) / moment K m i

def stepDen (K : ℝ) (m i : ℕ) (z : ℝ) :=
  (i:ℝ)+1+(2*m+2*i+3)*K-((m:ℝ)+i+2)*K*z

noncomputable def fractionStep (K : ℝ) (m i : ℕ) (z : ℝ) :=
  (2*i+1 : ℝ)/stepDen K m i z

private lemma den_lower {K z : ℝ} (m i : ℕ) (hK : 0 ≤ K) (hz : z ≤ 2) :
    (i:ℝ)+1-K ≤ stepDen K m i z := by
  unfold stepDen
  linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ ((m:ℝ)+i+2)*K by positivity)]

private lemma fraction_maps {K z : ℝ} (m i : ℕ) (hK : 0 < K) (hhalf : K < 1/2) (hz : z ≤ 2) :
    0 < fractionStep K m i z ∧ fractionStep K m i z < 2 := by
  have h := den_lower m i hK.le hz
  have hp : 0 < stepDen K m i z := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  exact ⟨div_pos (by positivity) hp, (div_lt_iff₀ hp).2 (by linarith)⟩

private lemma fraction_mono {K z w : ℝ} (m i : ℕ) (hK : 0 < K) (hhalf : K < 1/2)
    (hzw : z < w) (hw : w ≤ 2) : fractionStep K m i z < fractionStep K m i w := by
  have hp : 0 < stepDen K m i w := by
    linarith [den_lower m i hK.le hw, Nat.cast_nonneg (α:=ℝ) i]
  apply div_lt_div_of_pos_left (by positivity) hp
  unfold stepDen
  linarith [mul_lt_mul_of_pos_left hzw (show 0 < ((m:ℝ)+i+2)*K by positivity)]

private lemma ratio_step {K : ℝ} (hK : 0 < K) (hhalf : K < 1/2) (m i : ℕ) :
    momentRatio K m i = fractionStep K m i (momentRatio K m (i+1)) := by
  have ha := moment_pos K hK.le hhalf m i
  have hb := moment_pos K hK.le hhalf m (i+1)
  have hc := moment_lt_two K hK.le hhalf m (i+1)
  have hs : momentRatio K m (i+1) ≤ 2 := le_of_lt ((div_lt_iff₀ hb).2 hc)
  have hd : 0 < stepDen K m i (momentRatio K m (i+1)) := by
    linarith [den_lower m i hK.le hs, Nat.cast_nonneg (α:=ℝ) i]
  apply (eq_div_iff hd.ne').2
  unfold momentRatio stepDen
  field_simp [ha.ne', hb.ne']
  nlinarith [moment_recurrence K m i]

noncomputable def approximant (K : ℝ) (m : ℕ) (terminal : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => terminal
  | d+1, i => fractionStep K m i (approximant K m terminal d (i+1))

private lemma approx_le_two {K z : ℝ} (hK : 0 < K) (hhalf : K < 1/2) (hz : z ≤ 2)
    (m d i : ℕ) : approximant K m z d i ≤ 2 := by
  induction d generalizing i with
  | zero => exact hz
  | succ d ih => exact (fraction_maps m i hK hhalf (ih (i+1))).2.le

/-- The two rational continued fractions bound the true ratio at every finite depth. -/
theorem continued_fraction_bounds {K : ℝ} (hK : 0 < K) (hhalf : K < 1/2) (m d i : ℕ) :
    approximant K m 0 d i < momentRatio K m i ∧
    momentRatio K m i < approximant K m 2 d i := by
  induction d generalizing i with
  | zero =>
    have hp := moment_pos K hK.le hhalf m i
    exact ⟨div_pos (moment_pos K hK.le hhalf m (i+1)) hp,
      (div_lt_iff₀ hp).2 (moment_lt_two K hK.le hhalf m i)⟩
  | succ d ih =>
    rw [ratio_step hK hhalf m i]
    have hb := ih (i+1)
    have ht := approx_le_two hK hhalf (le_refl (2:ℝ)) m d (i+1)
    exact ⟨fraction_mono m i hK hhalf hb.1 (hb.2.le.trans ht),
      fraction_mono m i hK hhalf hb.2 ht⟩

#print axioms continued_fraction_bounds

private def joint (n : ℕ) (q p : ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (n+1), mass n i q (1-q) * ∑ k ∈ range (n+1), mass n k p (1-p) * f i k

private lemma joint_step (n : ℕ) (q p : ℝ) (f : ℕ → ℕ → ℝ) :
    joint (n+1) q p f = joint n q p (fun i k =>
      (1-q)*((1-p)*f i k+p*f i (k+1)) + q*((1-p)*f (i+1) k+p*f (i+1) (k+1))) := by
  unfold joint
  rw [binomial_step_sum]
  apply sum_congr rfl
  intro i _
  simp only [binomial_step_sum, mul_sum, mul_add, sum_add_distrib]
  ring_nf

private lemma joint_linear (n : ℕ) (q p a b c : ℝ) (f g h : ℕ → ℕ → ℝ) :
    joint n q p (fun i k => a*f i k + b*g i k + c*h i k) =
    a*joint n q p f + b*joint n q p g + c*joint n q p h := by
  simp only [joint, mul_sum, mul_add, sum_add_distrib, mul_left_comm]

private def level (d : ℤ) (i k : ℕ) : ℝ := if (i:ℤ)-k=d then 1 else 0
private def lead (n : ℕ) (q p : ℝ) (d : ℤ) := joint n q p (level d)
private def up (q p : ℝ) := q*(1-p)
private def down (q p : ℝ) := (1-q)*p
private def hold (q p : ℝ) := (1-q)*(1-p)+q*p

private lemma lead_step (n : ℕ) (q p : ℝ) (d : ℤ) :
    lead (n+1) q p d = hold q p * lead n q p d + up q p * lead n q p (d-1) +
        down q p * lead n q p (d+1) := by
  unfold lead
  rw [joint_step, ← joint_linear]
  congr 1
  funext i k
  have h₁ : level d (i+1) (k+1) = level d i k := by simp [level]
  have h₂ : level d (i+1) k = level (d-1) i k := by
    simp only [level, Nat.cast_add, Nat.cast_one]
    simp only [show ((i:ℤ)+1-k=d) ↔ (i:ℤ)-k=d-1 by omega]
  have h₃ : level d i (k+1) = level (d+1) i k := by
    simp only [level, Nat.cast_add, Nat.cast_one]
    simp only [show ((i:ℤ)-(k+1)=d) ↔ (i:ℤ)-k=d+1 by omega]
  rw [h₁, h₂, h₃]
  unfold up down hold
  ring

private lemma diagonal_leads (n : ℕ) (q p : ℝ) :
    lead n q p 0 = ∑ k ∈ range (n+1), mass n k q (1-q) * mass n k p (1-p) ∧
    lead n q p 1 = ∑ k ∈ range (n+1), mass n k q (1-q) * prev n p k := by
  constructor <;> unfold lead joint <;> apply sum_congr rfl <;> intro i hi <;> congr 1
  · have h (k : ℕ) : level 0 i k = if k=i then 1 else 0 := by
      simp only [level, show ((i:ℤ)-k=0) ↔ k=i by omega]
    simp [h, mul_ite, hi]
  · cases i with
    | zero =>
      have h (k : ℕ) : level 1 0 k = 0 := if_neg (by omega)
      simp [h, prev]
    | succ i =>
      have h (k : ℕ) : level 1 (i+1) k = if k=i then 1 else 0 := by
        simp only [level, Nat.cast_add, Nat.cast_one, show ((i:ℤ)+1-k=1) ↔ k=i by omega]
      have hi' : i ∈ range (n+1) := by have := mem_range.mp hi; exact mem_range.mpr (by omega)
      simp [h, mul_ite, hi', prev]

private noncomputable def spectrum (h a : ℝ) (n : ℕ) (d : ℤ) :=
  ∫ x in 0..π, cos ((d:ℝ)*x)*(h+2*a*cos x)^n

private lemma spectrum_zero (h a : ℝ) (d : ℤ) :
    spectrum h a 0 d = if d=0 then π else 0 := by
  unfold spectrum
  split_ifs with hd
  · simp [hd]
  · have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
    simp only [pow_zero, mul_one]
    have h₁ := intervalIntegral.integral_comp_mul_left
      (f:=cos) (a:=(0:ℝ)) (b:=π) (c:=(d:ℝ)) hd'
    simpa [integral_cos, sin_int_mul_pi] using h₁

private lemma spectrum_step (h a : ℝ) (n : ℕ) (d : ℤ) :
    spectrum h a (n+1) d = h*spectrum h a n d + a*spectrum h a n (d-1) +
        a*spectrum h a n (d+1) := by
  unfold spectrum
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add,
    ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro x _
    push_cast
    rw [sub_mul, add_mul, one_mul, cos_sub, cos_add, pow_succ]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Tilting the trinomial lead walk makes the two nonzero steps equiprobable.
Cosine orthogonality at n=0 and the three-term transition identify every Fourier mode. -/
private theorem lead_spectrum (q p r a : ℝ) (hr : 0 < r)
    (hu : up q p = a*r) (hd : down q p * r = a) (n : ℕ) (d : ℤ) :
    lead n q p d * π = r^d * spectrum (hold q p) a n d := by
  induction n generalizing d with
  | zero =>
    rw [spectrum_zero]
    by_cases ht : d=0
    · simp [ht, lead, joint, mass, level]
    · simp [ht, Ne.symm ht, lead, joint, mass, level]
  | succ n ih =>
    rw [lead_step, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, ih, ih, ih, spectrum_step,
      zpow_sub_one₀ hr.ne', zpow_add_one₀ hr.ne', hu]
    rw [← hd]
    field_simp [hr.ne']

private lemma spectrum_moments (h a : ℝ) (hc : 0 < h+2*a) (n : ℕ) :
    spectrum h a n 0 = (h+2*a)^n * moment (2*a/(h+2*a)) n 0 ∧
    spectrum h a n 1 = (h+2*a)^n * (moment (2*a/(h+2*a)) n 0 - moment (2*a/(h+2*a)) n 1) := by
  have hf (x : ℝ) : h+2*a*cos x = (h+2*a) * (1-(2*a/(h+2*a))*(1-cos x)) := by
    field_simp [hc.ne']; ring
  constructor
  · unfold spectrum moment
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp [hf x, mul_pow]
  · unfold spectrum moment
    rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul]
    · apply intervalIntegral.integral_congr
      intro x _
      simp only [Int.cast_one, one_mul, pow_zero, pow_one, hf x, mul_pow]
      ring
    all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Exact sign equivalence between the independent-binomial game and its moment ratio.
The hypotheses specify r²=U/D, a=Dr and K=2a/(H+2a), where U,D,H are the three step probabilities. -/
theorem win_decreases_iff (n : ℕ) (q p r a K : ℝ) (hr : 0 < r) (ha : 0 < a)
    (hu : q*(1-p)=a*r) (hd : ((1-q)*p)*r=a)
    (hc : 0 < (1-q)*(1-p)+q*p+2*a) (hK : K=2*a/((1-q)*(1-p)+q*p+2*a))
    (h₀ : 0 < K) (hhalf : K < 1/2) :
    win (n+1) q p < win n q p ↔ momentRatio K n 0 < 1-r := by
  have hs := spectrum_moments (hold q p) a hc n
  change K=2*a/(hold q p+2*a) at hK
  rw [← hK] at hs
  have ht := lead_spectrum q p r a hr hu hd n 0
  have hl := lead_spectrum q p r a hr hu hd n 1
  rw [hs.1, zpow_zero, one_mul] at ht
  rw [hs.2, zpow_one] at hl
  obtain ⟨he, hf⟩ := diagonal_leads n q p
  have hwin := one_step n q p
  rw [← he, ← hf] at hwin
  have hsign : (win (n+1) q p-win n q p)*π =
      a*(hold q p+2*a)^n * (moment K n 1 - (1-r)*moment K n 0) := by
    rw [hwin, sub_mul, mul_assoc (q*(1-p)), mul_assoc ((1-q)*p), ht, hl, hu]
    linear_combination (norm := ring) -((hold q p+2*a)^n *
      (moment K n 0-moment K n 1)) * hd
  have hp : 0 < a*(hold q p+2*a)^n := mul_pos ha (pow_pos hc _)
  have hm := moment_pos K h₀.le hhalf n 0
  rw [← sub_neg, ← mul_lt_mul_iff_left₀ Real.pi_pos, zero_mul, hsign,
    ← mul_zero (a*(hold q p+2*a)^n), mul_lt_mul_iff_right₀ hp, sub_neg, momentRatio, div_lt_iff₀ hm]

#print axioms win_decreases_iff

namespace Certificate

/-- Dense coefficient lists keep the polynomial sign certificates kernel-computable. -/
def plus {A : Type*} [Add A] : List A → List A → List A
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+y)::plus xs ys

def times {A : Type*} [CommRing A] : List A → List A → List A
  | [], _ => []
  | x::xs, ys => plus (ys.map (x*·)) (0::times xs ys)

def value {A : Type*} [CommRing A] (f : A →+* ℝ) (z : ℝ) : List A → ℝ
  | [] => 0
  | x::xs => f x+z*value f z xs

variable {A : Type*} [CommRing A]

private lemma value_plus (f : A →+* ℝ) (z : ℝ) (P Q : List A) :
    value f z (plus P Q) = value f z P + value f z Q := by
  induction P generalizing Q with
  | nil => simp [value,plus]
  | cons x xs ih =>
    cases Q with
    | nil => simp [value,plus]
    | cons y ys => simp only [plus,value,map_add,ih]; ring

private lemma value_scale (f : A →+* ℝ) (z : ℝ) (x : A) (P : List A) :
    value f z (P.map (x*·)) = f x * value f z P := by
  induction P with
  | nil => simp [value]
  | cons p ps ih => simp only [List.map_cons,value,map_mul,ih]; ring

private lemma value_times (f : A →+* ℝ) (z : ℝ) (P Q : List A) :
    value f z (times P Q) = value f z P * value f z Q := by
  induction P with
  | nil => simp [times,value]
  | cons p ps ih => simp only [times,value_plus,value_scale,value,map_zero,zero_add,ih]; ring

def pq (V B C : List A) (e : A) : ℕ → ℕ → List A × List A
  | 0, _ => ([e], [1])
  | d+1, i =>
    let (p,q) := pq V B C e d (i+1)
    let l := plus (V.map (((i+1:ℕ):A)*·)) (plus (C.map (2*·)) (B.map (((2*i+3:ℕ):A)*·)))
    let r := plus C (B.map (((i+2:ℕ):A)*·))
    ((times V q).map (((2*i+1:ℕ):A)*·), plus (times l q) ((times r p).map ((-1)*·)))

private theorem pq_evaluates (f : A →+* ℝ) (z K : ℝ) (m : ℕ) (V B C : List A) (e : A)
    (hE : f e ≤ 2) (hK : 0 < K) (hhalf : K < 1/2) (hV : 0 < value f z V)
    (hB : value f z B = K*value f z V) (hC : value f z C = (m:ℝ)*K*value f z V)
    (d i : ℕ) :
    0 < value f z (pq V B C e d i).2 ∧
    value f z (pq V B C e d i).1 =
      value f z (pq V B C e d i).2 * approximant K m (f e) d i := by
  induction d generalizing i with
  | zero => simp [pq, value, approximant]
  | succ d ih =>
    let T := pq V B C e d (i+1)
    have ht := ih (i+1)
    change 0 < value f z T.2 ∧ value f z T.1 = value f z T.2 * _ at ht
    let u := approximant K m (f e) d (i+1)
    have hu : u ≤ 2 := approx_le_two hK hhalf hE _ _ _
    have hd : 0 < stepDen K m i u := by linarith [den_lower m i hK.le hu, Nat.cast_nonneg (α:=ℝ) i]
    have hF : value f z (pq V B C e (d+1) i).2 = value f z V * value f z T.2 * stepDen K m i u := by
      unfold T u
      simp only [pq, value_plus, value_times, value_scale, map_natCast, map_ofNat, map_neg, map_one, hB, hC]
      rw [show value f z (pq V B C e d (i+1)).1 = _ from ht.2]
      unfold stepDen
      push_cast
      ring
    rw [hF]
    refine ⟨mul_pos (mul_pos hV ht.1) hd, ?_⟩
    simp only [pq, value_scale, value_times, map_natCast, approximant]
    change _ = _ * fractionStep K m i u
    unfold fractionStep
    push_cast
    field_simp [hd.ne']
    ring

private def firstN : List (Zsqrtd (rad 1)) := [2,1]
private def firstH : List (Zsqrtd (rad 1)) := [5,1]
private def firstY : Zsqrtd (rad 1) := ⟨3,-2⟩
private def diff (a b : List A) := plus a (b.map ((-1)*·))
private def firstV :=
  let s := plus firstN (firstH.map (firstY*·))
  times (times s s) (diff (times firstH firstH) (times firstN firstN))
private def firstB :=
  (times (times firstN firstH) (diff (times firstH firstH) (times firstN firstN))).map ((2*firstY)*·)
private def firstC :=
  times (times firstN firstH)
    (plus (times firstN firstN) ((times firstH firstH).map ((2*firstY+firstY^2)*·)))
private def firstTest :=
  let pair := pq firstV firstB firstC 2 24 0
  diff (times (diff firstH firstN) pair.2) (times firstH pair.1)

private def allGood {j : ℕ} (P : List (Zsqrtd (rad j))) : Bool :=
  P.all (fun a => decide (a=0 ∨ positiveCert j a)) &&
  P.any (fun a => decide (positiveCert j a))

private lemma allGood_pos {j : ℕ} (P : List (Zsqrtd (rad j))) (hp : allGood P = true)
    {z : ℝ} (hz : 0 < z) : 0 < value (eval j) z P := by
  have hgood : ∀ a ∈ P, 0 ≤ eval j a := by
    have h := (Bool.and_eq_true_iff.mp hp).1
    intro a ha
    have hw := List.all_eq_true.mp h a ha
    rcases of_decide_eq_true hw with rfl | hpos
    · simp
    · exact (eval_pos hpos).le
  have hex : ∃ a ∈ P, 0 < eval j a := by
    obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hp).2
    exact ⟨a, ha, eval_pos (of_decide_eq_true hh)⟩
  clear hp
  have haux (Q : List (Zsqrtd (rad j))) (hh : ∀ a ∈ Q, 0 ≤ eval j a) :
      0 ≤ value (eval j) z Q := by
    induction Q with
    | nil => simp [value]
    | cons a q ih => exact add_nonneg (hh a (by simp)) (mul_nonneg hz.le (ih (by grind)))
  induction P with
  | nil => simp at hex
  | cons a q ih =>
    obtain ⟨b,hb,hs⟩ := hex
    rcases List.mem_cons.mp hb with rfl | hq
    · exact add_pos_of_pos_of_nonneg hs (mul_nonneg hz.le (haux q (by grind)))
    · exact add_pos_of_nonneg_of_pos (hgood _ (by simp)) (mul_pos hz (ih (by grind) ⟨b,hq,hs⟩))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem firstTest_verified : allGood firstTest = true := by decide +kernel

private theorem first_fraction (m : ℕ) (K z r y : ℝ) (hz : 0 < z) (hr : 0 < r) (hr' : r < 1)
    (hy : 0 < y) (hY : eval 1 firstY = y) (hK : 0 < K) (hhalf : K < 1/2)
    (hN : 2+z = r*(5+z)) (hk : K*(r+y)^2 = 2*y*r)
    (hm : 2*(m:ℝ)*y*(1-r^2) = r^2 + 2*y + y^2) :
    momentRatio K m 0 < 1-r := by
  let H := 5+z
  have hH : 0 < H := by dsimp [H]; linarith
  have nval : value (eval 1) z firstN = r*H := by simpa [firstN,value,H,map_ofNat] using hN
  have hval : value (eval 1) z firstH = H := by simp [firstH,value,H,map_ofNat]
  have hv : value (eval 1) z firstV = (r+y)^2*(1-r^2)*H^4 := by
    simp only [firstV,diff,value_times,value_plus,value_scale,map_neg,map_one,nval,hval,hY]; ring
  have vb : value (eval 1) z firstB = K*value (eval 1) z firstV := by
    simp only [firstB,diff,value_times,value_plus,value_scale,map_mul,map_ofNat,map_neg,map_one,nval,hval,hY,hv]
    linear_combination (norm := ring) -(1-r^2)*H^4*hk
  have vc : value (eval 1) z firstC = (m:ℝ)*K*value (eval 1) z firstV := by
    simp only [firstC,value_times,value_plus,value_scale,map_add,map_mul,map_ofNat,map_pow,nval,hval,hY,hv]
    linear_combination (norm := ring) -(m:ℝ)*(1-r^2)*H^4*hk - r*H^4*hm
  have hvpos : 0 < value (eval 1) z firstV := by
    rw [hv]
    have : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]
    positivity
  have hpair := pq_evaluates (eval 1) z K m firstV firstB firstC 2 (by rw [map_ofNat])
    hK hhalf hvpos vb vc 24 0
  let pair := pq firstV firstB firstC 2 24 0
  change 0 < value (eval 1) z pair.2 ∧ value (eval 1) z pair.1 =
    value (eval 1) z pair.2 * approximant K m ((eval 1) 2) 24 0 at hpair
  obtain ⟨hq,hp⟩ := hpair
  rw [map_ofNat] at hp
  have hs := allGood_pos firstTest firstTest_verified hz
  change 0 < value (eval 1) z (diff (times (diff firstH firstN) pair.2) (times firstH pair.1)) at hs
  simp only [diff,value_plus,value_times,value_scale,map_neg,map_one,hval,nval,hp] at hs
  apply (continued_fraction_bounds hK hhalf m 24 0).2.trans
  have hw : 0 < H*value (eval 1) z pair.2 * (1-r-approximant K m 2 24 0) := by linarith only [hs]
  linarith [pos_of_mul_pos_right hw (mul_pos hH hq).le]

end Certificate

private theorem first_game (n : ℕ) (hn : 1 ≤ n) : success 1 n := by
  let q := weak 1
  let p := strong 1 n
  let m := rounds 1 n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : m = n+1 := by dsimp [m,rounds]
  have hw : q = (1-√(1/2))/2 := by norm_num [q,weak]
  have hrt := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  have hq : 1/7 < q ∧ q < 1/6 := by
    rw [hw]
    constructor <;> nlinarith [Real.sqrt_nonneg (1/2:ℝ)]
  have hp : p = q+1/(2*(n:ℝ)+1) := by
    dsimp [p,strong,q]
    congr 2
    push_cast
    ring
  have hdpos : 0 < 2*(n:ℝ)+1 := by positivity
  have hδ : (p-q)*(2*(n:ℝ)+1)=1 := by rw [hp]; field_simp [hdpos.ne']; ring
  have hpq : q < p := by rw [hp]; linarith [one_div_pos.mpr hdpos]
  have hp' : p < 1/2 := by
    have hsmall : 1/(2*(n:ℝ)+1) ≤ 1/3 := by apply (div_le_div_iff₀ hdpos (by norm_num)).2; linarith
    linarith [hq.2]
  let y := q/(1-q)
  have hy : 0 < y := div_pos (by linarith [hq.1]) (by linarith [hq.2])
  have hy' : y < 1/5 := (div_lt_iff₀ (by linarith [hq.2])).2 (by linarith [hq.2])
  have hyq : y*(1-q)=q := div_mul_cancel₀ _ (by linarith [hq.2])
  have hY : eval 1 Certificate.firstY = y := by
    rw [eval_eq]
    norm_num [Certificate.firstY,rad]
    change (3:ℝ) + -(2*√2) = q/(1-q)
    apply (eq_div_iff (by linarith [hq.2])).2
    rw [hw]
    have ht : √(1/2:ℝ) = √2/2 := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    rw [ht]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  let D := (1-q)*p
  let U := q*(1-p)
  have hd : 0 < D := mul_pos (by linarith [hq.2]) (by linarith [hq.1])
  have hu : 0 < U := mul_pos (by linarith [hq.1]) (by linarith)
  let r := √(U/D)
  have hr : 0 < r := sqrt_pos.mpr (div_pos hu hd)
  have hrs : r^2*D=U := by dsimp [r]; rw [sq_sqrt (div_pos hu hd).le, div_mul_cancel₀ _ hd.ne']
  have hr' : r < 1 := by
    have hh : U < D := by dsimp [U,D]; linarith
    have hb : r^2 < 1 := by rw [show r^2=U/D from sq_sqrt (div_pos hu hd).le]; exact (div_lt_one hd).2 hh
    nlinarith
  have hrmin : 2/5 < r := by
    have hl : 4/25*D < U := by
      dsimp [D,U]
      nlinarith [mul_pos (show 0 < q-1/7 by linarith [hq.1]) (show 0 < 1-p by linarith),
        mul_pos (show 0 < 1/2-p by linarith) (show 0 < 1-q by linarith [hq.2])]
    have hs : 4/25 < r^2 := (mul_lt_mul_iff_left₀ hd).mp (hrs.symm ▸ hl)
    nlinarith
  let a := D*r
  have ha : 0 < a := mul_pos hd hr
  have hur : U=a*r := by dsimp [a]; linarith only [hrs]
  have hqform : q = y/(1+y) := (eq_div_iff (by positivity)).2 (by linarith only [hyq])
  have hpform : p = y/(r^2+y) := by
    apply (eq_div_iff (by positivity)).2
    have hs := hrs
    dsimp [D,U] at hs
    apply (mul_right_inj' (show 1-q ≠ 0 by linarith [hq.2])).mp
    linear_combination (norm:=ring) hs + (p-1)*hyq
  have hmass : 2*(m:ℝ)*y*(1-r^2) = r^2+2*y+y^2 := by
    rw [hm, Nat.cast_add, Nat.cast_one]
    rw [hpform,hqform] at hδ
    field_simp [show 1+y ≠ 0 by positivity, show r^2+y ≠ 0 by positivity] at hδ
    linarith only [hδ]
  let K := 2*y*r/(r+y)^2
  have hk : K*(r+y)^2=2*y*r := div_mul_cancel₀ _ (by positivity)
  have hK : 0 < K := by dsimp [K]; positivity
  have hhalf : K < 1/2 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [sq_pos_of_pos (show 0 < r-y by linarith)]
  have hc : 0 < (1-q)*(1-p)+q*p+2*a := by
    have h₁ : 0 < (1-q)*(1-p) := mul_pos (by linarith [hq.2]) (by linarith)
    have h₂ : 0 < q*p := mul_pos (by linarith [hq.1]) (by linarith [hq.1])
    linarith
  have hKform : K=2*a/((1-q)*(1-p)+q*p+2*a) := by
    apply (eq_div_iff hc.ne').2
    dsimp [a,D]
    rw [hqform,hpform]
    field_simp [show 1+y ≠ 0 by positivity, show r^2+y ≠ 0 by positivity]
    linear_combination (norm:=ring) hk
  apply (win_decreases_iff m q p r a K hr ha hur rfl hc hKform hK hhalf).2
  let z := (5*r-2)/(1-r)
  have hz : 0 < z := div_pos (by linarith) (by linarith)
  have hnz : 2+z = r*(5+z) := by dsimp [z]; field_simp [show 1-r ≠ 0 by linarith]; ring
  exact Certificate.first_fraction m K z r y hz hr hr' hy hY hK hhalf hnz hk hmass

/-- The open question following Corollary 9.15 in the journal version. -/
theorem first_cutoff : IsCutoff 1 1 :=
  ⟨le_rfl, first_game, fun _k hk hlt => False.elim ((not_lt_of_ge hk) hlt)⟩

#print axioms first_cutoff

end BinomialComparisonCutoff
