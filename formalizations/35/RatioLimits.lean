import UniformStep

noncomputable section
namespace JointRatios
open Filter Finset
open scoped Topology BigOperators Classical

def avg (f : ℕ → ℝ) (n : ℕ) := (∑ j ∈ range n, f j) / n

theorem avg_sub (f g : ℕ → ℝ) (n : ℕ) : avg (fun j => f j-g j) n = avg f n - avg g n := by
  simp [avg,sum_sub_distrib,sub_div]

theorem avg_mul_const (f : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    avg (fun j => f j*a) n = avg f n * a := by simp [avg, ← Finset.sum_mul]; ring

theorem avg_add (f g : ℕ → ℝ) (n : ℕ) : avg (fun j => f j+g j) n = avg f n+avg g n := by
  simp [avg,sum_add_distrib,add_div]

theorem avg_const_limit (a : ℝ) : Tendsto (avg (fun _ => a)) atTop (𝓝 a) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
  simp [avg,h]

private theorem shift_limit (f : ℕ → ℝ) (hb : ∀ n, |f n| ≤ 1) :
    Tendsto (fun n => avg (fun j => f (j+1)) n - avg f n) atTop (𝓝 0) := by
  have hid (n) : (∑ j ∈ range n, f (j+1)) - ∑ j ∈ range n, f j = f n-f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,sum_range_succ (f:=f)]; linarith
  refine squeeze_zero_norm (a:= fun n : ℕ => 2*(n:ℝ)⁻¹) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs,avg,avg,← sub_div,hid,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (abs_sub _ _).trans (by linarith [hb n,hb 0])
  · simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 2

/-- Anchored rational rectangles. Real endpoints will follow by monotonicity. -/
def rationalBoxes (u v : ℕ → ℝ) : Prop := ∀ a b : Cut,
  Tendsto (avg (fun j => hit (threshold a) (u j)*hit (threshold b) (v j))) atTop
    (𝓝 (threshold a*threshold b))

theorem real_ratio_model : ∃ r : ℕ → ℝ, (∀ n, 2 ≤ r n ∧ r n ≤ 4) ∧
    rationalBoxes r (fun j => r j*r (j+1)) := by
  obtain ⟨r,hr⟩ := exists_balanced_ratios
  refine ⟨fun n => (r n).1,fun n => (r n).2,?_⟩
  have hmar (a : Cut) : Tendsto (avg (fun j => hit (threshold a) (r j))) atTop (𝓝 (threshold a)) := by
    have h := (hr (.inl a)).add (avg_const_limit (threshold a))
    simp only [zero_add] at h
    have hshift : Tendsto (avg (fun j => hit (threshold a) (r (j+1)))) atTop (𝓝 (threshold a)) := by
      apply h.congr'
      filter_upwards with n
      change avg (fun j => hit (threshold a) (r (j+1))-threshold a) n + _ = _
      rw [avg_sub]; ring
    have hc := hshift.sub (shift_limit (fun j => hit (threshold a) (r j))
      (fun j => by rw [abs_of_nonneg (hit_bounds _ _).1]; exact (hit_bounds _ _).2))
    simp only [sub_zero] at hc
    exact hc.congr' (Eventually.of_forall fun n => by ring)
  intro a b
  have h := (hr (.inr (a,b))).add ((hmar a).mul_const (threshold b))
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards with n
  change avg (fun j => hit (threshold a) (r j)*(hit (threshold b) ((r j).1*(r (j+1)).1)-threshold b)) n +
    avg (fun j => hit (threshold a) (r j)) n*threshold b = _
  simp only [mul_sub]
  rw [avg_sub,avg_mul_const]; ring

end JointRatios
