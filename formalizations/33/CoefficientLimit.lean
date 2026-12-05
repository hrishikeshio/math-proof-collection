import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Extracting moving coefficients from convergence of their generating functions -/
noncomputable section
namespace CayleyOverlap
open Filter
open scoped Topology BigOperators

private def tail (e : ℕ → ℕ → ℝ) (n k : ℕ) (z : ℝ) : ℝ := ∑' j, e n (j+k)*z^j

private theorem tail_summable (e : ℕ → ℕ → ℝ) (he : ∀ n j, |e n j| ≤ 1)
    (n k : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1/2) :
    Summable (fun j => e n (j+k)*z^j) := by
  apply (summable_geometric_of_lt_one hz.le (by linarith : z < 1)).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.le _)]
  exact mul_le_of_le_one_left (pow_nonneg hz.le _) (he n _)

private theorem abs_tail_le (e : ℕ → ℕ → ℝ) (he : ∀ n j, |e n j| ≤ 1)
    (n k : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1/2) :
    |tail e n k z| ≤ 2 := by
  have hs := tail_summable e he n k hz hz1
  have hzs := summable_geometric_of_lt_one hz.le (by linarith : z < 1)
  have h := norm_tsum_le_tsum_norm hs.norm
  rw [Real.norm_eq_abs] at h
  apply h.trans
  calc
    _ ≤ ∑' j : ℕ, z^j := by
      apply hs.norm.tsum_le_tsum _ hzs
      intro j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.le _)]
      exact mul_le_of_le_one_left (pow_nonneg hz.le _) (he n _)
    _ ≤ 2 := by rw [tsum_geometric_of_lt_one hz.le (by linarith : z < 1)]; apply (inv_le_comm₀ (by linarith) (by norm_num)).mpr; norm_num; linarith

private theorem tail_eq (e : ℕ → ℕ → ℝ) (he : ∀ n j, |e n j| ≤ 1)
    (n k : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1/2) :
    tail e n k z = e n k + z * tail e n (k+1) z := by
  unfold tail
  rw [(tail_summable e he n k hz hz1).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [zero_add,pow_zero,mul_one]
  congr 1
  apply tsum_congr; intro j
  rw [show j+1+k=j+(k+1) by omega,pow_succ]; ring

/-- For bounded coefficient differences, convergence at every sufficiently small real argument
implies convergence of every coefficient, even when both generating functions depend on n. -/
theorem coefficients_of_pgf (e : ℕ → ℕ → ℝ) (he : ∀ n j, |e n j| ≤ 1)
    (h : ∀ z : ℝ, 0 < z → z ≤ 1/2 →
      Tendsto (fun n => ∑' j, e n j*z^j) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => e n k) atTop (𝓝 0) := by
  have step (j : ℕ) (hj : ∀ z : ℝ, 0 < z → z ≤ 1/2 →
      Tendsto (fun n => tail e n j z) atTop (𝓝 0)) : Tendsto (fun n => e n j) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let z := min (1/2 : ℝ) (ε/8)
    have hz : 0 < z := lt_min (by norm_num) (by positivity)
    have hz1 : z ≤ 1/2 := min_le_left _ _
    have hzε : z ≤ ε/8 := min_le_right _ _
    filter_upwards [Metric.tendsto_nhds.mp (hj z hz hz1) (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    have hid := tail_eq e he n j hz hz1
    have hbound := abs_tail_le e he n (j+1) hz hz1
    have heq : e n j = tail e n j z - z * tail e n (j+1) z := by linarith
    rw [heq]
    calc
      _ ≤ |tail e n j z| + |z * tail e n (j+1) z| := abs_sub _ _
      _ < ε := by rw [abs_mul,abs_of_pos hz]; nlinarith [mul_le_mul_of_nonneg_left hbound hz.le]
  apply step
  induction k with
  | zero => simpa [tail] using h
  | succ k ih =>
    intro z hz hz1
    have hc := ((ih z hz hz1).sub (step k ih)).div_const z
    simp only [sub_zero,zero_div] at hc
    apply hc.congr'
    filter_upwards with n
    rw [tail_eq e he n k hz hz1]
    field_simp; ring
end CayleyOverlap
