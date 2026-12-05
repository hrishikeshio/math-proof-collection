import Mathlib

/-! Elementary coefficient estimates for Laudone's endpoint growth comparison.
The collar counts and first/last boundary encodings are combinatorial inputs.
Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Renewal
open scoped BigOperators
open Filter Topology

/-- Weighted words of total weight n over h(k) letters of each positive weight k. -/
def words (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ k ∈ Finset.range (n+1), h (k+1) * words h (n-k)
termination_by n => n
decreasing_by omega

variable (h : ℕ → ℕ)
@[simp] theorem words_zero : words h 0 = 1 := by rw [words]
theorem words_succ (n : ℕ) :
    words h (n+1) = ∑ k ∈ Finset.range (n+1), h (k+1)*words h (n-k) := by rw [words]

theorem words_super (m n : ℕ) : words h m * words h n ≤ words h (m+n) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [show m+1+n = (m+n)+1 by omega, words_succ h (m+n), words_succ h m, Finset.sum_mul]
      calc
        _ ≤ ∑ k ∈ Finset.range (m+1), h (k+1)*words h (m+n-k) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [Nat.mul_assoc,show m+n-k=m-k+n by omega]
          exact Nat.mul_le_mul_left _ (ih (m-k) (by omega))
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem words_pos (h₁ : 0 < h 1) (n : ℕ) : 0 < words h n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [words_succ]
    exact Finset.sum_pos' (by intros; omega) ⟨0,by simp,by simpa using Nat.mul_pos h₁ ih⟩

/-- A finite supercritical prefix gives a uniform exponential lower bound
without analytic continuation or a pole calculation. -/
theorem words_lower (h₁ : 0 < h 1) {B : ℝ} (hB : 1 ≤ B) (L : ℕ)
    (test : 1 ≤ ∑ k ∈ Finset.range L, (h (k+1) : ℝ) / B^(k+1)) (n : ℕ) :
    B^n ≤ B^L * words h n := by
  have hb : 0 < B := by linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ L
    · have hp : (1:ℝ) ≤ words h n := by exact_mod_cast words_pos h h₁ n
      exact (pow_le_pow_right₀ hB small).trans (le_mul_of_one_le_right (by positivity) hp)
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [words_succ, Nat.cast_sum, Finset.mul_sum]
      calc
        B^(m+1) ≤ B^(m+1) * (∑ k ∈ Finset.range L, (h (k+1):ℝ)/B^(k+1)) :=
          le_mul_of_one_le_right (by positivity) test
        _ = ∑ k ∈ Finset.range L, (h (k+1):ℝ) * B^(m-k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [show m+1=(m-k)+(k+1) by omega,pow_add]
          field_simp
        _ ≤ ∑ k ∈ Finset.range L, B^L * ((h (k+1)*words h (m-k):ℕ):ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          have hlow := ih (m-k) (by omega)
          push_cast
          calc _ ≤ (h (k+1):ℝ) * (B^L * words h (m-k)) := by gcongr
               _ = _ := by ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros; positivity)

/-- A fringe whose weights are summable after rescaling can increase a
supermultiplicative word count by at most one constant factor. -/
theorem convolution_bound {B K : ℝ} (hB : 0 < B) (hK : 0 ≤ K)
    (lg : ∀ n, B^n ≤ K * words h n) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (summ : Summable (fun k => g k / B^k)) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), g k * words h (n-k) ≤
      (K * ∑' k, g k / B^k) * words h n := by
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ((g k / B^k)*K) * words h n := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hs : (words h k:ℝ) * words h (n-k) ≤ words h n := by
        exact_mod_cast (show words h k * words h (n-k) ≤ words h n by
          simpa [Nat.add_sub_of_le (by omega : k ≤ n)] using words_super h k (n-k))
      have hp : B^k > 0 := pow_pos hB _
      have hn : 0 ≤ g k / B^k := div_nonneg (hg k) hp.le
      calc g k * (words h (n-k):ℝ) = (g k/B^k) * (B^k * words h (n-k)) := by field_simp
           _ ≤ (g k/B^k) * (K * words h k * words h (n-k)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (lg k) (by positivity)) hn
           _ = (g k/B^k) * K * ((words h k:ℝ) * words h (n-k)) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hn hK)
    _ = (K * ∑ k ∈ Finset.range (n+1), g k/B^k) * words h n := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ _ := by
      gcongr
      exact summ.sum_le_tsum _ (fun k _ => div_nonneg (hg k) (pow_nonneg hB.le _))

end CyclicEndpoints.Renewal

