import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! # Approximating real ratios by integers periodic in every modulus

For a new index n, the greatest factorial P≤n provides both a modulus for rounding
and an earlier reference position n mod P. Thus modulus k has period k! from index zero.
-/
noncomputable section
namespace JointRatios
open Filter
open scoped Topology

def stage (n : ℕ) := Nat.findGreatest (fun j => j.factorial ≤ n) n
def period (n : ℕ) := (stage n).factorial
private theorem period_pos (n : ℕ) : 0 < period n := Nat.factorial_pos _
private theorem period_le {n : ℕ} (hn : 0 < n) : period n ≤ n :=
  Nat.findGreatest_spec (P:=fun j => j.factorial ≤ n) (m:=0) (by omega) (by simpa only [Nat.factorial_zero] using (show 1 ≤ n by omega))
private theorem factorial_dvd_period {n k : ℕ} (hn : k.factorial ≤ n) : k.factorial ∣ period n :=
  Nat.factorial_dvd_factorial (Nat.le_findGreatest (k.self_le_factorial.trans hn) hn)

private def roundUp (p residue : ℕ) (t : ℝ) : ℕ := p*(⌈t⌉₊/p+1) + residue%p

private theorem roundUp_mod (p residue : ℕ) (t : ℝ) : roundUp p residue t % p = residue % p := by
  simp [roundUp]

private theorem roundUp_bounds {p : ℕ} (hp : 0 < p) (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ roundUp p r t ∧ (roundUp p r t : ℝ) ≤ t+2*p+1 := by
  have hdiv := Nat.mod_add_div ⌈t⌉₊ p
  have hrem := Nat.mod_lt ⌈t⌉₊ hp
  have hr := Nat.mod_lt r hp
  have lo : ⌈t⌉₊ ≤ roundUp p r t := by dsimp [roundUp]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hi : roundUp p r t ≤ ⌈t⌉₊ + 2*p := by dsimp [roundUp]; rw [Nat.mul_add,Nat.mul_one]; omega
  have loR : (⌈t⌉₊ : ℝ) ≤ roundUp p r t := by exact_mod_cast lo
  have hiR : (roundUp p r t : ℝ) ≤ (⌈t⌉₊ : ℝ)+2*p := by exact_mod_cast hi
  exact ⟨(Nat.le_ceil t).trans loR,by linarith [Nat.ceil_lt_add_one ht]⟩

def lift (r : ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | n+1 => roundUp (period (n+1)) (lift r ((n+1)%period (n+1))) (r n * lift r n)
termination_by n => n
decreasing_by
  all_goals first | omega | exact (Nat.mod_lt _ (period_pos _)).trans_le (period_le (by omega))

theorem lift_residue (r : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    lift r n % k = lift r (n % k.factorial) % k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < k.factorial
    · rw [Nat.mod_eq_of_lt hlt]
    · have hkd := factorial_dvd_period (Nat.le_of_not_gt hlt)
      have hn := (Nat.factorial_pos k).trans_le (Nat.le_of_not_gt hlt)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hmod : Nat.ModEq (period (j+1)) (lift r (j+1)) (lift r ((j+1)%period (j+1))) := by
        change lift r (j+1) % _ = _
        rw [lift]; exact roundUp_mod .. 
      have heq := hmod.of_dvd ((Nat.dvd_factorial hk le_rfl).trans hkd)
      apply heq.trans
      change lift r ((j+1)%period (j+1)) % k = _
      rw [ih _ ((Nat.mod_lt _ (period_pos _)).trans_le (period_le hn)),Nat.mod_mod_of_dvd _ hkd]

theorem lift_periodic (r : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    Function.Periodic (fun n => lift r n % k) k.factorial := by
  intro n
  change lift r (n+k.factorial) % k = lift r n % k
  rw [lift_residue r hk (n+k.factorial),Nat.add_mod_right]
  exact (lift_residue r hk n).symm

theorem lift_growth (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n) (n : ℕ) : 2^n ≤ lift r n := by
  induction n with
  | zero => simp [lift]
  | succ n ih =>
    have non : 0 ≤ r n * lift r n := mul_nonneg (by linarith [hr n]) (Nat.cast_nonneg _)
    have h := (roundUp_bounds (period_pos (n+1)) (lift r ((n+1)%period (n+1))) non).1
    have hm := mul_le_mul_of_nonneg_right (hr n) (Nat.cast_nonneg (α:=ℝ) (lift r n))
    rw [lift]; norm_cast at hm ⊢
    have hh : 2*lift r n ≤ roundUp (period (n+1)) (lift r ((n+1)%period (n+1))) (r n*lift r n) := by
      exact_mod_cast hm.trans h
    rw [pow_succ]; omega

def ratio (x : ℕ → ℕ) (n : ℕ) : ℝ := x (n+1) / (x n : ℝ)

theorem lift_ratio_bounds (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n) (n : ℕ) :
    0 ≤ ratio (lift r) n - r n ∧
    ratio (lift r) n - r n ≤ (2*(n:ℝ)+3)/2^n := by
  have hg : (2:ℝ)^n ≤ lift r n := by exact_mod_cast lift_growth r hr n
  have hx := (by positivity : 0 < (2:ℝ)^n).trans_le hg
  have hb := roundUp_bounds (period_pos (n+1)) (lift r ((n+1)%period (n+1)))
    (mul_nonneg (by linarith [hr n] : 0 ≤ r n) hx.le)
  have hper : (period (n+1):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast period_le (by omega : 0 < n+1)
  unfold ratio; rw [lift]
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hx).2 hb.1)
  · apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(n:ℝ)+3) (by positivity) hg)
    apply sub_le_iff_le_add.mpr
    rw [div_add' _ _ _ hx.ne', div_le_div_iff_of_pos_right hx]
    linarith [hb.2]

theorem lift_approximates (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n) :
    Tendsto (fun n => ratio (lift r) n - r n) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (lift_ratio_bounds r hr n).1) (fun n => (lift_ratio_bounds r hr n).2)
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r:=2) (by norm_num)
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r:=2) (by norm_num)
  convert! (h1.const_mul 2).add (h0.const_mul 3) using 1
  · ext n; simp [add_div]; ring
  · norm_num
end JointRatios
