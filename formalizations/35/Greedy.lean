import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Greedy centering of countably many bounded transition observables -/
noncomputable section
namespace JointRatios
open Filter Finset
open scoped Topology BigOperators

variable {S : Type*} (f : ℕ → S → S → ℝ)

private def w (i : ℕ) : ℝ := (1/2)^i

private theorem wsum (n : ℕ) : (∑ i ∈ range n, w i) = 2-2*w n := by
  induction n with
  | zero => simp [w]
  | succ n ih => rw [sum_range_succ,ih]; simp [w,pow_succ]; ring

/-- The one-step condition only tests finite lists of weights. -/
def Centerable : Prop := ∀ (r : S) (n : ℕ) (c : ℕ → ℝ),
  ∃ s : S, (∑ i ∈ range n, c i * f i r s) ≤ 0

private def states (start : S) (h : Centerable f) : ℕ → S × (ℕ → ℝ)
  | 0 => (start,fun _ => 0)
  | n+1 =>
    let old := states start h n
    let s := (h old.1 (n+1) (fun i => w i*old.2 i)).choose
    (s,fun i => if i≤n then old.2 i+f i old.1 s else 0)

private theorem acc_zero (start : S) (h : Centerable f) {n i : ℕ} (hi : n ≤ i) :
    (states f start h n).2 i = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [states,show ¬i≤n by omega]

private theorem energy (start : S) (h : Centerable f) (hb : ∀ i r s, |f i r s| ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, w i*((states f start h n).2 i)^2) ≤ 2*(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let old := states f start h n
    let s := (h old.1 (n+1) (fun i => w i*old.2 i)).choose
    have hz := (h old.1 (n+1) (fun i => w i*old.2 i)).choose_spec
    have hprev : (∑ i ∈ range (n+1), w i*(old.2 i)^2) ≤ 2*n := by
      rw [sum_range_succ]; simpa [old, acc_zero f start h (le_refl n)] using ih
    have he (i : ℕ) (hi : i ∈ range (n+1)) :
        w i*((states f start h (n+1)).2 i)^2 =
        w i*(old.2 i)^2 + 2*((w i*old.2 i)*f i old.1 s) + w i*(f i old.1 s)^2 := by
      have hi' : i≤n := by simpa using hi
      simp [states,old,s,hi']; ring
    have last : (∑ i ∈ range (n+1), w i*(f i old.1 s)^2) ≤ 2 := by
      apply le_trans (Finset.sum_le_sum (g:=w) ?_) ?_
      · intro i _
        have hw : 0 ≤ w i := by unfold w; positivity
        have hsq := mul_self_le_mul_self (abs_nonneg _) (hb i old.1 s)
        have hff : (f i old.1 s)^2 ≤ 1 := by simpa [← sq, sq_abs] using hsq
        exact mul_le_of_le_one_right hw hff
      · rw [wsum]; have : 0 ≤ w (n+1) := by unfold w; positivity
        linarith
    rw [sum_congr rfl he, sum_add_distrib,sum_add_distrib, ← Finset.mul_sum]
    change (∑ i ∈ range (n+1), w i*old.2 i*f i old.1 s) ≤ 0 at hz
    push_cast; linarith

private def total (r : ℕ → S) (i n : ℕ) : ℝ := ∑ j ∈ range n, f i (r j) (r (j+1))

theorem exists_centered_path (start : S) (h : Centerable f) (hb : ∀ i r s, |f i r s| ≤ 1) :
    ∃ r : ℕ → S, ∀ i, Tendsto (fun n => (∑ j ∈ range n, f i (r j) (r (j+1)))/(n:ℝ))
      atTop (𝓝 0) := by
  let r := fun n => (states f start h n).1
  let A := fun n => (states f start h n).2
  refine ⟨r, fun i => ?_⟩
  have hw : 0 < w i := by unfold w; positivity
  have ht : ∀ n, i≤n → total f r i n = A n i + total f r i i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [A,acc_zero f start h (le_refl i)]
    | succ n hn ih =>
      rw [show total f r i (n+1) = total f r i n + f i (r n) (r (n+1)) from sum_range_succ ..,ih]
      simp [A,r,states,hn]; ring
  have ha : Tendsto (fun n => A n i/(n:ℝ)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (2/(w i*ε^2))
    filter_upwards [eventually_ge_atTop (max (i+1) N)] with n hn
    have hi : i<n := by omega
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hnum := le_trans (Finset.single_le_sum (f:=fun j => w j*(A n j)^2)
      (fun j _ => by dsimp [w]; positivity) (mem_range.mpr hi)) (energy f start h hb n)
    have hN' : 2/(w i*ε^2) < n := hN.trans_le (by exact_mod_cast (show N≤n by omega))
    have hle := (div_lt_iff₀ (mul_pos hw (sq_pos_of_pos hε))).mp hN'
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hnR,div_lt_iff₀ hnR]
    by_contra! hbad
    have hbad2 := mul_self_le_mul_self (mul_pos hε hnR).le hbad
    rw [← sq, ← sq, sq_abs] at hbad2
    nlinarith [mul_lt_mul_of_pos_right hle hnR,mul_le_mul_of_nonneg_left hbad2 hw.le]
  have hc := tendsto_const_nhds (x:=total f r i i) |>.mul (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hlim := ha.add hc
  simp only [mul_zero,add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop i] with n hn
  change A n i/(n:ℝ) + total f r i i*(n:ℝ)⁻¹ = total f r i n/n
  rw [ht n hn]; ring
end JointRatios
