import Mathlib

/-! Real asymptotics of bounded direct-sum alphabets. A convex recurrence
with strictly positive coefficients contracts the range of every window. -/

noncomputable section
namespace VatterRenewal

open Filter
open scoped Topology BigOperators

private theorem window_propagates {M : ℕ} (_hM : 0<M) (u : ℕ → ℝ) (w : Fin M → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i=1)
    (rec : ∀ n, u (n+M)=∑ i, w i*u (n+i.val))
    (n : ℕ) (L U : ℝ) (initial : ∀ i<M, u (n+i) ∈ Set.Icc L U) :
    ∀ j, u (n+j) ∈ Set.Icc L U := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j<M
    · exact initial j hj
    have eq : n+j=(n+(j-M))+M := by omega
    rw [eq,rec]
    have prev (i : Fin M) : u ((n+(j-M))+i.val) ∈ Set.Icc L U := by
      rw [Nat.add_assoc]
      exact ih _ (by have := i.isLt; omega)
    constructor
    · calc L = ∑ i, w i*L := by rw [←Finset.sum_mul,hs,one_mul]
           _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (prev i).1 (hw i))
    · calc _ ≤ ∑ i, w i*U := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (prev i).2 (hw i))
           _ = U := by rw [←Finset.sum_mul,hs,one_mul]

private theorem shrink_window {M : ℕ} (hM : 0<M) (u : ℕ → ℝ) (w : Fin M → ℝ)
    {p : ℝ} (hp : 0≤p) (hw : ∀ i, p≤w i) (hs : ∑ i, w i=1)
    (rec : ∀ n, u (n+M)=∑ i, w i*u (n+i.val))
    (n : ℕ) (L U : ℝ) (hold : ∀ j, u (n+j) ∈ Set.Icc L U) :
    ∃ A B : ℝ, B-A=(1-p)*(U-L) ∧ ∀ j, u (n+M+j) ∈ Set.Icc A B := by
  let x := u (n+(M-1))
  refine ⟨L+p*(x-L),U-p*(U-x),by ring,?_⟩
  apply window_propagates hM u w (fun i => hp.trans (hw i)) hs rec
  intro j hj
  let k : Fin M := ⟨M-1-j,by omega⟩
  have hk : n+j+k.val=n+(M-1) := by dsimp [k]; omega
  have hd (i : Fin M) := hold (j+i.val)
  simp only [←Nat.add_assoc] at hd
  have hlow : ∀ i ∈ (Finset.univ : Finset (Fin M)), 0≤w i*(u (n+j+i.val)-L) := by
    intro i _
    exact mul_nonneg (hp.trans (hw i)) (sub_nonneg.mpr (hd i).1)
  have hupper : ∀ i ∈ (Finset.univ : Finset (Fin M)), 0≤w i*(U-u (n+j+i.val)) := by
    intro i _
    exact mul_nonneg (hp.trans (hw i)) (sub_nonneg.mpr (hd i).2)
  have h₁ := Finset.single_le_sum hlow (Finset.mem_univ k)
  have h₂ := Finset.single_le_sum hupper (Finset.mem_univ k)
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hs,one_mul,←rec,hk] at h₁ h₂
  have hx := hold (M-1)
  have lo := mul_le_mul_of_nonneg_right (hw k) (sub_nonneg.mpr hx.1)
  have hi := mul_le_mul_of_nonneg_right (hw k) (sub_nonneg.mpr hx.2)
  change _ ≤ _ ∧ _ ≤ _
  rw [show n+M+j=n+j+M by omega]
  dsimp [x]
  constructor <;> nlinarith

/-- Strictly positive consecutive block weights suffice for convergence.
No unproved dominant-root or transfer theorem is assumed. -/
theorem renewal_limit {M : ℕ} (hM : 0<M) (u : ℕ → ℝ) (w : Fin M → ℝ)
    (hw : ∀ i, 0<w i) (hs : ∑ i, w i=1)
    (rec : ∀ n, u (n+M)=∑ i, w i*u (n+i.val))
    {L U : ℝ} (hL : 0<L) (init : ∀ i<M, u i ∈ Set.Icc L U) :
    ∃ c : ℝ, 0<c ∧ Tendsto u atTop (𝓝 c) := by
  classical
  let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let p := Finset.univ.inf' Finset.univ_nonempty w
  have hp : 0<p := (Finset.lt_inf'_iff _).mpr (fun i _ => hw i)
  have pw (i : Fin M) : p≤w i := Finset.inf'_le w (Finset.mem_univ i)
  have hp1 : p≤1 := by
    let k : Fin M := ⟨0,hM⟩
    calc p ≤ w k := pw k
         _ ≤ ∑ i, w i := Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ k)
         _ = 1 := hs
  have base : ∀ j, u j ∈ Set.Icc L U := by
    simpa using window_propagates hM u w (fun i => (hw i).le) hs rec 0 L U (by simpa using init)
  have intervals (k : ℕ) : ∃ n A B, B-A=(1-p)^k*(U-L) ∧ ∀ j, u (n+j) ∈ Set.Icc A B := by
    induction k with
    | zero => exact ⟨0,L,U,by simp,by simpa using base⟩
    | succ k ih =>
      obtain ⟨n,A,B,hab,hall⟩ := ih
      obtain ⟨A',B',hab',hall'⟩ := shrink_window hM u w hp.le pw hs rec n A B hall
      exact ⟨n+M,A',B',by rw [hab',hab,pow_succ]; ring,hall'⟩
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1)
    (show 1-p<1 by linarith)).mul_const (U-L)
  rw [zero_mul] at hpow
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k,hk⟩ := (hpow.eventually_lt_const hε).exists
    obtain ⟨n,A,B,hab,hall⟩ := intervals k
    refine ⟨n,?_⟩
    intro a ha b hb
    have va := hall (a-n)
    have vb := hall (b-n)
    rw [Nat.add_sub_of_le ha] at va
    rw [Nat.add_sub_of_le hb] at vb
    rw [Real.dist_eq, abs_lt]
    obtain ⟨va,vA⟩ := va
    obtain ⟨vb,vB⟩ := vb
    exact ⟨by linarith,by linarith⟩
  obtain ⟨c,hc'⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨c,hL.trans_le (le_of_tendsto_of_tendsto' tendsto_const_nhds hc' (fun n => (base n).1)),hc'⟩

end VatterRenewal

#print axioms VatterRenewal.renewal_limit
