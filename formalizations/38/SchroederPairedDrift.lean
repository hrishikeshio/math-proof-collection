import SchroederDriftTail

/-! A strict upper bound for the change in the logarithmic comparison function. -/
noncomputable section
open Finset Filter Topology
namespace SchroederConcaveDrift

def pairTerm (β : ℝ) (ν : ℕ → ℝ) (x j : ℕ) : ℝ :=
  ν (j+1) * (logPower β (2+(x:ℝ)+((j+1:ℕ):ℝ)) +
    logPower β (2+|(x:ℝ)-((j+1:ℕ):ℝ)|) - 2*logPower β (2+x:ℝ))

theorem sum_pairTerm_le {β η b : ℝ} {x N : ℕ} (hβ : 0<β)
    (hconc : β-1≤Real.log 2) (hb : 0≤b) (hη : 0<η) (hη' : η<1/2)
    (hx : 0<x) (hN : x≤N) (hc : β≤η*Real.log (2+x:ℝ))
    (ν : ℕ → ℝ) (hν : ∀ k, 0≤ν k)
    (htail : ∀ k : ℕ, x<k → ν k ≤ b*(k:ℝ)^(-(3/2):ℝ)) :
    ∑ j ∈ range N, pairTerm β ν x j ≤
      (2*b*β*(Real.log (2+x:ℝ))^(β-1))*(x:ℝ)^(-(1/2):ℝ)*
      (2/(1/2-η)+2/((x:ℝ)*η)) := by
  have step (j : ℕ) := mul_le_mul_of_nonneg_left
    (paired_drift hβ.le hconc (Nat.cast_nonneg x) (Nat.cast_nonneg (j+1))) (hν (j+1))
  have inner : ∑ j ∈ range x, pairTerm β ν x j ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    have hj' : ((j+1:ℕ):ℝ) ≤ x := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
    simpa only [pairTerm, max_eq_left hj', sub_self, mul_zero] using step j
  have outer : ∑ j ∈ Ico x N, pairTerm β ν x j ≤
      ∑ j ∈ Ico x N, 2*ν (j+1)*(logPower β (2+(j+1:ℕ):ℝ)-logPower β (2+x:ℝ)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : (x:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1.trans (Nat.le_succ j)
    have h := step j
    rw [max_eq_right hj'] at h
    unfold pairTerm
    linarith only [h]
  rw [← sum_range_add_sum_Ico (pairTerm β ν x) hN]
  exact (add_le_of_nonpos_left inner).trans (outer.trans (finite_log_drift_tail hβ hb hη hη' hx hN hc ν hν htail))

theorem tsum_pairTerm_le {β η b : ℝ} {x : ℕ} (hβ : 0<β)
    (hconc : β-1≤Real.log 2) (hb : 0≤b) (hη : 0<η) (hη' : η<1/2)
    (hx : 0<x) (hc : β≤η*Real.log (2+x:ℝ))
    (ν : ℕ → ℝ) (hν : ∀ k, 0≤ν k)
    (htail : ∀ k : ℕ, x<k → ν k ≤ b*(k:ℝ)^(-(3/2):ℝ))
    (hs : Summable (pairTerm β ν x)) :
    ∑' j, pairTerm β ν x j ≤
      (2*b*β*(Real.log (2+x:ℝ))^(β-1))*(x:ℝ)^(-(1/2):ℝ)*
      (2/(1/2-η)+2/((x:ℝ)*η)) := by
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop x] with N hN
  exact sum_pairTerm_le hβ hconc hb hη hη' hx hN hc ν hν htail

end SchroederConcaveDrift

#print axioms SchroederConcaveDrift.tsum_pairTerm_le
