import SchroederPairedDrift

/-! Specialize the paired drift at an exponent strictly larger than one. -/
noncomputable section
open Filter Topology
namespace SchroederConcaveDrift

theorem eventually_drift_coefficient {b : ℝ} (hb : 0<b) (ν : ℕ → ℝ) (hν : ∀ k, 0≤ν k)
    (ht : Tendsto (fun k : ℕ => (k:ℝ)*Real.sqrt k*ν k) atTop (𝓝 b))
    (hs : ∀ x, Summable (pairTerm (101/100) ν x)) :
    ∀ᶠ x : ℕ in atTop, ∑' j, pairTerm (101/100) ν x j ≤
      (41/5)*b*(Real.log (2+x:ℝ))^((101/100:ℝ)-1)*(x:ℝ)^(-(1/2):ℝ) := by
  have ht' := ht.eventually_le_const (show b < 101/100*b by linarith)
  obtain ⟨M,hM⟩ := eventually_atTop.mp ht'
  have hlog : Tendsto (fun x:ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 10000000,
    hlog.eventually_ge_atTop 1010] with x hxM hx hxlog
  have xp : 0<x := by omega
  have xp' : 0<(x:ℝ) := by exact_mod_cast xp
  have hlog' := Real.log_le_log xp' (by linarith : (x:ℝ) ≤ 2+x)
  have htail (k : ℕ) (hk : x<k) : ν k ≤ (101/100*b)*(k:ℝ)^(-(3/2):ℝ) := by
    have kp : 0<(k:ℝ) := by exact_mod_cast xp.trans hk
    have hkp : (k:ℝ)*Real.sqrt k = (k:ℝ)^(3/2:ℝ) := by
      rw [show (3/2:ℝ)=1+1/2 by norm_num, Real.rpow_add kp, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hh := hM k (hxM.trans hk.le)
    rw [hkp,mul_comm] at hh
    rw [Real.rpow_neg kp.le,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos kp _)).2 hh
  have hv := tsum_pairTerm_le (β:=101/100) (η:=1/1000) (by norm_num)
    (by linarith [Real.log_two_gt_d9]) (by positivity : 0≤101/100*b)
    (by norm_num) (by norm_num) xp (by linarith) ν hν htail (hs x)
  have hdx : (10000000:ℝ)≤x := by exact_mod_cast hx
  have hxinv : 2/((x:ℝ)*(1/1000)) ≤ 1/5000 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hn : 0 ≤ (Real.log (2+x:ℝ))^((101/100:ℝ)-1)*(x:ℝ)^(-(1/2):ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (Real.rpow_nonneg xp'.le _)
  have hcoeff : 2*(101/100*b)*(101/100)*
      (2/(1/2-(1/1000))+2/((x:ℝ)*(1/1000))) ≤ (41/5)*b := by
    have h := mul_le_mul_of_nonneg_left hxinv (by positivity : 0≤2*(101/100*b)*(101/100))
    norm_num at h ⊢
    linarith
  have h := mul_le_mul_of_nonneg_right hcoeff hn
  apply hv.trans
  convert h using 1 <;> ring

end SchroederConcaveDrift

#print axioms SchroederConcaveDrift.eventually_drift_coefficient
