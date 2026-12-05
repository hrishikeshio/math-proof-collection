import SchroederAveragePair
import SchroederDriftCoefficient
import SchroederBarrierCore

/-! An explicit lower bound for the probability of a hit would answer Cowan. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace SeparableSource.SchroederChildren
open SchroederConcaveDrift

theorem skew_tail_pos : 0 < SchroederSkewTail.skewTailCoefficient := by
  have h := SeparableSize.radius_bounds
  unfold SchroederSkewTail.skewTailCoefficient SeparableSize.singularCoefficient
  have hd : 0 < 1-SeparableSize.radius^2 := by
    nlinarith [mul_pos (show 0<1-SeparableSize.radius by linarith [h.2])
      (show 0<1+SeparableSize.radius by linarith [h.1])]
  positivity

private theorem pair_eq (β : ℝ) (x j : ℕ) :
    pairTerm β (fun k : ℕ => actualSkewMass (k:ℤ)) x j = pairedLogTerm β x j := by
  simp only [pairTerm, pairedLogTerm, Nat.cast_add, Nat.cast_one]

theorem actual_drift_eventual :
    ∀ᶠ r : ℕ in atTop, ∀ x : ℤ, x.natAbs = r →
      (skewAverage (logBarrier (101/100) 0) x).toReal - logWeight (101/100) 0 x ≤
      (41/5)*SchroederSkewTail.skewTailCoefficient*
        (Real.log (2+r:ℝ))^((101/100:ℝ)-1)*(r:ℝ)^(-(1/2):ℝ) := by
  have hs (x : ℕ) : Summable (pairTerm (101/100) (fun k : ℕ => actualSkewMass (k:ℤ)) x) := by
    simpa only [funext (pair_eq (101/100) x)] using pairedLogTerm_summable (101/100) (by norm_num) x
  have he := eventually_drift_coefficient skew_tail_pos _ (fun k => actualSkewMass_nonneg k)
    actualSkewStep_scale_tendsto hs
  filter_upwards [he] with r hr
  rintro x rfl
  rw [skewAverage_log_drift_eq_paired_int (101/100) (by norm_num)]
  simpa only [funext (pair_eq (101/100) x.natAbs)] using hr

/-- The hypothesis involves only the actual probability of a direct-side hit.
It applies to both signs of the diagonal. -/
theorem excludes_cowan_of_killing_lower
    (hkill : ∀ᶠ r : ℕ in atTop, ∀ x : ℤ, x.natAbs = r →
      (41/5)*SchroederSkewTail.skewTailCoefficient ≤
        Real.sqrt r*Real.log (2+r:ℝ)*(1-(directFactor true x).toReal)) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (actual_drift_eventual.and hkill)
  let core : Finset ℤ := Finset.Icc (-(M:ℤ)-1) ((M:ℤ)+1)
  apply excludes_cowan_of_exterior_logBarrier (β:=101/100) (by norm_num) core
  intro x hx
  have hMx : M < x.natAbs := by
    simp only [core,Finset.mem_Icc] at hx
    omega
  let r := x.natAbs
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have h := hM r hMx.le
  have hd := h.1 x rfl
  have hk := h.2 x rfl
  let L := Real.log (2+r:ℝ)
  have Lp : 0<L := Real.log_pos (by linarith)
  have wp : 0≤logWeight (101/100) 0 x := by
    change 0≤L^(101/100:ℝ)+0
    positivity
  have he : L^((101/100:ℝ)-1)*L=L^(101/100:ℝ) := by
    rw [← Real.rpow_add_one Lp.ne']; norm_num
  have hs : Real.sqrt (r:ℝ)*(r:ℝ)^(-(1/2):ℝ)=1 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg rp.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos rp _).ne']
  have hb := mul_le_mul_of_nonneg_right hk (show 0≤L^((101/100:ℝ)-1)*(r:ℝ)^(-(1/2):ℝ) by positivity)
  have hbound : (skewAverage (logBarrier (101/100) 0) x).toReal - logWeight (101/100) 0 x ≤
      (1-(directFactor true x).toReal)*logWeight (101/100) 0 x := by
    apply hd.trans
    change _ ≤ (1-(directFactor true x).toReal)*(L^(101/100:ℝ)+0)
    calc
      _ = ((41/5)*SchroederSkewTail.skewTailCoefficient)*(L^((101/100:ℝ)-1)*(r:ℝ)^(-(1/2):ℝ)) := by ring
      _ ≤ _ := hb
      _ = _ := by
        change Real.sqrt (r:ℝ)*L*(1-_)*(L^((101/100:ℝ)-1)*(r:ℝ)^(-(1/2):ℝ))=_
        rw [show Real.sqrt (r:ℝ)*L*(1-(directFactor true x).toReal)*(L^((101/100:ℝ)-1)*(r:ℝ)^(-(1/2):ℝ)) =
          (1-(directFactor true x).toReal)*(L^((101/100:ℝ)-1)*L)*(Real.sqrt (r:ℝ)*(r:ℝ)^(-(1/2):ℝ)) by ring,he,hs]
        ring
  have ha := directFactor_le_one (rootRecord_weight_normalized true) true x
  have haf := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have ha' : (directFactor true x).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have hP := skew_logBarrier_moment_ne_top_at (by norm_num : 0≤(101/100:ℝ)) (by norm_num : 0≤(0:ℝ)) x
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top haf hP) ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal wp]
  by_cases hp : (skewAverage (logBarrier (101/100) 0) x).toReal ≤ logWeight (101/100) 0 x
  · exact (mul_le_mul_of_nonneg_right ha' ENNReal.toReal_nonneg).trans (by simpa only [one_mul] using hp)
  · nlinarith only [hbound,mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr (not_le.mp hp).le)]

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.actual_drift_eventual
#print axioms SeparableSource.SchroederChildren.excludes_cowan_of_killing_lower
