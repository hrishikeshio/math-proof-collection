import SchroederConcaveDrift

/-! Integral comparison for the upper tail of the paired log-power drift. -/

noncomputable section
open scoped Interval
open Finset Set MeasureTheory
namespace SchroederConcaveDrift

private theorem posI {a b : ℕ} (ha : 0<a) (hab : a≤b) :
    (0:ℝ) ∉ uIcc (a:ℝ) b := by
  rw [Set.uIcc_of_le (by exact_mod_cast hab)]
  intro h
  exact (show 0<(a:ℝ) by exact_mod_cast ha).not_ge h.1

private theorem power_anti {a b : ℕ} {r : ℝ} (ha : 0<a) (hr : r≤0) :
    AntitoneOn (fun t:ℝ => t^r) (Set.Icc (a:ℝ) b) := by
  intro x hx y _ hxy
  exact Real.rpow_le_rpow_of_nonpos ((show 0<(a:ℝ) by exact_mod_cast ha).trans_le hx.1) hxy hr

private theorem upper_power_sum {x N : ℕ} (hx : 0<x) (hN : x≤N) {r : ℝ} (hr : r < -1) :
    ∑ j ∈ Finset.Ico x N, ((j+1:ℕ):ℝ)^r ≤
      ((x:ℝ)^(r+1)-(N:ℝ)^(r+1))/(-(r+1)) := by
  have h := (power_anti (b:=N) hx (by linarith : r≤0)).sum_le_integral_Ico hN
  rw [integral_rpow (Or.inr ⟨by linarith, posI hx hN⟩)] at h
  exact h.trans_eq (by rw [div_neg, ← neg_div, neg_sub])

private theorem lower_power_sum {x N : ℕ} (hN : x≤N) {r : ℝ} (hr : r < -1) :
    ((((x+1:ℕ):ℝ)^(r+1)-((N+1:ℕ):ℝ)^(r+1))/(-(r+1))) ≤
      ∑ j ∈ Finset.Ico x N, ((j+1:ℕ):ℝ)^r := by
  have h := (power_anti (a:=x+1) (b:=N+1) (by omega) (by linarith : r≤0)).integral_le_sum_Ico (by omega)
  rw [integral_rpow (Or.inr ⟨by linarith, posI (by omega : 0<x+1) (by omega : x+1≤N+1)⟩)] at h
  have he := Finset.sum_Ico_add (fun j:ℕ => (j:ℝ)^r) x N 1
  rw [← he] at h
  rw [div_neg, ← neg_div, neg_sub]
  simpa only [Nat.add_comm 1] using h

/-- The error at the lower endpoint is retained. The upper endpoint cancels,
so the estimate applies uniformly to every finite partial sum. -/
theorem power_tail_bound {x N : ℕ} (hx : 0<x) (hN : x≤N) {η : ℝ} (he : 0<η) (he' : η<1/2) :
    ∑ j ∈ Finset.Ico x N, (((j+1:ℕ):ℝ)^(-(3/2):ℝ)) * (((((j+1:ℕ):ℝ)/x)^η)-1) ≤
      (x:ℝ)^(-(1/2):ℝ)/(1/2-η) - 2*((x+1:ℕ):ℝ)^(-(1/2):ℝ) := by
  have x0 : 0<(x:ℝ) := by exact_mod_cast hx
  have N0 : 0<(N:ℝ) := by exact_mod_cast hx.trans_le hN
  let X := (x:ℝ)^η
  have Xpos : 0<X := Real.rpow_pos_of_pos x0 _
  have hd : 0<1/2-η := by linarith
  have hU := upper_power_sum hx hN (r := -(3/2)+η) (by linarith)
  have hL := lower_power_sum hN (r := -(3/2)) (by norm_num)
  norm_num at hL
  have h₀ : -(3/2:ℝ)+η+1 = -(1/2)+η := by ring
  have h₁ : -(-(1/2:ℝ)+η)=1/2-η := by ring
  rw [h₀,h₁] at hU
  have eqterm (j:ℕ) :
      (((j+1:ℕ):ℝ)^(-(3/2):ℝ)) * (((((j+1:ℕ):ℝ)/x)^η)-1) =
      (((j+1:ℕ):ℝ)^(-(3/2:ℝ)+η))/X - ((j+1:ℕ):ℝ)^(-(3/2):ℝ) := by
    rw [Real.div_rpow (by positivity) x0.le,Real.rpow_add (by positivity)]
    dsimp [X]; ring
  simp_rw [eqterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  have cX : (x:ℝ)^(-(1/2:ℝ)+η) = (x:ℝ)^(-(1/2):ℝ)*X := Real.rpow_add x0 _ _
  have cN : (N:ℝ)^(-(1/2:ℝ)+η) = (N:ℝ)^(-(1/2):ℝ)*(N:ℝ)^η := Real.rpow_add N0 _ _
  rw [cX,cN] at hU
  have hxN : X ≤ (N:ℝ)^η := Real.rpow_le_rpow x0.le (by exact_mod_cast hN) he.le
  have hnN : ((N+1:ℕ):ℝ)^(-(1/2):ℝ) ≤ (N:ℝ)^(-(1/2):ℝ) :=
    Real.rpow_le_rpow_of_nonpos N0 (by push_cast; linarith) (by norm_num)
  have tail : 2*((N+1:ℕ):ℝ)^(-(1/2):ℝ) * (1/2-η)*X ≤ (N:ℝ)^(-(1/2):ℝ)*(N:ℝ)^η := by
    calc
      _ ≤ (N:ℝ)^(-(1/2):ℝ)*(2*(1/2-η))*X := by
        apply mul_le_mul_of_nonneg_right _ Xpos.le
        nlinarith only [mul_le_mul_of_nonneg_right hnN hd.le]
      _ ≤ (N:ℝ)^(-(1/2):ℝ)*1*X := by
        apply mul_le_mul_of_nonneg_right _ Xpos.le
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg N0.le _)
        linarith
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hxN (Real.rpow_nonneg N0.le _)
  have U := (le_div_iff₀ hd).mp hU
  calc
    _ ≤ (∑ j ∈ Finset.Ico x N, ((j+1:ℕ):ℝ)^(-(3/2:ℝ)+η))/X -
        (2*((x+1:ℕ):ℝ)^(-(1/2):ℝ)-2*((N+1:ℕ):ℝ)^(-(1/2):ℝ)) := by
      apply sub_le_sub_left
      convert hL using 1 <;> push_cast <;> ring
    _ ≤ _ := by
      have haux :
          ((∑ j ∈ Finset.Ico x N, ((j+1:ℕ):ℝ)^(-(3/2:ℝ)+η)) +
            2*((N+1:ℕ):ℝ)^(-(1/2):ℝ)*X)/X ≤ (x:ℝ)^(-(1/2):ℝ)/(1/2-η) := by
        apply (div_le_div_iff₀ Xpos hd).2
        nlinarith only [U,tail]
      rw [add_div, mul_div_cancel_right₀ _ Xpos.ne'] at haux
      linarith only [haux]

private theorem lower_endpoint (x : ℕ) (hx : 0<x) :
    (x:ℝ)^(-(1/2):ℝ)*(1-1/(x:ℝ)) ≤ ((x+1:ℕ):ℝ)^(-(1/2):ℝ) := by
  have h0 : 0<(x:ℝ) := by exact_mod_cast hx
  let v := ((x:ℝ)+1)/x
  have hv : 1≤v := (one_le_div h0).2 (by linarith)
  have hpow := Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (-1:ℝ) ≤ -(1/2:ℝ))
  have hbase : 1-1/(x:ℝ) ≤ v^(-1:ℝ) := by
    rw [Real.rpow_neg_one]
    dsimp [v]
    rw [inv_div]
    field_simp
    linarith
  have he : (x:ℝ)*v=(x:ℝ)+1 := by dsimp [v]; field_simp
  push_cast
  rw [← he, Real.mul_rpow h0.le (by linarith : 0≤v)]
  exact mul_le_mul_of_nonneg_left (hbase.trans hpow) (Real.rpow_nonneg h0.le _)

/-- The explicit coefficient tends to 8βb as η tends to zero after x tends
to infinity. Here ν(k) needs its upper tail bound only for k>x. -/
theorem finite_log_drift_tail {β η b : ℝ} {x N : ℕ}
    (hβ : 0<β) (hb : 0≤b) (hη : 0<η) (hη' : η<1/2)
    (hx : 0<x) (hN : x≤N) (hc : β≤η*Real.log (2+x:ℝ))
    (ν : ℕ → ℝ) (hν : ∀ k, 0≤ν k)
    (htail : ∀ k : ℕ, x<k → ν k ≤ b*(k:ℝ)^(-(3/2):ℝ)) :
    ∑ j ∈ Finset.Ico x N, 2*ν (j+1)*
      (logPower β (2+(j+1:ℕ):ℝ) - logPower β (2+x:ℝ)) ≤
      (2*b*β*(Real.log (2+x:ℝ))^(β-1))*(x:ℝ)^(-(1/2):ℝ)*
      (2/(1/2-η)+2/((x:ℝ)*η)) := by
  let A := β*(Real.log (2+x:ℝ))^(β-1)/η
  have x0 : 0<(x:ℝ) := by exact_mod_cast hx
  have hA : 0≤A := div_nonneg (mul_nonneg hβ.le (Real.rpow_nonneg
    (Real.log_nonneg (by linarith)) _)) hη.le
  have hC : 0≤2*b*A := mul_nonneg (mul_nonneg (by norm_num) hb) hA
  have tail := power_tail_bound hx hN hη hη'
  have hd : 0<1/2-η := by linarith
  calc
    _ ≤ ∑ j ∈ Finset.Ico x N, 2*b*A * ((((j+1:ℕ):ℝ)^(-(3/2):ℝ)) *
        (((((j+1:ℕ):ℝ)/x)^η)-1)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hlt : x<j+1 := by have := (Finset.mem_Ico.mp hj).1; omega
      have hrat : 1≤((j+1:ℕ):ℝ)/(x:ℝ) := (one_le_div x0).2 (by exact_mod_cast hlt.le)
      have hpow : 0 ≤ ((((j+1:ℕ):ℝ)/(x:ℝ))^η)-1 := sub_nonneg.mpr (Real.one_le_rpow hrat hη.le)
      have hinc := logPower_increment hβ hη x0 (by exact_mod_cast hlt.le : (x:ℝ) ≤ ((j+1:ℕ):ℝ)) hc
      have h₁ := mul_le_mul_of_nonneg_left hinc (mul_nonneg (by norm_num : 0≤(2:ℝ)) (hν (j+1)))
      have h₂ := mul_le_mul_of_nonneg_right (htail (j+1) hlt) (mul_nonneg hA hpow)
      dsimp only [A] at *
      nlinarith only [h₁,h₂]
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ 2*b*A * ((x:ℝ)^(-(1/2):ℝ)/(1/2-η) - 2*((x+1:ℕ):ℝ)^(-(1/2):ℝ)) :=
      mul_le_mul_of_nonneg_left tail hC
    _ ≤ 2*b*A * ((x:ℝ)^(-(1/2):ℝ)/(1/2-η) - 2*((x:ℝ)^(-(1/2):ℝ)*(1-1/(x:ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith only [lower_endpoint x hx]
    _ = _ := by
      dsimp [A]
      generalize hD : 1/2-η = D at *
      generalize (x:ℝ)^(-(1/2):ℝ) = W
      generalize Real.log (2+(x:ℝ))^(β-1) = Q
      field_simp [hd.ne', hη.ne', x0.ne']
      rw [← hD]
      ring

end SchroederConcaveDrift

#print axioms SchroederConcaveDrift.power_tail_bound
#print axioms SchroederConcaveDrift.finite_log_drift_tail
