import BlockCritical

namespace VatterCritical
open VatterRange VatterBlocks
open scoped BigOperators
noncomputable section

private theorem atom_upper (n : ℕ) : atomCount n  ≤  n.factorial := by
  have h := Nat.card_le_card_of_injective (Subtype.val : {p : Perm n // atom p} → Perm n) Subtype.val_injective
  simpa only [atomCount,Perm,Nat.card_perm,Nat.card_fin] using h

private theorem atom_16 : (15:ℕ).factorial  ≤  atomCount 16 := by
  obtain ⟨π,hp,hm⟩ := max_rotation 16 (by decide)
  let pad (q : Perm 15) : Perm 16 := join (by decide : 1 ≤ 16) (Equiv.refl _) q
  have p0 (q : Perm 15) : pad q 0=0 := by
    apply Fin.ext
    exact join_left _ _ _ _ (by decide)
  let f (q : Perm 15) : {p : Perm 16 // atom p} :=
    ⟨(pad q).trans π,by
      intro a ha han hc
      have hv := (hc 0).mp ha
      change (π (pad q 0)).val < a at hv
      rw [p0,show (π 0).val=15 from hm] at hv
      omega⟩
  have inj : Function.Injective f := by
    intro a b eq
    have v := congrArg Subtype.val eq
    have same : pad a=pad b := by
      apply Equiv.ext; intro i
      exact π.injective (congrArg (fun q : Perm 16 => q i) v)
    exact (join_injective (by decide : 1 ≤ 16) same).2
  simpa only [Perm,Nat.card_perm,Nat.card_fin,atomCount] using Nat.card_le_card_of_injective f inj

private theorem low_weight {s : ℕ} (hs : 1024 ≤ s) :
    W (s+7) atomCount (1/(s:ℝ))  <  1 := by
  let z := 1/(s:ℝ)
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have zp : 0 < z := one_div_pos.mpr sp
  have zs : z*s=1 := by dsimp [z]; field_simp
  let f (i : ℕ) := (i.factorial:ℝ)*z^i
  have step_weight (i : ℕ) : f (i+1) = f i*((i+1:ℕ):ℝ)*z := by
    simp only [f,Nat.factorial_succ,Nat.cast_mul,pow_succ]; ring
  have mid {i : ℕ} (hi : 2 ≤ i) (hu : i ≤ s) : f i  ≤  2*z^2 := by
    induction i,hi using Nat.le_induction with
    | base => norm_num [f]
    | succ i hi ih =>
      rw [step_weight,mul_assoc]
      have ix : ((i+1:ℕ):ℝ)  ≤  s := by exact_mod_cast hu
      have h1 : ((i+1:ℕ):ℝ)*z  ≤  1 := by nlinarith [mul_le_mul_of_nonneg_right ix zp.le]
      have nf : 0 ≤ f i := by dsimp [f]; positivity
      exact (mul_le_of_le_one_right nf h1).trans (ih (by omega))
  have last (t : ℕ) (ht : t ≤ 7) : f (s+t)  ≤  (2*z^2)*2^t := by
    induction t with
    | zero => simpa using mid (i:=s) (by omega) (by omega)
    | succ t ih =>
      rw [←Nat.add_assoc,step_weight, mul_assoc, pow_succ (2:ℝ) t,←mul_assoc (2*z^2)]
      have ix : ((s+t+1:ℕ):ℝ)  ≤  2*s := by exact_mod_cast (show s+t+1 ≤ 2*s by omega)
      have h2 : ((s+t+1:ℕ):ℝ)*z  ≤  2 := by nlinarith [mul_le_mul_of_nonneg_right ix zp.le]
      exact mul_le_mul (ih (by omega)) h2 (by positivity) (by positivity)
  have fac {i : ℕ} (hi : 2 ≤ i) (hu : i ≤ s+7) : f i  ≤  256*z^2 := by
    by_cases hh : i ≤ s
    · nlinarith [mid hi hh,sq_nonneg z]
    · have e := last (i-s) (by omega)
      rw [show s+(i-s)=i by omega] at e
      have h7 : (2:ℝ)^(i-s) ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2*z^2 by positivity)]
  have cap (i : Fin (s+7)) :
      (atomCount (i.val+1):ℝ)*z^(i.val+1)  ≤ 
        (if i.val=0 then z else 0)+256*z^2 := by
    have e := mul_le_mul_of_nonneg_right (show (atomCount (i.val+1):ℝ)  ≤  (i.val+1).factorial by exact_mod_cast atom_upper _) (pow_nonneg zp.le (i.val+1))
    split_ifs with hh
    · rw [hh] at e ⊢
      norm_num at e ⊢
      nlinarith [sq_nonneg z]
    · simpa only [zero_add] using e.trans (fac (by omega) (by have := i.isLt; omega))
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cap i)
  have e0 (i : Fin (s+7)) : (i.val=0)↔i=0 := by
    constructor <;> intro h
    · apply Fin.ext; simpa only [Fin.val_zero] using h
    · rw [h,Fin.val_zero]
  simp only [e0,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  apply lt_of_le_of_lt sum
  dsimp [z]
  field_simp
  push_cast
  have hs' : (1024:ℝ) ≤ s := by exact_mod_cast hs
  nlinarith [sq_nonneg ((s:ℝ)-1024)]

theorem critical_root {s : ℕ} (hs : 1024 ≤ s) : ∃ z : ℝ, 1/(s:ℝ) ≤ z ∧ z < 1/5 ∧ W (s+7) atomCount z=1 := by
  have sp : (5:ℝ) ≤ s := by exact_mod_cast (show 5 ≤ s by omega)
  have ab : (1:ℝ)/s  ≤  1/5 := one_div_le_one_div_of_le (by norm_num) sp
  have upper : 1  <  W (s+7) atomCount (1/5) := by
    let i : Fin (s+7) := ⟨15,by omega⟩
    have e := Finset.single_le_sum (f:=fun j : Fin (s+7) => (atomCount (j.val+1):ℝ)*(1/5)^(j.val+1))
      (fun _ _ => by positivity) (Finset.mem_univ i)
    apply lt_of_lt_of_le _ e
    change 1  <  (atomCount 16:ℝ)*(1/5)^16
    have q : ((15:ℕ).factorial:ℝ) ≤ atomCount 16 := by exact_mod_cast atom_16
    norm_num [Nat.factorial] at q ⊢
    have q' : (1307674368000:ℝ) ≤ atomCount 16 := by exact_mod_cast q
    linarith
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc ab (continuous_W (s+7) atomCount).continuousOn ⟨(low_weight hs).le,upper.le⟩
  refine ⟨z,hz.1,lt_of_le_of_ne hz.2 ?_,he⟩
  rintro rfl
  linarith

end
end VatterCritical
