import Mathlib

/-!
# Exponential rate of the logarithmic counting recurrence

Hrishikesh Huilgolkar. The recurrence comes from the differential equation
in "Two separated rises in a random permutation". This file addresses the
recurrence analytically. Its identification with the rank-insertion counts
is a separate combinatorial assertion.
-/

noncomputable section
namespace SeparatedRises.Analytic
open Finset Filter
open scoped Topology

def kernel (t : ℝ) (j : ℕ) := t^(j+1) / (j+1).factorial
def forcing (t : ℝ) (j : ℕ) := if j=1 then 0 else t^j / j.factorial

/-- The coefficients of L'(z), rescaled by tⁿ. -/
def a (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ((2*t/(n+1))*a t n +
      ∑ j : Fin (n+1), kernel t j * a t (n-j.val) + forcing t (n+1))/3
termination_by n => n
decreasing_by all_goals omega

/-- The coefficients of exp L(z), rescaled by tⁿ. -/
def b (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => t/(n+1) * ∑ j : Fin (n+1), a t j * b t (n-j.val)
termination_by n => n
decreasing_by omega

private lemma apos {t : ℝ} (ht : 0<t) (n : ℕ) : 0<a t n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a]
    | succ n =>
      rw [a]
      have h0 := ih n (by omega)
      have hsum : 0 ≤ ∑ j : Fin (n+1), kernel t j * a t (n-j.val) := by
        apply sum_nonneg
        intro j _
        exact mul_nonneg (by unfold kernel; positivity) (ih _ (by omega)).le
      have hf : 0≤forcing t (n+1) := by unfold forcing; split <;> positivity
      positivity

private lemma bpos {t : ℝ} (ht : 0<t) (n : ℕ) : 0<b t n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [b]
    | succ n =>
      rw [b]
      apply mul_pos (by positivity)
      exact Finset.sum_pos (fun j _ => mul_pos (apos ht j) (ih _ (by omega))) univ_nonempty

private lemma kernel_sum (t : ℝ) (n : ℕ) :
    ∑ j : Fin n, kernel t j = (∑ i ∈ range (n+1),t^i/(i.factorial:ℝ)) - 1 := by
  rw [sum_range_succ',← Fin.sum_univ_eq_sum_range]
  simp [kernel]

private lemma a_scale (t : ℝ) (n : ℕ) : a t n = t^n * a 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a]
    | succ n =>
      rw [a,a.eq_2]
      have hsum : (∑ j : Fin (n+1),kernel t j * a t (n-j.val)) =
          t^(n+1) * ∑ j : Fin (n+1),kernel 1 j * a 1 (n-j.val) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [ih _ (by omega)]
        unfold kernel
        have power : t^(n+1)=t^(j.val+1)*t^(n-j.val) := by
          rw [←pow_add,show j.val+1+(n-j.val)=n+1 by omega]
        rw [power]
        simp only [one_pow]
        ring
      have hf : forcing t (n+1)=t^(n+1)*forcing 1 (n+1) := by
        unfold forcing
        split <;> simp
        ring
      rw [hsum,hf,ih n (by omega),pow_succ]
      ring

private lemma b_scale (t : ℝ) (n : ℕ) : b t n = t^n * b 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [b]
    | succ n =>
      rw [b,b.eq_2]
      have e : (∑ j : Fin (n+1),a t j * b t (n-j.val)) =
          t^n * ∑ j : Fin (n+1),a 1 j * b 1 (n-j.val) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [a_scale,ih _ (by omega)]
        calc
          _ = t^(j.val+(n-j.val)) * (a 1 j * b 1 (n-j.val)) := by rw [pow_add]; ring
          _ = _ := by rw [show j.val+(n-j.val)=n by omega]
      rw [e,pow_succ]
      ring

private lemma early_upper (u : ℕ → ℝ) (M : ℝ) (N : ℕ) :
    ∃ C : ℝ, M≤C ∧ ∀ n≤N,u n≤C := by
  refine ⟨max M (((range (N+1)).image u).max' ⟨u 0,mem_image.mpr ⟨0,by simp,rfl⟩⟩),le_max_left _ _,?_⟩
  intro n hn
  exact (le_max' _ _ (mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩)).trans (le_max_right _ _)

private lemma early_lower (u : ℕ → ℝ) (pos : ∀i,0<u i) (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ n≤N,C≤u n := by
  let S := (range (N+1)).image u
  have hS : S.Nonempty := ⟨u 0,mem_image.mpr ⟨0,by simp,rfl⟩⟩
  refine ⟨S.min' hS,?_,?_⟩
  · obtain ⟨i,_,eq⟩ := mem_image.mp (S.min'_mem hS)
    rw [←eq]
    exact pos i
  · intro n hn
    exact min'_le _ _ (mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩)

private lemma partial_le {t : ℝ} (ht : 0<t) (N : ℕ) :
    (∑ j : Fin N,kernel t j) ≤ Real.exp t-1 := by
  rw [kernel_sum]
  linarith [Real.sum_le_exp_of_nonneg ht.le (N+1)]

private lemma forcing_le {t : ℝ} (ht : 0<t) (N : ℕ) : forcing t N ≤ Real.exp t := by
  unfold forcing
  split
  · positivity
  · exact (single_le_sum (s := range (N+1)) (f := fun i => t^i/(i.factorial:ℝ))
      (fun i _ => by positivity) (a := N) (by simp)).trans (Real.sum_le_exp_of_nonneg ht.le _)

theorem a_bounded_below_radius {t : ℝ} (ht : 0<t) (hr : t<Real.log 4) :
    ∃ C : ℝ, 0<C ∧ ∀ n,a t n≤C := by
  have hex : Real.exp t < 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hr
  let ε := (4-Real.exp t)/2
  have he : 0<ε := by dsimp [ε]; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2*t/ε)
  obtain ⟨C,hC,hsmall⟩ := early_upper (a t) (Real.exp t/ε) N
  have hc : 0<C := lt_of_lt_of_le (div_pos (Real.exp_pos _) he) hC
  refine ⟨C,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤N
    · exact hsmall n h
    cases n with
    | zero => omega
    | succ n =>
      have hn : 0<(n:ℝ)+1 := by positivity
      have heN : 2*t / ((n:ℝ)+1) ≤ ε := by
        apply (div_le_iff₀ hn).mpr
        have hlt := (div_lt_iff₀ he).mp hN
        have hnn : (N:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show N≤n+1 by omega)
        nlinarith [mul_le_mul_of_nonneg_right hnn he.le]
      have hs : (∑ j : Fin (n+1),kernel t j * a t (n-j.val)) ≤ (Real.exp t-1)*C := by
        calc
          _ ≤ ∑ j : Fin (n+1), kernel t j*C := by
            exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih _ (by omega))
              (by unfold kernel; positivity))
          _ = _ := (sum_mul ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (partial_le ht _) hc.le
      have ht0 := mul_le_mul heN (ih n (by omega)) (apos ht n).le he.le
      have hf := (div_le_iff₀ he).mp hC
      rw [a]
      have mid : ε*C+(Real.exp t-1)*C+Real.exp t ≤ 3*C := by
        dsimp [ε] at hf ⊢
        nlinarith
      linarith [forcing_le ht (n+1)]

theorem a_bounded_away_above_radius {t : ℝ} (hr : Real.log 4<t) :
    ∃ c : ℝ, 0<c ∧ ∀ n,c≤a t n := by
  have ht : 0<t := lt_trans (Real.log_pos (by norm_num)) hr
  have hex : 4<Real.exp t := (Real.log_lt_iff_lt_exp (by norm_num)).mp hr
  have hsum : HasSum (fun j : ℕ => t^j/(j.factorial:ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable t).hasSum
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hsum.tendsto_sum_nat.eventually (Ioi_mem_nhds hex))
  obtain ⟨c,hc,hsmall⟩ := early_lower (a t) (apos ht) N
  refine ⟨c,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤N
    · exact hsmall n h
    cases n with
    | zero => omega
    | succ n =>
      have hm : 4 < ∑ i ∈ range (n+1+1),t^i/(i.factorial:ℝ) := hN (n+1+1) (by omega)
      have hk : 3≤∑ j : Fin (n+1),kernel t j := by rw [kernel_sum]; linarith
      have hs : 3*c ≤ ∑ j : Fin (n+1),kernel t j * a t (n-j.val) := by
        calc
          _ ≤ (∑ j : Fin (n+1),kernel t j)*c := mul_le_mul_of_nonneg_right hk hc.le
          _ = _ := sum_mul ..
          _ ≤ _ := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih _ (by omega))
            (by unfold kernel; positivity))
      have hf : 0≤forcing t (n+1) := by unfold forcing; split <;> positivity
      have h0 : 0≤(2*t/((n:ℝ)+1))*a t n := mul_nonneg (by positivity) (apos ht n).le
      rw [a]
      linarith

private lemma scale_ratio (t u : ℝ) (hu : 0<u) (n : ℕ) :
    a t n = (t/u)^n * a u n ∧ b t n = (t/u)^n*b u n := by
  constructor
  · rw [a_scale t,a_scale u,div_pow]
    field_simp
  · rw [b_scale t,b_scale u,div_pow]
    field_simp

theorem b_bounded_below_radius {t : ℝ} (ht : 0<t) (hr : t<Real.log 4) :
    ∃ C : ℝ, 0<C ∧ ∀ n,b t n≤C := by
  obtain ⟨u,htu,hur⟩ := exists_between hr
  have hu := ht.trans htu
  let q := t/u
  have q0 : 0≤q := (div_pos ht hu).le
  have q1 : q<1 := (div_lt_one hu).mpr htu
  obtain ⟨M,hM,hbound⟩ := a_bounded_below_radius hu hur
  let B := (1-q)⁻¹*M
  have hB : 0<B := mul_pos (inv_pos.mpr (by linarith)) hM
  have hs (n : ℕ) : (∑ j : Fin n, a t j)≤B := by
    calc
      _ ≤ ∑ j : Fin n,q^j.val*M := by
        apply sum_le_sum
        intro j _
        rw [(scale_ratio t u hu j).1]
        exact mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg q0 _)
      _ = (∑ j ∈ range n,q^j)*M := by rw [←sum_mul,Fin.sum_univ_eq_sum_range]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hM.le
        rw [←tsum_geometric_of_lt_one q0 q1]
        exact Summable.sum_le_tsum _ (fun j _ => pow_nonneg q0 j) (summable_geometric_of_lt_one q0 q1)
  obtain ⟨N,hN⟩ := exists_nat_gt (t*B)
  obtain ⟨C,hC,hsmall⟩ := early_upper (b t) 1 N
  have hc : 0<C := by linarith
  refine ⟨C,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤N
    · exact hsmall n h
    cases n with
    | zero => omega
    | succ n =>
      have hsum : (∑ j : Fin (n+1),a t j*b t (n-j.val))≤B*C := by
        calc
          _ ≤ ∑ j : Fin (n+1),a t j*C := sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (ih _ (by omega)) (apos ht _).le)
          _ = _ := (sum_mul ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (hs _) hc.le
      have hnn : (N:ℝ)≤(n:ℝ)+1 := by exact_mod_cast (show N≤n+1 by omega)
      rw [b]
      calc
        _ ≤ t/((n:ℝ)+1)*(B*C) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (t*B/((n:ℝ)+1))*C := by ring
        _ ≤ 1*C := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) hc.le
        _ = _ := one_mul _

private lemma b_beyond {t : ℝ} (hr : Real.log 4<t) : ∀ᶠ n in atTop, 1<b t n := by
  obtain ⟨u,hru,hut⟩ := exists_between hr
  have hu : 0<u := lt_trans (Real.log_pos (by norm_num)) hru
  have ht := hu.trans hut
  obtain ⟨c,hc,hl⟩ := a_bounded_away_above_radius hru
  let q := u/t
  have hq : 0<q := div_pos hu ht
  have hq1 : q<1 := (div_lt_one ht).mpr hut
  have hnq := tendsto_self_mul_const_pow_of_abs_lt_one (show |q|<1 by simpa [abs_of_pos hq] using hq1)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have hboth : Tendsto (fun n : ℕ => ((n:ℝ)+1)*q^n) atTop (𝓝 0) := by
    simpa [add_mul] using hnq.add hpow
  have hev := hboth.eventually (Iio_mem_nhds (mul_pos ht hc))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  apply eventually_atTop.mpr
  refine ⟨N+1,?_⟩
  rintro (_|n) hnN
  · omega
  have hn := hN n (by omega)
  change ((n:ℝ)+1)*q^n < t*c at hn
  have hscale : a u n=q^n*a t n := (scale_ratio u t ht n).1
  have hraw : (n:ℝ)+1 < t*a t n := by
    have hle := mul_le_mul_of_nonneg_left (hl n) ht.le
    rw [hscale] at hle
    exact (mul_lt_mul_iff_left₀ (pow_pos hq n)).mp
      (show ((n:ℝ)+1)*q^n < (t*a t n)*q^n by linarith [mul_assoc t (q^n) (a t n)])
  have hsingle : a t n ≤ ∑ j : Fin (n+1),a t j*b t (n-j.val) := by
    have he := single_le_sum (s := (univ : Finset (Fin (n+1)))) (f := fun j : Fin (n+1) => a t j*b t (n-j.val))
      (fun j _ => mul_nonneg (apos ht _).le (bpos ht _).le) (mem_univ (Fin.last n))
    simpa [b] using he
  rw [b]
  calc
    1 < (t*a t n)/((n:ℝ)+1) := (one_lt_div (by positivity)).mpr hraw
    _ = t/((n:ℝ)+1)*a t n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)

private lemma b_inside {t : ℝ} (ht : 0<t) (hr : t<Real.log 4) : ∀ᶠ n in atTop, b t n<1 := by
  obtain ⟨u,htu,hur⟩ := exists_between hr
  have hu := ht.trans htu
  obtain ⟨C,hC,hbound⟩ := b_bounded_below_radius hu hur
  have q0 := (div_pos ht hu).le
  have q1 := (div_lt_one hu).mpr htu
  have hsmall : Tendsto (fun n : ℕ => (t/u)^n*C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const C
  filter_upwards [hsmall.eventually (Iio_mem_nhds zero_lt_one)] with n hn
  exact lt_of_le_of_lt ((scale_ratio t u hu n).2.le.trans
    (mul_le_mul_of_nonneg_left (hbound n) (pow_nonneg q0 n))) hn

/-- Conjecture 13's exponential constant for the logarithmic recurrence. -/
theorem exponential_rate :
    Tendsto (fun n : ℕ => (b 1 n)^((n:ℝ)⁻¹)) atTop (𝓝 (Real.log 4)⁻¹) := by
  have hR : 0<Real.log 4 := Real.log_pos (by norm_num)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : x≤0
    · exact Eventually.of_forall (fun n => lt_of_le_of_lt h (Real.rpow_pos_of_pos (bpos one_pos n) _))
    have xp : 0<x := lt_of_not_ge h
    have hxi : Real.log 4 < x⁻¹ := (lt_inv_comm₀ hR xp).mpr hx
    filter_upwards [b_beyond hxi,eventually_ne_atTop 0] with n hn hn0
    rw [b_scale,inv_pow,←div_eq_inv_mul] at hn
    have hpow := (one_lt_div (pow_pos xp n)).mp hn
    have hroot := Real.rpow_lt_rpow (pow_nonneg xp.le n) hpow
      (show 0<(n:ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast xp.le hn0] at hroot
  · intro x hx
    have xp : 0<x := lt_trans (inv_pos.mpr hR) hx
    have hxi : x⁻¹<Real.log 4 := (inv_lt_comm₀ xp hR).mpr hx
    filter_upwards [b_inside (inv_pos.mpr xp) hxi,eventually_ne_atTop 0] with n hn hn0
    rw [b_scale,inv_pow,←div_eq_inv_mul] at hn
    have hpow := (div_lt_one (pow_pos xp n)).mp hn
    have hroot := Real.rpow_lt_rpow (bpos one_pos n).le hpow
      (show 0<(n:ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast xp.le hn0] at hroot

#print axioms exponential_rate
end SeparatedRises.Analytic
