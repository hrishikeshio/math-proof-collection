import Reservoir
import BlockCritical
noncomputable section
namespace VatterSupply
open VatterBlocks VatterRange VatterFork VatterCritical Filter
open scoped BigOperators Topology

theorem base_upper (J n : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/5) :
    (Nat.card (base J n):ℝ)*z^n  ≤  (4/5:ℝ)^n := by
  calc _  ≤  (4:ℝ)^n*z^n := mul_le_mul_of_nonneg_right (by exact_mod_cast base_card J n) (pow_nonneg hz _)
       _ = (4*z)^n := (mul_pow _ _ _).symm
       _  ≤  _ := pow_le_pow_left₀ (by positivity) (by linarith) _

theorem divergent {L N J : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/5)
    (root : W L atomCount z=1) :
    Tendsto (fun k => ∑ i ∈ Finset.range k, (added J (bounded L) (N+i):ℝ)*z^i) atTop atTop := by
  obtain ⟨c,hc,lim⟩ := normalized_count hL hz root
  have b0 : Tendsto (fun n => (Nat.card (base J n):ℝ)*z^n) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun n => base_upper J n hz.le hz')
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have dif := lim.sub b0
  rw [sub_zero] at dif
  have inc (n : ℕ) : (blockCount L n:ℝ)  ≤  Nat.card (base J n)+(added J (bounded L) n:ℝ) := by
    have eq := VatterFork.union_count (base J n) (bounded L n)
    have le := Nat.card_le_card_of_injective (fun x : bounded L n =>
      (⟨x.val,Or.inr x.property⟩ : (base J n ∪ bounded L n : Set (Perm n)))) (fun _ _ h => Subtype.ext (congrArg (fun y : (base J n ∪ bounded L n : Set (Perm n)) => y.val) h))
    rw [eq] at le
    exact_mod_cast le
  have eventual : ∀ᶠ i : ℕ in atTop, c/2  ≤  (added J (bounded L) (N+i):ℝ)*z^i := by
    have d := (dif.eventually (lt_mem_nhds (show c/2 < c by linarith)))
    rw [Filter.eventually_atTop] at d ⊢
    obtain ⟨K,hK⟩ := d
    refine ⟨K,fun i hi => ?_⟩
    have e := hK (N+i) (by omega)
    change c/2 < (blockCount L (N+i):ℝ)*z^(N+i)-(Nat.card (base J (N+i)):ℝ)*z^(N+i) at e
    have b := mul_le_mul_of_nonneg_right (inc (N+i)) (pow_nonneg hz.le (N+i))
    have p : z^(N+i)  ≤  z^i := pow_le_pow_of_le_one hz.le (by linarith) (by omega)
    have d' := mul_le_mul_of_nonneg_left p (show 0 ≤ (added J (bounded L) (N+i):ℝ) by positivity)
    linarith
  obtain ⟨K,hK⟩ := eventually_atTop.mp eventual
  let g (i : ℕ) := (added J (bounded L) (N+i):ℝ)*z^i
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨v,hv⟩ := exists_nat_gt (M/(c/2))
  filter_upwards [eventually_ge_atTop (K+v)] with n hn
  have b := Finset.sum_le_sum (s:=Finset.range (n-K)) (fun j _ => hK (K+j) (by omega))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
  change M ≤ ∑ i ∈ Finset.range n, g i
  rw [show n=K+(n-K) by omega,Finset.sum_range_add]
  have init : 0 ≤ ∑ i ∈ Finset.range K, g i := Finset.sum_nonneg (fun _ _ => by dsimp [g]; positivity)
  have ve' : (v:ℝ)  ≤  ((n-K:ℕ):ℝ) := by exact_mod_cast (show v ≤ n-K by omega)
  have vv := (div_lt_iff₀ (show 0 < c/2 by linarith)).mp hv
  change ((n-K:ℕ):ℝ)*(c/2)  ≤  ∑ i ∈ Finset.range (n-K), g (K+i) at b
  linarith [mul_le_mul_of_nonneg_right ve' (show 0 ≤ c/2 by linarith)]

end VatterSupply
