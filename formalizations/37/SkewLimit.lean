import SkewLayers
import BlockCritical
noncomputable section
namespace VatterLayers
open VatterRange VatterBlocks VatterCritical Filter
open scoped BigOperators Topology

def wt (A : Family) (z : ℝ) (k : ℕ) : ℝ := (Nat.card (A k):ℝ)*z^k
private def layerMass (A : Family) (L n k : ℕ) (z : ℝ) (P : Perm n → Prop) : ℝ :=
  if k ≤ n then (Nat.card (Layer A L n k P):ℝ)*z^n else 0

private theorem totalMass {A : Family} {L n : ℕ} {P : Perm n → Prop} (z : ℝ) :
    ∑' k, layerMass A L n k z P = (Nat.card (Selected A L n P):ℝ)*z^n := by
  classical
  rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun k hk => by
    rw [Finset.mem_range] at hk; simp [layerMass,show ¬k ≤ n by omega])]
  rw [by_size,Nat.cast_sum,Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun k => (Nat.card (Layer A L n k P):ℝ)*z^n)]
  apply Finset.sum_congr rfl
  intro i hi
  simp [layerMass,show i ≤ n by have := Finset.mem_range.mp hi; omega]

private theorem scaled {A : Family} {z : ℝ} {n k} (f : ℕ → ℕ) (h : k ≤ n) :
    ((Nat.card (A k)*f (n-k):ℕ):ℝ)*z^n=wt A z k*((f (n-k):ℝ)*z^(n-k)) := by
  rw [Nat.cast_mul, show z^n=z^k*z^(n-k) by rw [←pow_add]; congr 1; omega]
  unfold wt
  ring

/-- For any summable left class, the limiting derangement probability is
the fraction of its critical weight at sizes at least the block bound. -/
theorem skew_limit {A : Family} {L : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 < z)
    (root : W L atomCount z=1) (hs : Summable (wt A z))
    (hpos : (∑' k, wt A z k)≠0) :
    Tendsto (proportion (cls A L)) atTop
      (𝓝 ((∑' k, if L ≤ k then wt A z k else 0)/(∑' k, wt A z k))) := by
  classical
  obtain ⟨c,hc,lim⟩ := normalized_count hL hz root
  obtain ⟨U,hU⟩ := lim.bddAbove_range
  let allMass (n k : ℕ) := layerMass A L n k z (fun _ => True)
  let moveMass (n k : ℕ) := layerMass A L n k z isDer
  have ht (k : ℕ) : Tendsto (allMass · k) atTop (𝓝 (wt A z k*c)) := by
    apply ((lim.comp (tendsto_sub_atTop_nat k)).const_mul (wt A z k)).congr'
    filter_upwards [eventually_ge_atTop (k+2*L)] with n hn
    dsimp [allMass,layerMass,Function.comp_def]
    rw [if_pos (by omega),exact_all hL (by omega) (by omega),scaled (f:=blockCount L) (by omega)]
  have hm (k : ℕ) : Tendsto (moveMass · k) atTop (𝓝 ((if L ≤ k then wt A z k else 0)*c)) := by
    by_cases hk : L ≤ k
    · rw [if_pos hk]
      apply ((lim.comp (tendsto_sub_atTop_nat k)).const_mul (wt A z k)).congr'
      filter_upwards [eventually_ge_atTop (k+2*L+k)] with n hn
      dsimp [moveMass,layerMass,Function.comp_def]
      rw [if_pos (by omega),exact_moving hL (by omega) (by omega) (by omega),safe_all hk,
        scaled (f:=blockCount L) (by omega)]
    · rw [if_neg hk,zero_mul,←mul_zero (wt A z k)]
      apply (((normalized_avoid hL (lt_of_not_ge hk) hz root).comp (tendsto_sub_atTop_nat k)).const_mul _).congr'
      filter_upwards [eventually_ge_atTop (k+2*L+k)] with n hn
      dsimp [moveMass,layerMass,Function.comp_def]
      rw [if_pos (by omega),exact_moving hL (by omega) (by omega) (by omega),
        scaled (f:=fun i => Nat.card (SafeBlocks L k i)) (by omega)]
  have ub (n k : ℕ) (P : Perm n → Prop) : ‖layerMass A L n k z P‖  ≤  wt A z k*U := by
    have pos : 0 ≤ wt A z k := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.le _)
    have CU (i : ℕ) : (blockCount L i:ℝ)*z^i  ≤  U := hU (Set.mem_range_self i)
    have Upos : 0 ≤ U := (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.le 0)).trans (CU 0)
    by_cases hk : k ≤ n
    · rw [layerMass,if_pos hk,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      calc _  ≤  ((Nat.card (A k)*blockCount L (n-k):ℕ):ℝ)*z^n :=
               mul_le_mul_of_nonneg_right (by exact_mod_cast layer_le (P:=P) hk) (pow_nonneg hz.le _)
           _ = _ := scaled _ hk
           _  ≤  _ := mul_le_mul_of_nonneg_left (CU _) pos
    · simpa [layerMass,hk] using mul_nonneg pos Upos
  have q := VatterWeight.transfer (hs.mul_right U) ht hm
    (Eventually.of_forall (fun n k => ub n k (fun _ => True)))
    (Eventually.of_forall (fun n k => ub n k isDer))
    (by rw [tsum_mul_right]; exact mul_ne_zero hpos hc.ne')
  simp only [tsum_mul_right,mul_div_mul_right _ _ hc.ne'] at q
  apply q.congr'
  filter_upwards with n
  change (∑' k,layerMass A L n k z isDer)/(∑' k,layerMass A L n k z (fun _ => True))=_
  rw [totalMass,totalMass,mul_div_mul_right _ _ (pow_ne_zero n hz.ne')]
  unfold proportion
  congr 1
  · congr 1
    apply Nat.card_congr
    exact { toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
            invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  · congr 1
    exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))

end VatterLayers
