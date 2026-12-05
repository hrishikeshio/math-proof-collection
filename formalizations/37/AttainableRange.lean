import RootChoice
import CriticalSupply
import SkewLimit

/-! **All attainable limiting derangement probabilities.**
Hrishikesh Huilgolkar, with AI assistance in Lean formalization.
This resolves the attainable-values follow-up to Vincent Vatter's
Question 4.3, not the classification of classes for which the limit exists. -/
noncomputable section
namespace VatterRange
open VatterBlocks VatterFork VatterLayers VatterSupply VatterCritical Filter
open scoped Topology BigOperators

private theorem interior {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ C : (n : ℕ) → Set (Perm n), IsClass C ∧ (∀ n, (C n).Nonempty) ∧
      Tendsto (proportion C) atTop (𝓝 p) := by
  classical
  have op : 0 < 1-p := by linarith
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5)
    (by norm_num : (4:ℝ)/5 < 1)).eventually (gt_mem_nhds (show 0 < (p/(1-p))/5 by positivity))
  obtain ⟨s,hs,hs'⟩ := (small.and (eventually_ge_atTop 1024)).exists
  let L := s+7
  have hL : 0 < L := by dsimp [L]; omega
  obtain ⟨z,hz0,hz1,root⟩ := critical_root hs'
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hz := (one_div_pos.mpr sp).trans_le hz0
  have hzlt : z < 1 := by linarith
  have overlap : 1 ≤ z*(((s+1:ℕ):ℝ)/(1-z)) := by
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    have a := (div_le_iff₀ sp).mp hz0
    push_cast
    nlinarith
  let T := bounded L
  let initialMass (i : ℕ) := (Nat.card (base s i ∪ T i : Set (Perm i)):ℝ)*z^i
  let Q := ∑ i ∈ Finset.range L, initialMass i
  have bzero : 0 < Nat.card (base s 0 ∪ T 0 : Set (Perm 0)) := by
    obtain ⟨u⟩ := (Nat.card_pos_iff.mp (count_pos (n:=0) hL)).1
    have : Nonempty (base s 0 ∪ T 0 : Set (Perm 0)) := ⟨u.val,Or.inr u.property⟩
    exact Nat.card_pos
  have oneQ : 1 ≤ Q := by
    have v := Finset.single_le_sum (f:=initialMass) (fun _ _ => by dsimp [initialMass]; positivity)
      (Finset.mem_range.mpr hL)
    apply le_trans _ v
    simpa only [initialMass,pow_zero,mul_one,Nat.one_le_cast] using (show 1 ≤ Nat.card (base s 0 ∪ T 0 : Set (Perm 0)) by omega)
  let B (i : ℕ) := (Nat.card (base s (L+i)):ℝ)*z^(L+i)
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num : (4:ℝ)/5 < 1)).mul_left ((4/5:ℝ)^L)
  have bLe (i : ℕ) : B i  ≤  (4/5:ℝ)^L*(4/5:ℝ)^i := by
    rw [←pow_add]
    exact base_upper s (L+i) hz.le hz1.le
  have bs : Summable B := Summable.of_nonneg_of_le (fun _ => by dsimp [B]; positivity) bLe geom.summable
  have bSmall : (∑' i, B i)  ≤  p/(1-p) := by
    have e := bs.tsum_le_tsum bLe geom.summable
    rw [geom.tsum_eq] at e
    norm_num at e
    have v : (4/5:ℝ)^L  ≤  (4/5:ℝ)^s := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [L]; omega)
    linarith
  let target := Q*p/(1-p)
  have bp : (∑' i,B i) ≤ target := bSmall.trans (by
    dsimp [target]
    exact div_le_div_of_nonneg_right (by nlinarith) op.le)
  let x := (target-∑' i,B i)/z^L
  have xp : 0 ≤ x := div_nonneg (sub_nonneg.mpr bp) (pow_nonneg hz.le _)
  obtain ⟨A,hA,eqA,_,hExtra⟩ := arbitrary_tail_weight s L (by rfl) T (bounded_closed _) hz hzlt overlap
    (divergent (N:=L) (J:=s) hL hz hz1.le root) x xp
  have tail : HasSum (fun i => wt A z (L+i)) target := by
    have e := (hExtra.mul_left (z^L)).add bs.hasSum
    have he : z^L*x+(∑' i,B i)=target := by dsimp [x]; field_simp; ring
    rw [he] at e
    apply e.congr_fun
    intro i
    dsimp [B,wt]
    rw [pow_add]; ring
  have pre : ∑ i ∈ Finset.range L, wt A z i = Q := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [wt,initialMass,eqA i (Finset.mem_range.mp hi)]
  have full : HasSum (wt A z) (target+Q) := by
    rw [←pre]
    exact (hasSum_nat_add_iff L).mp (by simpa only [Nat.add_comm] using tail)
  have keep : HasSum (fun k => if L ≤ k then wt A z k else 0) target := by
    have he : ∑ k ∈ Finset.range L, (if L ≤ k then wt A z k else 0)=0 := Finset.sum_eq_zero
      (fun k hk => if_neg (not_le.mpr (Finset.mem_range.mp hk)))
    have ht : HasSum (fun k : ℕ => if L ≤ k+L then wt A z (k+L) else 0) target := by
      simpa only [Nat.le_add_left,if_true,Nat.add_comm] using tail
    have e := (hasSum_nat_add_iff (f:=fun k => if L ≤ k then wt A z k else 0) L).mp ht
    simpa only [he,add_zero] using e
  have qp : 0 < Q := by linarith
  have tp : 0 < target := div_pos (mul_pos qp hp) op
  have den : (∑' k,wt A z k)≠0 := full.tsum_eq.trans_ne (add_pos tp qp).ne'
  have mass := skew_limit hL hz root full.summable den
  rw [keep.tsum_eq,full.tsum_eq] at mass
  have ratio : target/(target+Q)=p := by
    dsimp [target]
    field_simp
    ring
  rw [ratio] at mass
  refine ⟨cls A L,VatterSkew.skewFamily_closed hA (bounded_closed _),?_,mass⟩
  intro n
  obtain ⟨u⟩ := (Nat.card_pos_iff.mp bzero).1
  have a0 : u.val ∈ A 0 := by rw [eqA 0 hL]; exact u.property
  obtain ⟨v⟩ := (Nat.card_pos_iff.mp (count_pos (n:=n-0) hL)).1
  exact ⟨VatterSkew.skew (Nat.zero_le n) u.val v.val,0,Nat.zero_le n,u.val,a0,v.val,v.property,rfl⟩

/-- Exactly the reals in [0,1] are limiting derangement proportions, for hereditary
sets with a nonempty finite slice at every length. -/
theorem attainable_iff (p : ℝ) : p ∈ Set.Icc (0:ℝ) 1 ↔
    ∃ C : (n : ℕ) → Set (Perm n), IsClass C ∧ (∀ n, (C n).Nonempty) ∧
      Tendsto (proportion C) atTop (𝓝 p) := by
  classical
  constructor
  · rintro ⟨h,h'⟩
    rcases h.eq_or_lt with rfl|hp
    · exact ⟨identities,identities_closed,fun n => ⟨Equiv.refl _,rfl⟩,limit_zero⟩
    rcases h'.eq_or_lt with rfl|hp'
    · exact ⟨rotations,rotations_closed,fun n => ⟨Equiv.refl _,0,Or.inl rfl⟩,limit_one⟩
    exact interior hp hp'
  · rintro ⟨C,_,hn,ht⟩
    apply isClosed_Icc.mem_of_tendsto ht
    filter_upwards with n
    have : Nonempty (C n) := Set.nonempty_coe_sort.mpr (hn n)
    have den : 0 < (Nat.card (C n):ℝ) := by exact_mod_cast (Nat.card_pos (α:=C n))
    have le := Nat.card_le_card_of_injective
      (fun p : {π : Perm n // π∈C n ∧ isDer π} => (⟨p.val,p.property.1⟩ : C n))
      (fun _ _ h => Subtype.ext (congrArg (fun v : C n => v.val) h))
    exact ⟨div_nonneg (Nat.cast_nonneg _) den.le,(div_le_one den).mpr (by exact_mod_cast le)⟩

end VatterRange
#print axioms VatterRange.attainable_iff
