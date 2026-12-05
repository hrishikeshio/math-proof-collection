import BlockWeights

noncomputable section
namespace VatterCritical
open VatterBlocks VatterRange Filter
open scoped BigOperators Topology

def W (L : ℕ) (A : ℕ → ℕ) (z : ℝ) : ℝ :=
  ∑ i : Fin L, (A (i.val+1):ℝ)*z^(i.val+1)

theorem continuous_W (L : ℕ) (A : ℕ → ℕ) : Continuous (W L A) := by
  unfold W
  fun_prop

private def weight {L} (A : ℕ → ℕ) (z : ℝ) (i : Fin L) : ℝ :=
  (A (i.rev.val+1):ℝ)*z^(i.rev.val+1)

private theorem weight_sum {L} (A : ℕ → ℕ) (z : ℝ) : ∑ i : Fin L, weight A z i = W L A z :=
  Equiv.sum_comp (Fin.revPerm (n:=L)) (fun i : Fin L => (A (i.val+1):ℝ)*z^(i.val+1))

private theorem norm_rec {L} (A B : ℕ → ℕ) (z : ℝ)
    (hr : ∀ n, L ≤ n → B n=∑ i : Fin L, A (i.val+1)*B (n-(i.val+1))) (n : ℕ) :
    (B (n+L):ℝ)*z^(n+L) = ∑ i : Fin L, weight A z i*((B (n+i.val):ℝ)*z^(n+i.val)) := by
  rw [hr (n+L) (by omega),Nat.cast_sum,Finset.sum_mul]
  have rev (f : Fin L → ℝ) : (∑ i, f i)=(∑ i : Fin L, f i.rev) := (Equiv.sum_comp Fin.revPerm f).symm
  rw [rev]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [weight]
  have he : n+L-(i.rev.val+1)=n+i.val := by simp [Fin.val_rev]; omega
  have hex : n+L=i.rev.val+1+(n+i.val) := by simp [Fin.val_rev]; omega
  change (↑(A (i.rev.val+1)*B (n+L-(i.rev.val+1))):ℝ)*z^(n+L) = _
  rw [Nat.cast_mul,he,show z^(n+L)=z^(i.rev.val+1)*z^(n+i.val) from hex ▸ pow_add _ _ _]
  simp only [Fin.val_rev]
  ring

theorem normalized_count {L : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 < z)
    (hroot : W L atomCount z=1) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (blockCount L n:ℝ)*z^n) atTop (𝓝 c) := by
  let u := fun n => (blockCount L n:ℝ)*z^n
  let : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let low := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin L => u i.val)
  let high := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin L => u i.val)
  have hlow : 0 < low := (Finset.lt_inf'_iff _).mpr (by
    intro i _
    dsimp [u]
    exact mul_pos (by exact_mod_cast count_pos (n:=i.val) hL) (pow_pos hz _))
  refine VatterRenewal.renewal_limit hL u (weight atomCount z) ?_ ((weight_sum _ _).trans hroot)
    (norm_rec _ _ z (fun n hn => block_count_rec hL hn)) (L:=low) (U:=high) hlow ?_
  · intro i
    exact mul_pos (by exact_mod_cast atomCount_pos (n:=i.rev.val+1) (by omega)) (pow_pos hz _)
  · intro i hi
    exact ⟨Finset.inf'_le _ (Finset.mem_univ (⟨i,hi⟩:Fin L)),
      Finset.le_sup' (fun i : Fin L => u i.val) (Finset.mem_univ (⟨i,hi⟩:Fin L))⟩

theorem normalized_avoid {L r : ℕ} (hL : 0 < L) (hr : r < L) {z : ℝ} (hz : 0 < z)
    (hroot : W L atomCount z=1) :
    Tendsto (fun n => (Nat.card (SafeBlocks L r n):ℝ)*z^n) atTop (𝓝 0) := by
  let A (j : ℕ) := Nat.card (SafeAtoms r j)
  let B (j : ℕ) := Nat.card (SafeBlocks L r j)
  have hlt : W L A z  <  1 := by
    rw [←hroot]
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast atom_le r (i.val+1)) (pow_nonneg hz.le _)
    · refine ⟨⟨r,hr⟩,Finset.mem_univ _,?_⟩
      exact mul_lt_mul_of_pos_right (by exact_mod_cast atom_lt r) (pow_pos hz _)
  obtain ⟨Z,hZ,wZ⟩ : ∃ Z : ℝ, z < Z ∧ W L A Z < 1 := by
    have e : ∀ᶠ x in 𝓝 z, W L A x < 1 := (continuous_W L A).continuousAt.eventually_lt
      (continuousAt_const (y:=1)) hlt
    exact ((frequently_gt_nhds z).and_eventually e).exists
  have Zp := hz.trans hZ
  let u (n : ℕ) := (B n:ℝ)*Z^n
  let : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let U := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin L => u i.val)
  have hw (i : Fin L) : 0  ≤  weight A Z i := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg Zp.le _)
  have hu (i : ℕ) : 0  ≤  u i := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg Zp.le _)
  have Upos : 0 ≤ U := (hu 0).trans (Finset.le_sup' (fun i : Fin L => u i.val) (Finset.mem_univ (⟨0,hL⟩:Fin L)))
  have bound (n : ℕ) : u n  ≤  U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < L
      · exact Finset.le_sup' (fun i : Fin L => u i.val) (Finset.mem_univ (⟨n,hn⟩:Fin L))
      · have he : n-L+L=n := by omega
        have eq := norm_rec A B Z (fun n hn => safe_rec hL hn) (n-L)
        change u (n-L+L) = _ at eq
        rw [he] at eq
        rw [eq]
        calc _  ≤  ∑ i : Fin L, weight A Z i*U := Finset.sum_le_sum (fun i _ =>
                mul_le_mul_of_nonneg_left (ih _ (by have := i.isLt; omega)) (hw i))
             _ = W L A Z*U := by rw [←Finset.sum_mul,weight_sum]
             _  ≤  U := by nlinarith
  have ratio : z/Z < 1 := (div_lt_one Zp).mpr hZ
  have pos : 0 ≤ z/Z := div_nonneg hz.le Zp.le
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one pos ratio).const_mul U
  rw [mul_zero] at lim
  apply squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.le n)) _ lim
  intro n
  have e := mul_le_mul_of_nonneg_right (bound n) (pow_nonneg pos n)
  change (B n:ℝ)*z^n ≤ U*(z/Z)^n
  calc _ = u n*(z/Z)^n := by
         dsimp [u]
         rw [div_pow]
         field_simp
       _ ≤ _ := e

end VatterCritical
