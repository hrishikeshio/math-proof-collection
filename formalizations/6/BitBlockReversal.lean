import CutBlocks

/-! A binary mask provides an executable form of the same adjacent block
reflection as the interval definition. The scan stops at the first set bit
on either side of the given site. -/

namespace CyclicEndpoints.CutBlocks
variable {t : ℕ}

def cutMask (t mask : ℕ) : Finset (Fin t) :=
  Finset.univ.filter (fun i => mask.testBit i.val)

theorem mask_injective {m n : ℕ} (hm : m<2^t) (hn : n<2^t)
    (eq : cutMask t m=cutMask t n) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<t
  · have h := Finset.ext_iff.mp eq (⟨i,hi⟩ : Fin t)
    apply Bool.eq_iff_iff.mpr
    simpa only [cutMask,Finset.mem_filter,Finset.mem_univ,true_and] using h
  · have pow : 2^t ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hm.trans_le pow),Nat.testBit_lt_two_pow (hn.trans_le pow)]

def lower (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if mask.testBit i then i+1 else lower mask i

def upper (mask : ℕ) : ℕ → ℕ → ℕ
  | 0,i => i
  | r+1,i => if mask.testBit i then i else upper mask r (i+1)

def mirror (t mask i : ℕ) := lower mask i + upper mask (t-i) i - i

private theorem level_lt_at {c : Finset (Fin t)} {i j : Fin (t+1)} {d : Fin t}
    (mem : d∈c) (low : i.val≤d.val) (high : d.val<j.val) : level c i<level c j := by
  have bef : d∉preceding c i := by simp [preceding,low.not_gt]
  have aft : d∈preceding c j := Finset.mem_filter.mpr ⟨mem,high⟩
  have lt : i≤j := show i.val≤j.val by omega
  exact Finset.card_lt_card ((preceding_mono c lt).ssubset_of_ne (fun e => bef (e ▸ aft)))

private theorem no_level_change {c : Finset (Fin t)} (d : Fin t) (no : d∉c) :
    level c d.castSucc=level c d.succ := by
  unfold level
  apply congrArg Finset.card
  ext z
  simp only [preceding,Finset.mem_filter,Fin.val_succ,Fin.val_castSucc]
  constructor
  · exact fun h => ⟨h.1,by omega⟩
  · intro h
    have nv : z.val≠d.val := fun eq => no ((Fin.ext eq : z=d) ▸ h.1)
    exact ⟨h.1,by omega⟩

theorem lower_eq (mask : ℕ) (i : Fin (t+1)) : lower mask i.val=(lo (cutMask t mask) i).val := by
  let c := cutMask t mask
  induction i using Fin.induction with
  | zero =>
    have le := lo_le c 0
    exact (Nat.eq_zero_of_le_zero le).symm
  | succ d ih =>
    change (if mask.testBit d.val then d.val+1 else lower mask d.val) = (lo c d.succ).val
    by_cases bit : mask.testBit d.val=true
    · rw [if_pos bit]
      have mem : d∈c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit⟩
      have le := lo_le c d.succ
      have same := level_lo c d.succ
      change (lo c d.succ).val ≤ d.val+1 at le
      by_contra ne
      have lt := level_lt_at mem (show (lo c d.succ).val ≤ d.val by omega) (show d.val<d.succ.val by simp)
      omega
    · rw [if_neg bit]
      have no : d∉c := fun mem => bit (Finset.mem_filter.mp mem).2
      exact ih.trans (congrArg Fin.val (lo_eq c (no_level_change d no)))

theorem upper_eq (mask : ℕ) (r : ℕ) (i : Fin (t+1)) (endAt : r+i.val=t) :
    upper mask r i.val=(hi (cutMask t mask) i).val := by
  let c := cutMask t mask
  induction r generalizing i with
  | zero =>
    have le := le_hi c i
    have hiBound := (hi c i).isLt
    change i.val ≤ (hi c i).val at le
    change i.val = (hi c i).val
    omega
  | succ r ih =>
    let d : Fin t := ⟨i.val,by omega⟩
    have origin : i=d.castSucc := rfl
    change (if mask.testBit i.val then i.val else upper mask r (i.val+1)) = (hi c i).val
    by_cases bit : mask.testBit i.val=true
    · rw [if_pos bit]
      have mem : d∈c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bit⟩
      have le := le_hi c i
      have same := level_hi c i
      change i.val ≤ (hi c i).val at le
      by_contra ne
      have lt := level_lt_at mem (show i.val ≤ d.val from le_rfl) (show d.val<(hi c i).val by change i.val < _; omega)
      omega
    · rw [if_neg bit]
      have no : d∉c := fun mem => bit (Finset.mem_filter.mp mem).2
      exact (ih d.succ (by change r+(i.val+1)=t; omega)).trans
        (congrArg Fin.val (hi_eq c (no_level_change d no).symm))

theorem mirror_spec (t mask : ℕ) (i : Fin (t+1)) :
    mirror t mask i.val=((perm (cutMask t mask)) i).val := by
  unfold mirror
  rw [lower_eq mask i,upper_eq mask _ i (by have := i.isLt; omega)]
  rfl

end CyclicEndpoints.CutBlocks

#print axioms CyclicEndpoints.CutBlocks.mirror_spec
