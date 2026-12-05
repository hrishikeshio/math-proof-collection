import CollarSplice

/-! The source's two finite cut masks specify ordinary block reversals.
The interval endpoints and the map reversing each interval are computed
from the cuts, with no cycle-counting assumptions. -/

namespace CyclicEndpoints.CutBlocks
open Equiv
variable {t : ℕ} (c : Finset (Fin t))

def preceding (i : Fin (t+1)) := c.filter (fun d => d.val < i.val)
def level (i : Fin (t+1)) := (preceding c i).card

theorem preceding_mono : Monotone (preceding c) := by
  intro i j le d hd
  obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨mem,lt_of_lt_of_le lt le⟩
theorem level_mono : Monotone (level c) := fun _ _ h => Finset.card_le_card (preceding_mono c h)

private def fiber (i : Fin (t+1)) := Finset.univ.filter (fun j => level c j=level c i)
private theorem mem_fiber (i : Fin (t+1)) : i∈fiber c i := by simp [fiber]
private theorem same_fiber {i j : Fin (t+1)} (h : level c i=level c j) : fiber c i=fiber c j := by simp [fiber,h]

def lo (i : Fin (t+1)) := (fiber c i).min' ⟨i,mem_fiber c i⟩
def hi (i : Fin (t+1)) := (fiber c i).max' ⟨i,mem_fiber c i⟩

theorem lo_le (i : Fin (t+1)) : lo c i ≤ i := Finset.min'_le _ _ (mem_fiber c i)
theorem le_hi (i : Fin (t+1)) : i ≤ hi c i := Finset.le_max' _ _ (mem_fiber c i)
theorem level_lo (i : Fin (t+1)) : level c (lo c i)=level c i :=
  (Finset.mem_filter.mp ((fiber c i).min'_mem _)).2
theorem level_hi (i : Fin (t+1)) : level c (hi c i)=level c i :=
  (Finset.mem_filter.mp ((fiber c i).max'_mem _)).2

theorem lo_eq {i j : Fin (t+1)} (eq : level c i=level c j) : lo c i=lo c j := by
  unfold lo
  congr 1
  exact same_fiber c eq

theorem hi_eq {i j : Fin (t+1)} (eq : level c i=level c j) : hi c i=hi c j := by
  unfold hi
  congr 1
  exact same_fiber c eq

def reverse (i : Fin (t+1)) : Fin (t+1) :=
  ⟨(lo c i).val+(hi c i).val-i.val,by
    have left := lo_le c i
    change (lo c i).val ≤ i.val at left
    have := (hi c i).isLt
    omega⟩

theorem level_reverse (i : Fin (t+1)) : level c (reverse c i)=level c i := by
  have l := lo_le c i
  have h := le_hi c i
  change (lo c i).val ≤ i.val at l
  change i.val ≤ (hi c i).val at h
  have bot : lo c i ≤ reverse c i := by change _ ≤ (lo c i).val+(hi c i).val-i.val; omega
  have top : reverse c i ≤ hi c i := by change (lo c i).val+(hi c i).val-i.val ≤ _; omega
  have A := level_mono c bot
  have B := level_mono c top
  rw [level_lo] at A
  rw [level_hi] at B
  exact le_antisymm B A

theorem reverse_twice : Function.Involutive (reverse c) := by
  intro i
  apply Fin.ext
  change (lo c (reverse c i)).val + (hi c (reverse c i)).val - (reverse c i).val = i.val
  rw [lo_eq c (level_reverse c i),hi_eq c (level_reverse c i)]
  have left := lo_le c i
  have right := le_hi c i
  change (lo c i).val ≤ i.val at left
  change i.val ≤ (hi c i).val at right
  change (lo c i).val+(hi c i).val-((lo c i).val+(hi c i).val-i.val)=i.val
  omega

def perm : Perm (Fin (t+1)) := (reverse_twice c).toPerm _

theorem same_or_up {i j : Fin (t+1)} (lt : i<j) :
    reverse c j < reverse c i ↔ level c i=level c j := by
  constructor
  · intro down
    have h := level_mono c down.le
    rw [level_reverse,level_reverse] at h
    exact le_antisymm (level_mono c lt.le) h
  · intro eq
    have right := le_hi c j
    change j.val ≤ (hi c j).val at right
    have ilt : i.val<j.val := lt
    change (lo c j).val+(hi c j).val-j.val < (lo c i).val+(hi c i).val-i.val
    rw [lo_eq c eq,hi_eq c eq]
    omega

theorem avoids : Avoids (Fin.revPerm*perm c) := by
  apply (Collar.avoids_iff_between _).mpr
  intro i j k ij jk h
  change (reverse c i).rev < (reverse c k).rev at h
  change (reverse c i).rev < (reverse c j).rev ∧ (reverse c j).rev < (reverse c k).rev
  have eq := (same_or_up c (ij.trans jk)).mp (Fin.rev_lt_rev.mp h)
  have leI := level_mono c ij.le
  have leJ := level_mono c jk.le
  exact ⟨Fin.rev_lt_rev.mpr ((same_or_up c ij).mpr (by omega)),
    Fin.rev_lt_rev.mpr ((same_or_up c jk).mpr (by omega))⟩

theorem cutoff (d : Fin t) : d∈c ↔ ∀ i, i.val≤d.val → (perm c i).val≤d.val := by
  constructor
  · intro mem i before
    by_contra! after
    have own : d∉preceding c i := by simp [preceding,before.not_gt]
    have other : d∈preceding c (reverse c i) := Finset.mem_filter.mpr ⟨mem,after⟩
    have lt : i ≤ reverse c i := by change i.val ≤ (perm c i).val; omega
    have strict : preceding c i ⊂ preceding c (reverse c i) :=
      (preceding_mono c lt).ssubset_of_ne (fun eq => own (eq ▸ other))
    exact (Finset.card_lt_card strict).ne (level_reverse c i).symm
  · intro good
    by_contra absent
    have eq : level c d.castSucc=level c d.succ := by
      unfold level
      apply congrArg Finset.card
      ext j
      simp only [preceding,Finset.mem_filter,Fin.val_succ,Fin.val_castSucc]
      constructor
      · exact fun h => ⟨h.1,by omega⟩
      · intro h
        have ne : j≠d := fun e => absent (e ▸ h.1)
        have nv : j.val≠d.val := fun e => ne (Fin.ext e)
        exact ⟨h.1,by omega⟩
    have loB : (lo c d.castSucc).val ≤ d.val := lo_le c d.castSucc
    have hiB := le_hi c d.succ
    rw [←hi_eq c eq] at hiB
    have out := good _ loB
    change (lo c (lo c d.castSucc)).val+(hi c (lo c d.castSucc)).val-(lo c d.castSucc).val ≤ d.val at out
    rw [lo_eq c (level_lo c d.castSucc),hi_eq c (level_lo c d.castSucc)] at out
    change d.val+1 ≤ (hi c d.castSucc).val at hiB
    omega

theorem perm_injective : Function.Injective (perm (t:=t)) := by
  intro c e eq
  ext d
  rw [cutoff c d,cutoff e d,eq]

end CyclicEndpoints.CutBlocks

#print axioms CyclicEndpoints.CutBlocks.cutoff
