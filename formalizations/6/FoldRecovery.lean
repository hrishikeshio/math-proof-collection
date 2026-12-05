import SegmentLetter

/-! Decoding all boundary bits from a letter, and reflecting the entire
permutation to orient the staggered interval. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m : ℕ} (p : Perm (Fin (m+1)))

def mirrored := Fin.revPerm*p*Fin.revPerm

@[simp] theorem mirrored_apply (i : Fin (m+1)) : mirrored p i = (p i.rev).rev := rfl

theorem mirrored_eligible (E : Eligible p) : Eligible (mirrored p) := by
  constructor
  · apply (avoids_iff_between _).mpr
    intro i j k ij jk up
    obtain ⟨l,r⟩ := (avoids_iff_between p).mp E.1 _ _ _ (Fin.rev_lt_rev.mpr jk)
      (Fin.rev_lt_rev.mpr ij) (Fin.rev_lt_rev.mp up)
    exact ⟨Fin.rev_lt_rev.mpr r,Fin.rev_lt_rev.mpr l⟩
  · intro i j
    change (Fin.revPerm*p*Fin.revPerm⁻¹).SameCycle i j
    exact Perm.sameCycle_conj.mpr (E.2 _ _)

theorem boundary_mirrored {x : ℕ} (hx : x ≤ m+1) :
    boundary (mirrored p) x ↔ boundary p (m+1-x) := by
  have step (i : Fin (m+1)) : blockFlip (mirrored p) i = (blockFlip p i.rev).rev := by
    change ((p i.rev).rev).rev = _
    rw [Fin.rev_rev]
    exact (Fin.rev_rev _).symm
  have flip (i : Fin (m+1)) : i.rev.val<x ↔ ¬i.val < m+1-x := by
    change m+1-(i.val+1)<x ↔ ¬i.val < m+1-x
    have := i.isLt
    omega
  constructor
  · intro h i
    have hi := h i.rev
    rw [step,Fin.rev_rev,flip,flip] at hi
    exact not_iff_not.mp hi
  · intro h i
    have lo := h i.rev
    rw [step,flip,show i=i.rev.rev from (Fin.rev_rev _).symm,flip]
    simpa using not_congr lo

theorem Window.prefix_iff {p : Perm (Fin (m+1))} {s L d : ℕ} (w : Window p s L)
    (av : Avoids p) (hd : d ≤ L) :
    boundary p (s+d) ↔ ∀ i, i.val < d → L ≤ (w.perm av i).val+d := by
  refine ⟨?_,w.prefix_cut av hd⟩
  intro cut i below
  have bound := (cut (w.site i)).mpr (show s+i.val<s+d by omega)
  rw [←w.site_flip] at bound
  change s+(w.flip i).val<s+d at bound
  change L ≤ L-((w.flip i).val+1)+d
  have := (w.flip i).isLt
  omega

theorem Window.suffix_iff {p : Perm (Fin (m+1))} {s L d : ℕ} (w : Window p s L)
    (av : Avoids p) (hd : d ≤ L) :
    boundary p (s+(L-d)) ↔ ∀ i, L ≤ i.val+d → (w.perm av i).val < d := by
  refine ⟨?_,w.suffix_cut av hd⟩
  intro cut i below
  have bound := mt (cut (w.site i)).mp (show ¬ s+i.val<s+(L-d) by omega)
  rw [←w.site_flip] at bound
  change ¬ s+(w.flip i).val<s+(L-d) at bound
  change L-((w.flip i).val+1)<d
  have := (w.flip i).isLt
  omega

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.boundary_mirrored
