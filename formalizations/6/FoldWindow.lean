import FoldParity

/-! A window delimited by genuine block boundaries inherits an actual
standardized permutation and the restriction of the original block reversal. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {m : ℕ} (p : Perm (Fin (m+1)))

structure Window (s L : ℕ) : Prop where
  fit : s+L ≤ m+1
  left : boundary p s
  right : boundary p (s+L)

namespace Window
variable {p} {s L : ℕ} (w : Window p s L)

def site (i : Fin L) : Fin (m+1) := ⟨s+i.val,by have := w.fit; omega⟩

theorem site_strict : StrictMono w.site := fun _ _ lt => Nat.add_lt_add_left lt _

def flip (i : Fin L) : Fin L :=
  ⟨(blockFlip p (w.site i)).val-s,by
    have below := (w.right (w.site i)).mpr (show s+i.val < s+L by omega)
    have above := mt (w.left (w.site i)).mp (show ¬s+i.val < s by omega)
    omega⟩

theorem site_flip (i : Fin L) : w.site (w.flip i) = blockFlip p (w.site i) := by
  apply Fin.ext
  have above := mt (w.left (w.site i)).mp (show ¬s+i.val < s by omega)
  change s+((blockFlip p (w.site i)).val-s)=(blockFlip p (w.site i)).val
  omega

theorem flip_twice (av : Avoids p) : Function.Involutive w.flip := by
  intro i
  apply w.site_strict.injective
  rw [site_flip,site_flip,blockFlip_involutive av]

def perm (av : Avoids p) : Perm (Fin L) := ((w.flip_twice av).toPerm _).trans Fin.revPerm

theorem perm_rev (av : Avoids p) (i : Fin L) : ((w.perm av) i).rev=w.flip i := Fin.rev_rev _

theorem compare (av : Avoids p) (i j : Fin L) :
    w.perm av i < w.perm av j ↔ p (w.site i) < p (w.site j) := by
  change (w.flip i).rev < (w.flip j).rev ↔ _
  rw [Fin.rev_lt_rev,←w.site_strict.lt_iff_lt,site_flip,site_flip]
  exact Fin.rev_lt_rev

theorem avoids (av : Avoids p) : Avoids (w.perm av) := by
  intro i j k ij jk
  obtain ⟨N,M⟩ := av _ _ _ (w.site_strict ij) (w.site_strict jk)
  simpa only [w.compare av] using And.intro N M

private theorem lift_cut {d : ℕ} (hd : d ≤ L)
    (localCut : ∀ i, (w.flip i).val < d ↔ i.val < d) : boundary p (s+d) := by
  intro z
  by_cases lo : z.val < s
  · have l := (w.left z).mpr lo
    exact iff_of_true (by omega) (by omega)
  by_cases hi : s+L ≤ z.val
  · have u := mt (w.right z).mp (not_lt.mpr hi)
    exact iff_of_false (by omega) (by omega)
  let i : Fin L := ⟨z.val-s,by omega⟩
  have e : z = w.site i := Fin.ext (by dsimp [site,i]; omega)
  rw [e,←w.site_flip i]
  change s+(w.flip i).val < s+d ↔ s+i.val < s+d
  simpa only [Nat.add_lt_add_iff_left] using localCut i

theorem prefix_cut (av : Avoids p) {d : ℕ} (hd : d ≤ L)
    (high : ∀ i, i.val < d → L ≤ (w.perm av i).val+d) : boundary p (s+d) := by
  have left (i : Fin L) (lt : i.val < d) : (w.flip i).val < d := by
    have H := high i lt
    change L ≤ L-((w.flip i).val+1)+d at H
    have := (w.flip i).isLt
    omega
  exact w.lift_cut hd (fun i => ⟨fun h => (w.flip_twice av i) ▸ left _ h,left _⟩)

theorem suffix_cut (av : Avoids p) {d : ℕ} (hd : d ≤ L)
    (low : ∀ i, L ≤ i.val+d → (w.perm av i).val < d) : boundary p (s+(L-d)) := by
  have right (i : Fin L) (hi : L-d ≤ i.val) : L-d ≤ (w.flip i).val := by
    have H := low i (by omega)
    change L-((w.flip i).val+1)<d at H
    omega
  apply w.lift_cut (Nat.sub_le _ _)
  intro i
  have fwd := right i
  have rev := right (w.flip i)
  rw [w.flip_twice av i] at rev
  omega

end Window
end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.Window.prefix_cut
