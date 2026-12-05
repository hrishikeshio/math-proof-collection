import FoldCells

/-! Extracting and decoding a complete tile between consecutive regular
paired cells. The opposite orientation is handled by global reflection. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m : ℕ} {p : Perm (Fin (m+1))}

private theorem no_mark_between {a b : ℕ} (same : past p a=past p b)
    (z : Fin (m+1)) (az : a ≤ z.val) (zb : z.val < b) : blockFlip p z ≠ z := by
  intro fixed
  have hit : z∈past p b := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fixed⟩,zb⟩
  rw [←same] at hit
  exact (not_lt_of_ge az) (Finset.mem_filter.mp hit).2

theorem oriented_tile (one : Eligible p) {i j : ℕ} (ij : i < j) (jm : j < m/4)
    (first : paired p i) (last : paired p j)
    (successive : ∀ h, i < h → h < j → ¬paired p h)
    (leftUp : boundary p (carrier i+1)) (rightLow : boundary p (m+1-carrier i)) :
    ∃ l : Letters (j-i), ∀ d ≤ 2*(j-i),
      (boundary p (carrier i+1+d) ↔ ∀ z, z.val < d → 2*(j-i) ≤ (l.val.1 z).val+d) ∧
      (boundary p (m+1-carrier i-d) ↔ ∀ z, 2*(j-i) ≤ z.val+d → (l.val.2 z).val < d) := by
  let x := carrier i
  let X := carrier j
  let L := 2*(j-i)
  let y := m+1-X
  have sep : 2*X < m := by dsimp [X,carrier]; omega
  have dx : x+L=X := by dsimp [x,X,L,carrier]; omega
  have xx : x < X := by dsimp [x,X,carrier]; omega
  have same := corridor_quiet one ij.le jm first last
  change outside p x=outside p (X+2) at same
  have span {a b : ℕ} (lo : x ≤ a) (ord : a ≤ b) (hi : b ≤ X+2) :
      outside p a=outside p b := quiet_between lo ord hi same
  have endL : boundary p (X+1) := by
    rcases last.2.1 with low|up
    · have par := (parity_same one.1 (by omega : x+1 ≤ X) (by omega) (span (by omega) (by omega) (by omega))).1 leftUp low
      dsimp [x,X,carrier] at par
      omega
    · exact up
  have endR : boundary p y := by
    rcases last.2.2 with low|up
    · exact low
    · have par := (parity_same one.1 (by omega : x ≤ X+1) (by omega) (span (by omega) (by omega) (by omega))).2 rightLow up
      dsimp [x,X,carrier] at par sep
      omega
  let w : Window p (x+1) L := ⟨by omega,leftUp,by rwa [show x+1+L=X+1 by omega]⟩
  let z : Window p y L := ⟨by dsimp [y]; omega,endR,by rwa [show y+L=m+1-x by dsimp [y]; omega]⟩
  obtain ⟨pastLeft,pastRight⟩ := outside_equal (by omega : x ≤ X+2) same
  have unL (a : Fin L) : blockFlip p (w.site a) ≠ w.site a := by
    apply no_mark_between pastLeft
    · change x ≤ x+1+a.val; omega
    · change x+1+a.val < X+2; have := a.isLt; omega
  have unR (a : Fin L) : blockFlip p (z.site a) ≠ z.site a := by
    apply no_mark_between pastRight.symm
    · change m+1-(X+2) ≤ y+a.val; dsimp [y]; omega
    · change y+a.val < m+1-x; dsimp [y]; have := a.isLt; omega
  have primitive (d : ℕ) (pos : 0 < d) (short : d < L) :
      ¬(boundary p (x+1+d) ∧ boundary p (y+(L-d))) := by
    rintro ⟨cutL,cutR⟩
    have par := (parity_same one.1 (by omega : x+1 ≤ x+1+d) (by omega)
      (span (by omega) (by omega) (by omega))).1 leftUp cutL
    let h := i+d/2
    have ih : i < h := by dsimp [h]; omega
    have hj : h < j := by dsimp [h,L] at *; omega
    have hc : carrier h=x+d := by dsimp [carrier,x,h]; omega
    apply successive h ih hj
    refine ⟨span ?_ (by omega) ?_,Or.inr ?_,Or.inl ?_⟩
    · rw [hc]; omega
    · rw [hc]; omega
    · rwa [hc,show x+d+1=x+1+d by omega]
    · rwa [hc,show m+1-(x+d)=y+(L-d) by dsimp [y]; omega]
  let tile := segment_letter w z (by dsimp [y]; omega) (by omega) one (by omega) unL unR primitive
  refine ⟨tile,fun d small => ⟨?_,?_⟩⟩
  · exact w.prefix_iff one.1 small
  · change boundary p (m+1-x-d) ↔ _
    rw [show m+1-x-d=y+(L-d) by dsimp [y]; change d ≤ L at small; omega]
    exact z.suffix_iff one.1 small

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.oriented_tile
