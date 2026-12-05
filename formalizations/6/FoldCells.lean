import FoldRecovery

/-! Pair folded boundary coordinates globally, starting at one. A regular
cell has no mark in either of its two positions. Any two regular cells
carrying cuts on both rows enclose an interval free of folded marks. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m : ℕ} {p : Perm (Fin (m+1))}

theorem outside_equal {a b : ℕ} (ab : a ≤ b) (eq : outside p a=outside p b) :
    past p a=past p b ∧ past p (m+1-a)=past p (m+1-b) := by
  have l := past_mono p ab
  have r := past_mono p (show m+1-b ≤ m+1-a by omega)
  have cardL := Finset.card_le_card l
  have cardR := Finset.card_le_card r
  have maxR := Finset.card_le_card (Finset.filter_subset (fun i : Fin (m+1) => i.val < m+1-a) (markers p))
  change (past p (m+1-a)).card ≤ _ at maxR
  unfold outside at eq
  exact ⟨Finset.eq_of_subset_of_card_le l (by omega),(Finset.eq_of_subset_of_card_le r (by omega)).symm⟩

def carrier (j : ℕ) := 2*j+1

def regular (p : Perm (Fin (m+1))) (j : ℕ) :=
  outside p (carrier j)=outside p (carrier j+2)

def paired (p : Perm (Fin (m+1))) (j : ℕ) :=
  regular p j ∧
  (boundary p (carrier j) ∨ boundary p (carrier j+1)) ∧
  (boundary p (m+1-carrier j) ∨ boundary p (m+1-(carrier j+1)))

theorem quiet_between {a b x y : ℕ} (ab : a ≤ x) (xy : x ≤ y) (yb : y ≤ b)
    (same : outside p a=outside p b) : outside p x=outside p y := by
  have one := outside_mono p ab
  have two := outside_mono p xy
  have three := outside_mono p yb
  omega

theorem parity_same (av : Avoids p) {x y : ℕ} (xy : x ≤ y) (ym : y ≤ m+1)
    (quiet : outside p x=outside p y) :
    (boundary p x → boundary p y → x%2=y%2) ∧
    (boundary p (m+1-x) → boundary p (m+1-y) → (m+1-x)%2=(m+1-y)%2) := by
  obtain ⟨L,R⟩ := outside_equal xy quiet
  constructor
  · intro a b
    rw [boundary_parity p av (xy.trans ym) a,boundary_parity p av ym b,L]
  · intro a b
    rw [boundary_parity p av (Nat.sub_le ..) a,boundary_parity p av (Nat.sub_le ..) b,R]

theorem paired_value (hp : Eligible p) {j : ℕ} (hj : j < m/4) (both : paired p j) :
    outside p (carrier j)=1 := by
  let x := carrier j
  obtain ⟨reg,left,right⟩ := both
  have xm : 2*(x+1) < m+1 := by dsimp [x,carrier]; omega
  have x0 : 0 < x := by dsimp [x,carrier]; omega
  have quiet : outside p x=outside p (x+1) :=
    quiet_between (by omega : x ≤ x) (by omega) (by omega : x+1 ≤ x+2) reg
  obtain ⟨L,R⟩ := outside_equal (by omega : x ≤ x+1) quiet
  apply (staggered_iff_one p hp (by omega : 2*x ≤ m+1)).mp
  change (past p x).card%2 ≠ ((past p (m+1-x)).card+(m+1))%2
  change (boundary p x ∨ boundary p (x+1)) at left
  change (boundary p (m+1-x) ∨ boundary p (m+1-(x+1))) at right
  rcases left with left|left <;> rcases right with right|right
  · exact (no_opposite_cuts p hp.2 x0 (by omega) ⟨left,right⟩).elim
  · have a := boundary_parity p hp.1 (by omega) left
    have b := boundary_parity p hp.1 (Nat.sub_le ..) right
    rw [←R] at b
    omega
  · have a := boundary_parity p hp.1 (by omega) left
    have b := boundary_parity p hp.1 (Nat.sub_le ..) right
    rw [←L] at a
    omega
  · exact (no_opposite_cuts p hp.2 (by omega : 0 < x+1) (by omega) ⟨left,right⟩).elim

theorem corridor_quiet (hp : Eligible p) {i j : ℕ} (ij : i ≤ j) (jm : j < m/4)
    (ei : paired p i) (ej : paired p j) :
    outside p (carrier i)=outside p (carrier j+2) := by
  rw [←ej.1,paired_value hp (ij.trans_lt jm) ei,paired_value hp jm ej]

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.corridor_quiet
