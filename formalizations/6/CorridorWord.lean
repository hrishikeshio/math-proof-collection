import CorridorTile
import FringeCodes

/-! A single ordered word of genuine collars recovers every complete
folded boundary cell from the first paired cut to the last paired cut. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m : ℕ} {p p' : Perm (Fin (m+1))}

def TileSpec (p : Perm (Fin (m+1))) (i : ℕ) (t : Tile) : Prop :=
  ¬boundary p (carrier i) ∧ ∀ d ≤ 2*(t.1+1),
    (boundary p (carrier i+1+d) ↔ ∀ z, z.val < d → 2*(t.1+1) ≤ (t.2.val.1 z).val+d) ∧
    (boundary p (m+1-carrier i-d) ↔ ∀ z, 2*(t.1+1) ≤ z.val+d → (t.2.val.2 z).val < d)

def realizes (p : Perm (Fin (m+1))) (i : ℕ) : List Tile → Prop
  | [] => True
  | t::ws => TileSpec p i t ∧ realizes p (i+(t.1+1)) ws

def agreeAt (p p' : Perm (Fin (m+1))) (j : ℕ) : Prop :=
  ∀ d ≤ 1, (boundary p (carrier j+d) ↔ boundary p' (carrier j+d)) ∧
    (boundary p (m+1-(carrier j+d)) ↔ boundary p' (m+1-(carrier j+d)))

theorem spec_agree {i j : ℕ} {t : Tile} (lo : i ≤ j) (hi : j < i+(t.1+1))
    (a : TileSpec p i t) (b : TileSpec p' i t) : agreeAt p p' j := by
  intro e bound
  have g : carrier j=carrier i+2*(j-i) := by unfold carrier; omega
  rw [g]
  constructor
  · by_cases zero : 2*(j-i)+e=0
    · have eq : carrier i+2*(j-i)+e=carrier i := by omega
      rw [eq]
      exact iff_of_false a.1 b.1
    · let d := 2*(j-i)+e-1
      have eq : carrier i+2*(j-i)+e=carrier i+1+d := by dsimp [d]; omega
      have cap : d ≤ 2*(t.1+1) := by dsimp [d]; omega
      rw [eq]
      exact ((a.2 d cap).1).trans ((b.2 d cap).1).symm
  · let d := 2*(j-i)+e
    have eq : m+1-(carrier i+2*(j-i)+e)=m+1-carrier i-d := by dsimp [d]; omega
    have cap : d ≤ 2*(t.1+1) := by dsimp [d]; omega
    rw [eq]
    exact ((a.2 d cap).2).trans ((b.2 d cap).2).symm

theorem realizes_agree (ws : List Tile) {i j : ℕ} (lo : i ≤ j) (hi : j < i+weight ws)
    (a : realizes p i ws) (b : realizes p' i ws) : agreeAt p p' j := by
  induction ws generalizing i with
  | nil => simp [weight] at hi; omega
  | cons t ws ih =>
    obtain ⟨left,rest⟩ := a
    obtain ⟨left',rest'⟩ := b
    by_cases early : j < i+(t.1+1)
    · exact spec_agree lo early left left'
    · apply ih (by omega) _ rest rest'
      simp only [weight] at hi
      omega

theorem reaches_next (one : Eligible p) {i j : ℕ} (ij : i ≤ j) (jm : j < m/4)
    (first : paired p i) (last : paired p j)
    (leftUp : boundary p (carrier i+1)) (rightLow : boundary p (m+1-carrier i)) :
    boundary p (carrier j+1) ∧ boundary p (m+1-carrier j) := by
  by_cases same : i=j
  · subst j; exact ⟨leftUp,rightLow⟩
  have ord : i<j := by omega
  have quiet := corridor_quiet one ij jm first last
  have span {a b : ℕ} (lo : carrier i ≤ a) (ord : a ≤ b) (hi : b ≤ carrier j+2) :
      outside p a=outside p b := quiet_between lo ord hi quiet
  constructor
  · rcases last.2.1 with low|up
    · have par := (parity_same one.1 (by unfold carrier; omega : carrier i+1 ≤ carrier j)
        (by unfold carrier; omega) (span (by omega) (by unfold carrier; omega) (by omega))).1 leftUp low
      unfold carrier at par; omega
    · exact up
  · rcases last.2.2 with low|up
    · exact low
    · have par := (parity_same one.1 (by unfold carrier; omega : carrier i ≤ carrier j+1)
        (by unfold carrier; omega) (span (by omega) (by unfold carrier; omega) (by omega))).2 rightLow up
      unfold carrier at par; omega

theorem corridor_word (one : Eligible p) {i j : ℕ} (ij : i ≤ j) (jm : j < m/4)
    (first : paired p i) (last : paired p j)
    (leftUp : boundary p (carrier i+1)) (rightLow : boundary p (m+1-carrier i)) :
    ∃ ws, weight ws=j-i ∧ realizes p i ws := by
  classical
  by_cases equal : i=j
  · exact ⟨[],by simp [weight,equal],trivial⟩
  have positive : i<j := by omega
  let prop (b : ℕ) := i<b ∧ paired p b
  have witness : ∃ b, prop b := ⟨j,positive,last⟩
  let b := Nat.find witness
  have f : prop b := Nat.find_spec witness
  have ib := f.1
  have bj : b ≤ j := Nat.find_min' witness ⟨positive,last⟩
  have successive (h : ℕ) (ih : i<h) (hb : h<b) : ¬paired p h :=
    fun ph => (Nat.find_min witness hb) ⟨ih,ph⟩
  have tileExists := oriented_tile one ib (bj.trans_lt jm) first f.2 successive leftUp rightLow
  obtain ⟨up,low⟩ := reaches_next one ib.le (bj.trans_lt jm) first f.2 leftUp rightLow
  obtain ⟨ws,w,rw'⟩ := corridor_word one bj jm f.2 last up low
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b-i ≠ 0 by omega)
  rw [hk] at tileExists
  obtain ⟨l,decode⟩ := tileExists
  let t : Tile := ⟨k,l⟩
  have add : i+(k+1)=b := by omega
  refine ⟨t::ws,?_,?_,?_⟩
  · change (k+1)+weight ws=j-i; omega
  · constructor
    · exact fun cut => (no_opposite_cuts p one.2 (by unfold carrier; omega : 0 < carrier i)
        (by unfold carrier; omega)) ⟨cut,rightLow⟩
    · exact decode
  · change realizes p (i+(k+1)) ws
    rwa [add]
termination_by j-i
decreasing_by omega

end CyclicEndpoints.Fold
#print axioms CyclicEndpoints.Fold.corridor_word
