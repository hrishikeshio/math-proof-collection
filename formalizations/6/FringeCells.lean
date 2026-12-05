import CorridorWord

/-! Outside the extracted corridor, a regular cell that is not doubly
cut needs only one ternary symbol; marked cells carry their four bits. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {m : ℕ} {p p' : Perm (Fin (m+1))}

def radius (z : Fin (m+1)) := min z.val (m-z.val)
def homeCell (z : Fin (m+1)) := (radius z-1)/2
abbrev Quad := Fin 2 → Bool × Bool
noncomputable def quad (p : Perm (Fin (m+1))) (j : ℕ) : Quad := by
  classical exact fun e => (decide (boundary p (carrier j+e.val)),decide (boundary p (m+1-(carrier j+e.val))))

theorem agree_of_quad {j : ℕ} (e : quad p j=quad p' j) : agreeAt p p' j := by
  classical
  intro d lim
  have H := congrFun e (⟨d,by omega⟩ : Fin 2)
  have L := congrArg Prod.fst H
  have R := congrArg Prod.snd H
  exact ⟨by simpa [quad] using L,by simpa [quad] using R⟩

theorem quiet_marks {a b : ℕ} (ab : a ≤ b)
    (quiet : outside p a=outside p b) (z : Fin (m+1)) (mark : z ∈ markers p) :
    radius z < a ∨ b ≤ radius z := by
  obtain ⟨left,right⟩ := outside_equal ab quiet
  by_contra! bad
  unfold radius at bad
  have zcap := z.isLt
  by_cases near : z.val ≤ m-z.val
  · rw [min_eq_left near] at bad
    have inc : z ∈ past p b := Finset.mem_filter.mpr ⟨mark,bad.2⟩
    rw [←left] at inc
    exact (not_lt_of_ge bad.1) (Finset.mem_filter.mp inc).2
  · rw [min_eq_right (by omega)] at bad
    have inc : z ∈ past p (m+1-a) := Finset.mem_filter.mpr ⟨mark,by omega⟩
    rw [right] at inc
    have := (Finset.mem_filter.mp inc).2
    omega

theorem irregular_has_mark {j : ℕ} (hj : j < m/4) (bad : ¬regular p j) :
    ∃ z ∈ markers p, homeCell z=j := by
  classical
  let x := carrier j
  have xm : 2*(x+1) < m+1 := by dsimp [x,carrier]; omega
  by_contra! none
  have avoid (z : Fin (m+1)) (mem : z∈markers p) : radius z < x ∨ x+2 ≤ radius z := by
    have H := none z mem
    dsimp [homeCell] at H
    dsimp [x,carrier]
    omega
  apply bad
  change outside p x=outside p (x+2)
  have left : past p x=past p (x+2) := by
    ext z
    simp only [past,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1,by omega⟩
    · rintro ⟨hm,hz⟩
      obtain H|H := avoid z hm <;> unfold radius at H <;> exact ⟨hm,by omega⟩
  have right : past p (m+1-x)=past p (m+1-(x+2)) := by
    ext z
    simp only [past,Finset.mem_filter]
    constructor
    · rintro ⟨hm,hz⟩
      obtain H|H := avoid z hm <;> unfold radius at H <;> exact ⟨hm,by omega⟩
    · exact fun h => ⟨h.1,by omega⟩
  unfold outside
  rw [left,right]

def hasLeft (p : Perm (Fin (m+1))) (j : ℕ) := ∃ d ≤ 1, boundary p (carrier j+d)
def hasRight (p : Perm (Fin (m+1))) (j : ℕ) := ∃ d ≤ 1, boundary p (m+1-(carrier j+d))

theorem pair_iff {j : ℕ} : paired p j ↔ regular p j ∧ hasLeft p j ∧ hasRight p j := by
  have ranges (f : ℕ → Prop) : (∃ d ≤ 1,f d) ↔ f 0 ∨ f 1 := by
    constructor
    · rintro ⟨d,lim,v⟩; interval_cases d <;> tauto
    · rintro (h|h); exact ⟨0,by decide,h⟩; exact ⟨1,by decide,h⟩
  simp [paired,hasLeft,hasRight,ranges]

noncomputable def ternary (p : Perm (Fin (m+1))) (j : ℕ) : Fin 3 := by
  classical exact if hasLeft p j then 1 else if hasRight p j then 2 else 0

theorem ternary_agree {j : ℕ} (va : Avoids p) (vb : Avoids p') (hj : j < m/4)
    (marks : markers p=markers p') (ra : regular p j) (na : ¬paired p j) (nb : ¬paired p' j)
    (eq : ternary p j=ternary p' j) : agreeAt p p' j := by
  classical
  have prev (x : ℕ) : past p x=past p' x := by simp [past,marks]
  have out (x : ℕ) : outside p x=outside p' x := by simp [outside,prev,marks]
  have rb : regular p' j := by simpa only [regular,←out] using ra
  rw [pair_iff] at na nb
  have sides : (hasLeft p j ↔ hasLeft p' j) ∧ (hasRight p j ↔ hasRight p' j) := by
    by_cases ap : hasLeft p j <;> by_cases bp : hasLeft p' j <;>
      by_cases ar : hasRight p j <;> by_cases br : hasRight p' j <;>
      simp_all [ternary]
  let x := carrier j
  have cap : x+2 ≤ m+1 := by dsimp [x,carrier]; omega
  have qu {d e : ℕ} (hd : d ≤ 1) (he : e ≤ 1) :
      past p (x+d)=past p (x+e) ∧ past p (m+1-(x+d))=past p (m+1-(x+e)) := by
    have P (u : ℕ) (hu : u ≤ 1) := outside_equal (p:=p) (by omega : x ≤ x+u)
      (quiet_between (by omega : x ≤ x) (by omega) (by omega : x+u ≤ x+2) ra)
    exact ⟨(P d hd).1.symm.trans (P e he).1,(P d hd).2.symm.trans (P e he).2⟩
  have left {d e : ℕ} (hd : d ≤ 1) (he : e ≤ 1) (a : boundary p (x+d)) (b : boundary p' (x+e)) : d=e := by
    have P := boundary_parity p va (by omega) a
    have Q := boundary_parity p' vb (by omega) b
    rw [←prev] at Q
    rw [(qu hd he).1] at P
    omega
  have right {d e : ℕ} (hd : d ≤ 1) (he : e ≤ 1) (a : boundary p (m+1-(x+d))) (b : boundary p' (m+1-(x+e))) : d=e := by
    have P := boundary_parity p va (Nat.sub_le ..) a
    have Q := boundary_parity p' vb (Nat.sub_le ..) b
    rw [←prev] at Q
    rw [(qu hd he).2] at P
    omega
  intro d hd
  constructor <;> constructor
  · intro a
    obtain ⟨e,he,b⟩ := sides.1.mp ⟨d,hd,a⟩
    simpa only [left hd he a b] using b
  · intro b
    obtain ⟨e,he,a⟩ := sides.1.mpr ⟨d,hd,b⟩
    simpa only [left he hd a b] using a
  · intro a
    obtain ⟨e,he,b⟩ := sides.2.mp ⟨d,hd,a⟩
    simpa only [right hd he a b] using b
  · intro b
    obtain ⟨e,he,a⟩ := sides.2.mpr ⟨d,hd,b⟩
    simpa only [right he hd a b] using a

end CyclicEndpoints.Fold
#print axioms CyclicEndpoints.Fold.ternary_agree
