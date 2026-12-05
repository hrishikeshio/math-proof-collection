import RiseCodes
import MatchingEndpoints

/-! The two involutions associated with an actual 132/213-avoiding
permutation. Its adjacent descents are the boundaries separating the
contiguous blocks. Reflection of the image reverses each block in place.
This is the classical structural interpretation in Huang, §§2,4. -/

namespace CyclicEndpoints
open Equiv
variable {m : ℕ}

def blockFlip (p : Perm (Fin (m+1))) := p.trans Fin.revPerm

def inRun (p : Perm (Fin (m+1))) (i j : Fin (m+1)) : Prop :=
  ∀ t : Fin m, t ∉ rises p → (i≤t.castSucc ↔ j≤t.castSucc)

theorem rise_iff_run {p : Perm (Fin (m+1))} (av : Avoids p) {i j : Fin (m+1)} (ij : i<j) :
    p i<p j ↔ inRun p i j := by
  rw [compare_of_rises av ij]
  constructor
  · intro all t ht
    constructor
    · intro hi
      by_contra h
      have H : t.succ ≤ j := by exact Nat.succ_le_iff.mpr (lt_of_not_ge h)
      exact ht (all t hi H)
    · exact fun hj => ij.le.trans hj
  · intro run t left right
    by_contra he
    have H := (run t he).mp left
    exact (Fin.castSucc_lt_succ : t.castSucc<t.succ).not_ge (right.trans H)

theorem prefix_preserved {p : Perm (Fin (m+1))} (av : Avoids p) (t : Fin m) (cut : t∉rises p)
    (x : Fin (m+1)) : blockFlip p x ≤ t.castSucc ↔ x≤t.castSucc := by
  let f := blockFlip p
  have sep {a b : Fin (m+1)} (ha : a≤t.castSucc) (hb : t.castSucc < b) : f a < f b := by
    change (p a).rev < (p b).rev
    apply Fin.rev_lt_rev.mpr
    have ne := p.injective.ne (ha.trans_lt hb).ne
    apply lt_of_not_ge
    intro H
    have run := (rise_iff_run av (ha.trans_lt hb)).mp (lt_of_le_of_ne H ne)
    exact hb.not_ge ((run t cut).mp ha)
  by_cases left : x≤t.castSucc
  · have H : (Finset.Iic (f x)).map f.symm.toEmbedding ⊆ Finset.Iic t.castSucc := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      have hz' : z≤f x := Finset.mem_Iic.mp hz
      apply Finset.mem_Iic.mpr
      by_contra! e
      have g := sep left e
      exact hz'.not_gt (by simpa using g)
    have hc := Finset.card_le_card H
    simp only [Finset.card_map,Fin.card_Iic,Nat.add_le_add_iff_right] at hc
    exact iff_of_true hc left
  · have H : (Finset.Iic t.castSucc).map f.toEmbedding ⊆ Finset.Iio (f x) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_Iio.mpr (sep (Finset.mem_Iic.mp hz) (lt_of_not_ge left))
    have hc := Finset.card_le_card H
    simp only [Finset.card_map,Fin.card_Iic,Fin.card_Iio] at hc
    exact iff_of_false (not_le_of_gt (show t.castSucc < f x from hc)) left

theorem blockFlip_involutive {p : Perm (Fin (m+1))} (av : Avoids p) :
    Function.Involutive (blockFlip p) := by
  let f := blockFlip p
  have im (i j : Fin (m+1)) : inRun p (f i) (f j) ↔ inRun p i j := by
    unfold inRun
    apply forall_congr'
    intro t
    apply imp_congr_right
    intro ht
    rw [show f i≤t.castSucc ↔ _ from prefix_preserved av t ht i,
        show f j≤t.castSucc ↔ _ from prefix_preserved av t ht j]
  have symm (i j : Fin (m+1)) (H : inRun p i j) : inRun p j i := fun t ht => (H t ht).symm
  have flip (i j : Fin (m+1)) : f i < f j ↔ p j < p i := Fin.rev_lt_rev
  have mono : StrictMono (fun i => f (f i)) := by
    intro i j ij
    rcases lt_or_gt_of_ne (p.injective.ne ij.ne) with up|down
    · have inside := (rise_iff_run av ij).mp up
      have nxt := (rise_iff_run av ((flip j i).mpr up)).mpr (symm _ _ ((im i j).mpr inside))
      exact (flip _ _).mpr nxt
    · have outside : ¬inRun p i j := fun hh => down.not_gt ((rise_iff_run av ij).mpr hh)
      have FI := (flip i j).mpr down
      apply (flip _ _).mpr
      apply lt_of_not_ge
      intro hh
      have ne := p.injective.ne FI.ne
      exact outside ((im i j).mp ((rise_iff_run av FI).mp (lt_of_le_of_ne hh ne)))
  exact fun i => congrFun mono.eq_id i

theorem unmatched_bound {p : Perm (Fin (m+1))} (h : Eligible p) :
    (Finset.univ.filter (fun x : Fin (m+1) => x.rev=x)).card +
      (Finset.univ.filter (fun x => blockFlip p x=x)).card ≤ 2 := by
  apply Matching.fixed_sum_le_two Fin.revPerm (blockFlip p) Fin.rev_rev (blockFlip_involutive h.1)
  have eq : (Fin.revPerm * blockFlip p) = p := Equiv.ext (fun i => Fin.rev_rev (p i))
  simpa only [eq] using h.2

theorem unmatched_count {p : Perm (Fin (m+1))} (h : Eligible p) :
    (Finset.univ.filter (fun x : Fin (m+1) => x.rev=x)).card +
      (Finset.univ.filter (fun x => blockFlip p x=x)).card = 2 := by
  apply Matching.fixed_sum_eq_two Fin.revPerm (blockFlip p) Fin.rev_rev (blockFlip_involutive h.1)
  have eq : (Fin.revPerm * blockFlip p) = p := Equiv.ext (fun i => Fin.rev_rev (p i))
  simpa only [eq] using h.2

end CyclicEndpoints

#print axioms CyclicEndpoints.unmatched_count
