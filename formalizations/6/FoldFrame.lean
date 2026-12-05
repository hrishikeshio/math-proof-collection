import CorridorWord
import MirrorCells

/-! Choose the first and last paired cell and orient the entire
permutation. Outside the chosen interval, every regular cell has at
most one cut row. In the absence of paired cells use the empty word. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m : ℕ} {p : Perm (Fin (m+1))}

def oriented (p : Perm (Fin (m+1))) (b : Bool) := if b then mirrored p else p

theorem oriented_injective (b : Bool) : Function.Injective (fun p : Perm (Fin (m+1)) => oriented p b) := by
  intro p p' e
  cases b
  · exact e
  · simpa only [oriented,if_true,mirrored_invol] using congrArg mirrored e

theorem oriented_eligible (hp : Eligible p) (rev : Bool) : Eligible (oriented p rev) := by
  cases rev
  · exact hp
  · exact mirrored_eligible p hp

structure Frame (p : Perm (Fin (m+1))) (a w : ℕ) : Prop where
  limit : a+w ≤ m/4
  quiet : outside p (carrier a)=outside p (carrier (a+w))
  unpaired : ∀ j < m/4, j < a ∨ a+w < j → ¬paired p j
  spelling : ∃ ws, weight ws=w ∧ realizes p a ws

theorem exists_frame (hp : Eligible p) : ∃ b a w, Frame (oriented p b) a w := by
  classical
  let S := (Finset.range (m/4)).filter (paired p)
  by_cases nonempty : S.Nonempty
  · let a := S.min' nonempty
    let b := S.max' nonempty
    have mem {j} : j ∈ S ↔ j < m/4 ∧ paired p j := by simp [S]
    have am : a∈S := Finset.min'_mem _ _
    have bm : b∈S := Finset.max'_mem _ _
    obtain ⟨al,ap⟩ := mem.mp am
    obtain ⟨bl,bp⟩ := mem.mp bm
    have ab : a ≤ b := Finset.le_max' _ _ am
    have ends : a+(b-a)=b := by omega
    have absent (j : ℕ) (hj : j < m/4) (outside : j<a ∨ b<j) : ¬paired p j := by
      intro present
      have hS := mem.mpr ⟨hj,present⟩
      have L : a ≤ j := Finset.min'_le _ _ hS
      have R : j ≤ b := Finset.le_max' _ _ hS
      omega
    have help (f : Perm (Fin (m+1))) (vf : Eligible f)
        (same : ∀ j < m/4, paired f j ↔ paired p j)
        (step : boundary f (carrier a+1) ∧ boundary f (m+1-carrier a)) : Frame f a (b-a) := by
      have A := (same a al).mpr ap
      have B := (same b bl).mpr bp
      refine ⟨by omega,?_,?_,corridor_word vf ab bl A B step.1 step.2⟩
      · rw [ends]
        exact quiet_between le_rfl (by unfold carrier; omega) (by omega) (corridor_quiet vf ab bl A B)
      · intro j hj e
        rw [ends] at e
        exact fun marked => absent j hj e ((same j hj).mp marked)
    rcases orient_first p hp al ap with step|step
    · exact ⟨false,a,b-a,help p hp (fun _ _ => Iff.rfl) step⟩
    · exact ⟨true,a,b-a,help (mirrored p) (mirrored_eligible p hp) (fun _ hj => paired_mirrored p hj) step⟩
  · refine ⟨false,0,0,by simp,by rfl,?_,[],by rfl,trivial⟩
    intro j hj _ hjp
    exact nonempty ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hjp⟩⟩

end CyclicEndpoints.Fold
#print axioms CyclicEndpoints.Fold.exists_frame
