import FoldCells

/-! Reflection preserves marker counts in folded cells, and interchanges
the two possible orientations of a doubly cut regular cell. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {m : ℕ} (p : Perm (Fin (m+1)))

theorem mirrored_invol : mirrored (mirrored p)=p := by
  ext i
  simp

private theorem mark_reflected (z : Fin (m+1)) :
    z.rev ∈ markers (mirrored p) ↔ z ∈ markers p := by
  simp only [markers,Finset.mem_filter,Finset.mem_univ,true_and]
  change ((p z.rev.rev).rev).rev=z.rev ↔ (p z).rev=z
  simp only [Fin.rev_rev]
  exact ⟨fun h => by rw [h,Fin.rev_rev],fun h => by simpa only [Fin.rev_rev] using congrArg Fin.rev h⟩

theorem reflected_left (x : ℕ) (cap : x ≤ m+1) :
    (past (mirrored p) x).card = (markers p).card-(past p (m+1-x)).card := by
  classical
  let e : Fin (m+1) ↪ Fin (m+1) := Fin.revPerm.toEmbedding
  have eq : (markers p \ past p (m+1-x)).map e=past (mirrored p) x := by
    ext z
    have revval : z.rev.val=m+1-(z.val+1) := rfl
    have mk := mark_reflected p z.rev
    simp only [Fin.rev_rev] at mk
    constructor
    · intro H
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp H
      obtain ⟨mky,prev⟩ := Finset.mem_sdiff.mp hy
      have yz : ¬ y.val < m+1-x := fun h => prev (Finset.mem_filter.mpr ⟨mky,h⟩)
      apply Finset.mem_filter.mpr
      refine ⟨(mark_reflected p y).mpr mky,?_⟩
      change m+1-(y.val+1)<x
      have := y.isLt; omega
    · intro H
      obtain ⟨mz,less⟩ := Finset.mem_filter.mp H
      apply Finset.mem_map.mpr
      refine ⟨z.rev,Finset.mem_sdiff.mpr ⟨mk.mp mz,?_⟩,Fin.rev_rev z⟩
      intro pastz
      have h := (Finset.mem_filter.mp pastz).2
      omega
  rw [←eq,Finset.card_map,Finset.card_sdiff_of_subset]
  exact Finset.filter_subset _ _

theorem outside_mirrored {x : ℕ} (cap : x ≤ m+1) :
    outside (mirrored p) x=outside p x := by
  have all (a : Perm (Fin (m+1))) : past a (m+1)=markers a :=
    Finset.filter_true_of_mem (fun i _ => i.isLt)
  have zero : past p 0=∅ := by ext; simp [past]
  have count := reflected_left p (m+1) le_rfl
  rw [all,Nat.sub_self,zero,Finset.card_empty,Nat.sub_zero] at count
  have other := reflected_left p (m+1-x) (Nat.sub_le ..)
  rw [show m+1-(m+1-x)=x by omega] at other
  have sub := Finset.card_le_card (Finset.filter_subset (fun z : Fin (m+1) => z.val<x) (markers p))
  change (past p x).card ≤ (markers p).card at sub
  unfold outside
  rw [reflected_left p x cap,count,other]
  omega

theorem paired_mirrored {j : ℕ} (hj : j < m/4) : paired (mirrored p) j ↔ paired p j := by
  have h : carrier j+2 ≤ m+1 := by unfold carrier; omega
  simp only [paired,regular,outside_mirrored p (show carrier j ≤ m+1 by omega),outside_mirrored p h,
    boundary_mirrored p (show carrier j ≤ m+1 by omega),boundary_mirrored p (show carrier j+1 ≤ m+1 by omega),
    boundary_mirrored p (Nat.sub_le ..),show m+1-(m+1-carrier j)=carrier j by omega,
    show m+1-(m+1-(carrier j+1))=carrier j+1 by omega]
  tauto

theorem orient_first (one : Eligible p) {i : ℕ} (hi : i < m/4) (e : paired p i) :
    (boundary p (carrier i+1) ∧ boundary p (m+1-carrier i)) ∨
    (boundary (mirrored p) (carrier i+1) ∧ boundary (mirrored p) (m+1-carrier i)) := by
  have v : 0 < carrier i := by unfold carrier; omega
  have cap : 2*(carrier i+1) < m+1 := by unfold carrier; omega
  rw [boundary_mirrored p (by omega),boundary_mirrored p (Nat.sub_le ..),
    show m+1-(m+1-carrier i)=carrier i by omega]
  rcases e.2.1 with lo|up <;> rcases e.2.2 with rlo|rup
  · exact (no_opposite_cuts p one.2 v (by omega) ⟨lo,rlo⟩).elim
  · exact Or.inr ⟨rup,lo⟩
  · exact Or.inl ⟨up,rlo⟩
  · exact (no_opposite_cuts p one.2 (by omega) cap ⟨up,rup⟩).elim

end CyclicEndpoints.Fold
#print axioms CyclicEndpoints.Fold.paired_mirrored
