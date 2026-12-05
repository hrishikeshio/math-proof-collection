import CutBlocks
import ShiftedDiagram
import FoldReduction

/-! The only finite numerical input needed for Question 4.13 can be
given in the paper's exact cut-set model: disjoint cuts of the line and
a transitive shifted product of their block reversals. -/

namespace CyclicEndpoints.Fold
open Equiv Collar

def MaskDiagram (t : ℕ) := {ab : Finset (Fin t) × Finset (Fin t) //
  Disjoint ab.1 ab.2 ∧ ∀ i j, (finRotate (t+1)*CutBlocks.perm ab.1*CutBlocks.perm ab.2).SameCycle i j}

noncomputable instance (t : ℕ) : Fintype (MaskDiagram t) := by
  classical unfold MaskDiagram; infer_instance

def toHalf {t : ℕ} (D : MaskDiagram t) : HalfDiagram t := by
  let u := CutBlocks.perm D.val.1
  let v := CutBlocks.perm D.val.2
  refine ⟨⟨u,v⟩,CutBlocks.reverse_twice _,CutBlocks.reverse_twice _,CutBlocks.avoids _,?_,?_,D.property.2⟩
  · have hv : Function.Involutive v := CutBlocks.reverse_twice D.val.2
    have iv : v⁻¹=v := Equiv.ext (fun i => v.injective (by simpa using (hv i).symm))
    have e : (Fin.revPerm*v)⁻¹ = v*Fin.revPerm := by rw [mul_inv_rev,iv]; rfl
    exact e ▸ avoids_inverse (CutBlocks.avoids D.val.2)
  · intro d pos small h
    let j : Fin t := ⟨d-1,by omega⟩
    have disj : j∈D.val.1 → j∈D.val.2 → False := fun h₁ h₂ => (Finset.disjoint_left.mp D.property.1) h₁ h₂
    apply disj
    · apply (CutBlocks.cutoff D.val.1 j).mpr
      intro i hi
      have it : i.val < d := by dsimp [j] at hi; omega
      have val := h.1 i it
      change t+1 ≤ t+1-((u i).val+1)+d at val
      have sz := (u i).isLt
      change (u i).val ≤ d-1
      omega
    · apply (CutBlocks.cutoff D.val.2 j).mpr
      intro i hi
      have r : t+1 ≤ i.rev.val+d := by
        change t+1 ≤ (t+1-(i.val+1))+d
        dsimp [j] at hi
        have := i.isLt
        omega
      have val := h.2 i.rev r
      change (v i.rev.rev).val < d at val
      rw [Fin.rev_rev] at val
      change (v i).val ≤ d-1
      omega

theorem toHalf_injective {t : ℕ} : Function.Injective (toHalf (t:=t)) := by
  intro L R e
  apply Subtype.ext
  exact Prod.ext (CutBlocks.perm_injective (congrArg (fun h : HalfDiagram t => h.val.1) e))
    (CutBlocks.perm_injective (congrArg (fun h : HalfDiagram t => h.val.2) e))

/-- A direct finite combinatorial bridge from the distinct cut pairs to
actual larger permutations, for every half-size. -/
theorem mask_card_le (t : ℕ) : Fintype.card (MaskDiagram t) ≤ h (t+1) :=
  (Fintype.card_le_of_injective _ toHalf_injective).trans (halfDiagram_card_le t)

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.mask_card_le
