import DoubleReturns

/-! The finite shifted-product model from §2 of the folded-path argument
injects into the genuine collar alphabet. -/

namespace CyclicEndpoints.Fold
open Equiv Collar

private theorem reverse_rotation (t : ℕ) :
    Fin.revPerm*(finRotate (t+1))⁻¹*Fin.revPerm = finRotate (t+1) := by
  apply Equiv.ext
  intro i
  change ((finRotate (t+1)).symm i.rev).rev=finRotate (t+1) i
  rcases eq_or_ne i (Fin.last t) with rfl|neq
  · rw [Fin.rev_last,finRotate_last]
    have e : (finRotate (t+1)).symm 0=Fin.last t := (finRotate _).symm_apply_eq.mpr finRotate_last.symm
    rw [e,Fin.rev_last]
  · have nzero : i.rev≠0 := by simpa [Fin.rev_ne_iff] using neq
    apply Fin.ext
    rw [coe_finRotate_of_ne_last neq]
    have prev := coe_finRotate_symm_of_ne_zero nzero
    have h := i.isLt
    change t+1-(((finRotate (t+1)).symm i.rev).val+1)=i.val+1
    change ((finRotate (t+1)).symm i.rev).val=(t+1-(i.val+1))-1 at prev
    have := Fin.val_lt_last neq
    omega

/-- An ordered pair of half-sized block reversals. Inputs u,v are
involutions; reflecting their entries recovers the ordinary left and right
avoiding permutations. The cycle test is precisely S*u*v as in the source. -/
def HalfDiagram (t : ℕ) := {uv : Perm (Fin (t+1)) × Perm (Fin (t+1)) //
  Function.Involutive uv.1 ∧ Function.Involutive uv.2 ∧
  Avoids (Fin.revPerm*uv.1) ∧ Avoids (uv.2*Fin.revPerm) ∧
  (∀ d, 0<d → d<t+1 → ¬joint (Fin.revPerm*uv.1) (uv.2*Fin.revPerm) d) ∧
  ∀ i j, (finRotate (t+1)*uv.1*uv.2).SameCycle i j}

noncomputable instance (t : ℕ) : Fintype (HalfDiagram t) := by
  classical unfold HalfDiagram; infer_instance

def doubleDiagram {t : ℕ} (D : HalfDiagram t) : Letters (t+1) := by
  let u := D.val.1
  let v := D.val.2
  let J : Perm (Fin (t+1)) := Fin.revPerm
  let S := finRotate (t+1)
  let a := J*u
  let b := v*J
  have hu := D.property.1
  have hv := D.property.2.1
  have ha := D.property.2.2.1
  have hb := D.property.2.2.2.1
  have nocut := D.property.2.2.2.2.1
  have cy := D.property.2.2.2.2.2
  have ju : J*J=1 := Equiv.ext Fin.rev_rev
  have iu : u⁻¹=u := Equiv.ext (fun i => u.injective (by simpa using (hu i).symm))
  have iv : v⁻¹=v := Equiv.ext (fun i => v.injective (by simpa using (hv i).symm))
  have prodE : b*a*S⁻¹ = (S*u*v)⁻¹ := by
    calc _ = v*(J*J)*u*S⁻¹ := by dsimp [a,b]; group
         _ = _ := by rw [ju,mul_inv_rev,mul_inv_rev,iu,iv]; group
  have prodO : b*S⁻¹*a = v*(S*u*v)*v⁻¹ := by
    calc _ = v*(J*S⁻¹*J)*u := by dsimp [a,b]; group
         _ = _ := by rw [show J*S⁻¹*J=S from reverse_rotation t]; group
  refine ⟨⟨inflate a,inflate b⟩,inflate_avoids ha,inflate_avoids hb,?_,by omega,?_⟩
  · intro d hd ds joint2
    have even := joint_even ds joint2
    have eh : d=2*(d/2) := by omega
    exact nocut (d/2) (by omega) (by omega) ((joint_double a b (d/2)).mp (by simpa only [←eh] using joint2))
  · apply port_doubled_transitive a b
    · rw [prodE]
      exact fun i j => (cy i j).inv
    · rw [prodO]
      intro i j
      exact Perm.sameCycle_conj.mpr (cy _ _)

theorem doubleDiagram_injective {t : ℕ} : Function.Injective (doubleDiagram (t:=t)) := by
  intro M N eq
  have extP (p q : Perm (Fin (t+1))) (same : inflate p=inflate q) : p=q := by
    apply Equiv.ext
    intro i
    have H := congrArg (fun f : Perm (Fin (2*(t+1))) => half (f (pair i 0))) same
    simpa only [inflate_pair,half_pair] using H
  have leq := congrArg (fun o : Letters (t+1) => o.val.1) eq
  have req := congrArg (fun o : Letters (t+1) => o.val.2) eq
  change inflate (Fin.revPerm*M.val.1) = inflate (Fin.revPerm*N.val.1) at leq
  change inflate (M.val.2*Fin.revPerm) = inflate (N.val.2*Fin.revPerm) at req
  exact Subtype.ext (Prod.ext (mul_left_cancel (extP _ _ leq)) (mul_right_cancel (extP _ _ req)))

theorem halfDiagram_card_le (t : ℕ) : Fintype.card (HalfDiagram t) ≤ Fintype.card (Letters (t+1)) :=
  Fintype.card_le_of_injective _ doubleDiagram_injective

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.halfDiagram_card_le
