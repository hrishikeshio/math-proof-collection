import FoldedSegment
import CollarLanguage

/-! On the folded rows, the product of the local matchings is exactly
the return map used in the lower-bound construction. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {L : ℕ} (a b : Perm (Fin L))

private def leftMatch : Fin (L+1) → Fin (L+1) :=
  Fin.cases 0 (fun i => (a i).rev.succ)

private def rightMatch : Fin (L+1) → Fin (L+1) :=
  Fin.lastCases (Fin.last L) (fun i => (b i.rev).castSucc)

private theorem right_left (hL : 0 < L) (z : Fin (L+1)) :
    rightMatch b (leftMatch a z) = port a b hL z := by
  induction z using Fin.cases with
  | zero =>
    let idx : Fin L := ⟨0,hL⟩
    change rightMatch b idx.castSucc = _
    rw [rightMatch,Fin.lastCases_castSucc]
    apply congrArg Fin.castSucc
    apply congrArg b
    rfl
  | succ i =>
    change rightMatch b (a i).rev.succ = _
    by_cases hz : (a i).val=0
    · have e : (a i).rev.succ=Fin.last L := Fin.ext (by change L-((a i).val+1)+1=L; omega)
      simp [e,rightMatch,port,hz]
    · let j : Fin L := ⟨L-(a i).val,by have := (a i).isLt; omega⟩
      have e : (a i).rev.succ=j.castSucc := Fin.ext (by change L-((a i).val+1)+1=L-(a i).val; have := (a i).isLt; omega)
      simp only [e,rightMatch,Fin.lastCases_castSucc,port,Fin.cases_succ,dif_neg hz]
      apply congrArg Fin.castSucc
      apply congrArg b
      apply Fin.ext
      change L-(L-(a i).val+1)=(a i).val-1
      have := (a i).isLt
      omega

/-- Each row is read in its own original increasing order when defining
the two standardized side permutations a and b. In folded coordinates
the second row runs backward. All hypotheses concern the global diagram,
its two embedded rows and their fixed sites. -/
theorem port_from_rows {B : Type*} [Fintype B] (J K : Perm B) (invK : Function.Involutive K)
    (one : ∀ x y, (J*K).SameCycle x y) (left right : Fin (L+1) ↪ B)
    (apart : ∀ i j, left i≠right j) (exL : ∀ i, J (left i)=right i)
    (exR : ∀ i, J (right i)=left i)
    (onL : ∀ i : Fin L, K (left i.succ)=left (a i).rev.succ)
    (onR : ∀ i : Fin L, K (right i.castSucc)=right (b i.rev).castSucc)
    (noL : ∀ i : Fin L, K (left i.succ)≠left i.succ)
    (noR : ∀ i : Fin L, K (right i.castSucc)≠right i.castSucc)
    (hL : 0 < L) (i j : Fin (L+1)) : ∃ s : ℕ, ((port a b hL)^[s]) i=j := by
  have U : Function.Involutive (leftMatch a) := by
    intro z
    induction z using Fin.cases with
    | zero => rfl
    | succ z =>
      apply left.injective
      change left (a (a z).rev).rev.succ=left z.succ
      rw [←onL,←onL,invK]
  have V : Function.Involutive (rightMatch b) := by
    intro z
    induction z using Fin.lastCases with
    | last => simp [rightMatch]
    | cast z =>
      apply right.injective
      simp only [rightMatch,Fin.lastCases_castSucc]
      rw [←onR,←onR,invK]
  let u := U.toPerm _
  let v := V.toPerm _
  have uf (z : Fin (L+1)) : u z=z ↔ z=0 := by
    induction z using Fin.cases with
    | zero => simp [u,leftMatch]
    | succ z =>
      apply iff_of_false _ (Fin.succ_ne_zero _)
      exact fun e => noL z ((onL z).trans (congrArg left e))
  have vf (z : Fin (L+1)) : v z=z ↔ z=Fin.last L := by
    induction z using Fin.lastCases with
    | last => simp [v,rightMatch]
    | cast z =>
      apply iff_of_false _ (Fin.castSucc_ne_last _)
      intro e
      change rightMatch b z.castSucc = z.castSucc at e
      rw [rightMatch,Fin.lastCases_castSucc] at e
      exact noR z ((onR z).trans (congrArg right e))
  have ul (z : Fin (L+1)) : z≠0 → K (left z)=left (u z) := by
    induction z using Fin.cases with
    | zero => simp
    | succ z => exact fun _ => onL z
  have vr (z : Fin (L+1)) : z≠Fin.last L → K (right z)=right (v z) := by
    induction z using Fin.lastCases with
    | last => simp
    | cast z =>
      intro _
      change K (right z.castSucc)=right (rightMatch b z.castSucc)
      simpa only [rightMatch,Fin.lastCases_castSucc] using onR z
  have trans := segment_transitive J K one right left (fun z w => (apart w z).symm) exR exL
    v u V U (Fin.last L) 0 vf uf vr ul i j
  have eq : (⇑(v*u)) = port a b hL := funext (right_left a b hL)
  obtain ⟨s,h⟩ := trans.exists_nat_pow_eq
  exact ⟨s,by rwa [←eq,←Perm.coe_pow]⟩

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.port_from_rows
