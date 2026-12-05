import DoubledWords
import PortContraction

/-! Contract an increasing pair at each original site. The even and odd
port rows each acquire a cyclic return permutation on the half-sized
ground set. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {t : ℕ}
private abbrev n (t : ℕ) := t+1
private def ev (j : Fin (n t)) : Fin (2*n t+1) := (pair j 0).castSucc
private def od (j : Fin (n t)) : Fin (2*n t+1) := (pair j 0).succ
private def nextEv (j : Fin (n t)) : Fin (2*n t+1) := (pair j 1).succ
private abbrev P (a b : Perm (Fin (n t))) := port (inflate a) (inflate b) (by dsimp [n]; omega)

private theorem step_next (a b : Perm (Fin (n t))) (j : Fin (n t)) :
    P a b (nextEv j) = ev (b (a j)) := by
  simp only [P,nextEv,port,Fin.cases_succ,inflate_pair]
  have nonzero : (pair (a j) 1).val≠0 := by change 2*(a j).val+1≠0; omega
  rw [dif_neg nonzero]
  have eq : (⟨(pair (a j) 1).val-1,lt_of_le_of_lt (Nat.sub_le _ _) (pair (a j) 1).isLt⟩ : Fin (2*n t))=pair (a j) 0 := Fin.ext (by dsimp [pair])
  rw [eq,inflate_pair]
  rfl

private theorem zero_to_odd (a b : Perm (Fin (n t))) :
    P a b 0 = od (b (Fin.last t)) := by
  change (inflate b (⟨2*n t-1,_⟩ : Fin (2*n t))).castSucc = _
  have eq : (⟨2*n t-1,by dsimp [n]; omega⟩ : Fin (2*n t))=pair (Fin.last t) 1 :=
    Fin.ext (by dsimp [pair,n]; omega)
  rw [eq,inflate_pair]
  rfl

private theorem step_odd (a b : Perm (Fin (n t))) (j : Fin (n t)) :
    P a b (od j) = if a j=0 then Fin.last (2*n t) else od (b ((finRotate (n t)).symm (a j))) := by
  simp only [P,od,port,Fin.cases_succ,inflate_pair]
  by_cases z : a j=0
  · rw [if_pos z,dif_pos (by simp [z,pair])]
  · rw [if_neg z,dif_neg (by
      change 2*(a j).val+0≠0
      have := Fin.pos_iff_ne_zero.mpr z
      omega)]
    let prev := (finRotate (n t)).symm (a j)
    have pv : prev.val=(a j).val-1 := coe_finRotate_symm_of_ne_zero z
    have eq : (⟨(pair (a j) 0).val-1,lt_of_le_of_lt (Nat.sub_le _ _) (pair (a j) 0).isLt⟩ : Fin (2*n t))= pair prev 1 := by
      apply Fin.ext
      change 2*(a j).val+0-1=2*prev.val+1
      have := Fin.pos_iff_ne_zero.mpr z
      omega
    rw [eq,inflate_pair]
    rfl

theorem port_doubled_transitive (a b : Perm (Fin (n t)))
    (evenOrbit : ∀ i j, (b*a*(finRotate (n t))⁻¹).SameCycle i j)
    (oddOrbit : ∀ i j, (b*(finRotate (n t))⁻¹*a).SameCycle i j)
    (i j : Fin (2*n t+1)) : ∃ s : ℕ, ((P a b)^[s]) i=j := by
  classical
  let ret := portPerm (inflate a) (inflate b) (by dsimp [n]; omega)
  let f (z : Fin (2*n t+1)) : ℕ := if ret.SameCycle i z then 1 else 0
  have keep (z) : f (P a b z)=f z := by change f (ret z)=_; simp [f]
  let E := b*a*(finRotate (n t))⁻¹
  let O := b*(finRotate (n t))⁻¹*a
  have first (z : Fin (n t)) (nz : z≠0) : f (ev (E z))=f (ev z) := by
    let u := (finRotate (n t)).symm z
    have e : nextEv u=ev z := by
      apply Fin.ext
      have pred : u.val=z.val-1 := coe_finRotate_symm_of_ne_zero nz
      change 2*u.val+1+1=2*z.val+0
      have := Fin.pos_iff_ne_zero.mpr nz
      omega
    change f (ev (b (a u)))=_
    rw [←step_next,e,keep]
  have allE (z : Fin (n t)) : f (ev (E z))=f (ev z) := by
    rcases eq_or_ne z 0 with rfl|nz
    · exact missing_edge E 0 (fun k => f (ev k)) first
    · exact first z nz
  have even (z : Fin (n t)) : f (ev z)=f 0 :=
    constant_of_orbit E (fun k => f (ev k)) evenOrbit allE z 0
  have endE : f (Fin.last (2*n t))=f 0 := by
    have e : nextEv (Fin.last t)=Fin.last (2*n t) := Fin.ext (by dsimp [nextEv,pair,n]; omega)
    calc _ = f (nextEv (Fin.last t)) := congrArg f e.symm
         _ = f (P a b (nextEv (Fin.last t))) := (keep _).symm
         _ = _ := by rw [step_next,even]
  have startO : f (od (b (Fin.last t)))=f 0 := by rw [←zero_to_odd a b,keep]
  have allO (z : Fin (n t)) : f (od (O z))=f (od z) := by
    by_cases zero : a z=0
    · have e : O z = b (Fin.last t) := by
        change b ((finRotate (n t)).symm (a z))=_
        rw [zero,←finRotate_last,Equiv.symm_apply_apply]
      rw [e,startO,←keep (od z),step_odd,if_pos zero,endE]
    · change f (od (b ((finRotate (n t)).symm (a z))))=_
      have e := step_odd a b z
      rw [if_neg zero] at e
      rw [←e,keep]
  have odd (z : Fin (n t)) : f (od z)=f 0 :=
    (constant_of_orbit O (fun k => f (od k)) oddOrbit allO z (b (Fin.last t))).trans startO
  have all (z : Fin (2*n t+1)) : f z=f 0 := by
    by_cases last : z = Fin.last (2*n t)
    · exact last ▸ endE
    · have small := Fin.val_lt_last last
      let k : Fin (n t) := ⟨z.val/2,by dsimp [n] at *; omega⟩
      rcases Nat.mod_two_eq_zero_or_one z.val with hz|hz
      · have e : z=ev k := Fin.ext (by change z.val=2*(z.val/2)+0; omega)
        exact e ▸ even k
      · have e : z=od k := Fin.ext (by change z.val=2*(z.val/2)+0+1; omega)
        exact e ▸ odd k
  have ij : ret.SameCycle i j := by
    by_contra notIJ
    have eq := (all i).trans (all j).symm
    simp [f,notIJ,Perm.SameCycle.refl ret i] at eq
  exact ij.exists_nat_pow_eq

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.port_doubled_transitive
