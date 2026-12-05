import CollarLanguage

/-! Necessity of the finite return-map test. Any conserved statistic at the
collar ports extends to the entire permutation, and every conserved statistic
of the old permutation extends across the insertion. -/

namespace CyclicEndpoints.Collar
open Equiv
variable {m L : ℕ}
section Ports
variable (a b : Perm (Fin L)) (hL : 0<L)

theorem port_onto : Function.Surjective (port a b hL) := by
  intro z
  induction z using Fin.lastCases with
  | last =>
    let u : Fin L := ⟨0,hL⟩
    refine ⟨(a.symm u).succ,?_⟩
    exact dif_pos (show (a (a.symm u)).val=0 by rw [a.apply_symm_apply])
  | cast i =>
    let j := b.symm i
    by_cases top : j.val = L-1
    · refine ⟨0,?_⟩
      have eq : (⟨L-1,by omega⟩ : Fin L) = j := Fin.ext top.symm
      change (b _).castSucc = i.castSucc
      rw [eq,b.apply_symm_apply]
    · let v : Fin L := ⟨j.val+1,by omega⟩
      refine ⟨(a.symm v).succ,?_⟩
      have hz : (a (a.symm v)).val ≠ 0 := by rw [a.apply_symm_apply]; exact Nat.succ_ne_zero _
      have e : (⟨(a (a.symm v)).val-1,by omega⟩ : Fin L) = j := by
        apply Fin.ext
        simp [v]
      change (if h : (a (a.symm v)).val=0 then _ else _) = _
      rw [dif_neg hz]
      exact congrArg Fin.castSucc ((congrArg b e).trans (b.apply_symm_apply i))

noncomputable def portPerm : Perm (Fin (L+1)) :=
  Equiv.ofBijective (port a b hL) (Finite.surjective_iff_bijective.mp (port_onto a b hL))

private def liftPorts (c : Fin (L+1) → ℕ) (x : Sites m L) : ℕ :=
  if h : x.val≤L then c ⟨x,h.trans_lt (Nat.lt_succ_self _)⟩
  else if ht : x.val≤L+m then c (Fin.last L)
  else c (b ⟨x.val-(m+L+1),by omega⟩).castSucc

private theorem lift_near (c : Fin (L+1) → ℕ) (i : Fin (L+1)) :
    liftPorts b c (near (m:=m) i) = c i :=
  dif_pos (Nat.le_of_lt_succ i.isLt)

private theorem lift_center (c : Fin (L+1) → ℕ) (i : Fin (m+1)) :
    liftPorts b c (center i) = c (Fin.last L) := by
  rcases eq_or_ne i 0 with rfl|hi
  · have e : center (0:Fin (m+1)) = near (m:=m) (Fin.last L) := Fin.ext (by simp [center,near])
    rw [e,lift_near]
  · have pos : 0 < i.val := by simpa [Fin.pos_iff_ne_zero] using hi
    unfold liftPorts
    rw [dif_neg (show ¬(center (L:=L) i).val≤L by dsimp [center]; omega)]
    exact dif_pos (show (center (L:=L) i).val≤L+m by dsimp [center]; omega)

private theorem lift_far (c : Fin (L+1) → ℕ) (i : Fin L) :
    liftPorts b c (far (m:=m) i) = c (b i).castSucc := by
  simp [liftPorts,far,show ¬m+L+1+i.val≤L by omega,show ¬m+L+1+i.val≤L+m by omega]

variable (p : Perm (Fin (m+1))) (hp : p 0 = Fin.last m)

private theorem lift_preserved (c : Fin (L+1) → ℕ) (inv : ∀ i, c (port a b hL i) = c i)
    (x : Sites m L) : liftPorts b c (act p a b x) = liftPorts b c x := by
  by_cases hx : x.val≤L
  · let i : Fin (L+1) := ⟨x,by omega⟩
    have eq : x = near i := rfl
    rw [eq,lift_near]
    induction i using Fin.cases with
    | zero =>
      let j : Fin L := ⟨L-1,by omega⟩
      have E : act p a b (near (m:=m) (0:Fin (L+1))) = far j := by
        change act p a b 0 = _
        rw [act_zero]
        apply Fin.ext; dsimp [far,j]; omega
      rw [E,lift_far]
      exact inv 0
    | succ i =>
      rw [act_near]
      by_cases hz : (a i).val=0
      · have E : upper (m:=m) (a i) = center (L:=L) (Fin.last m) := Fin.ext (by simp [upper,center,hz,Nat.add_comm])
        rw [E,lift_center]
        have e : port a b hL i.succ = Fin.last L := dif_pos hz
        simpa only [e] using inv i.succ
      · let j : Fin L := ⟨(a i).val-1,by omega⟩
        have E : upper (m:=m) (a i) = far j := Fin.ext (by dsimp [upper,far,j]; omega)
        rw [E,lift_far]
        have e : port a b hL i.succ = (b j).castSucc := dif_neg hz
        simpa only [e] using inv i.succ
  · by_cases hm : x.val≤L+m
    · let i : Fin (m+1) := ⟨x.val-L,by omega⟩
      have hi : i ≠ 0 := by
        intro e; have := congrArg Fin.val e; change x.val-L=0 at this; omega
      have eq : x = center i := Fin.ext (by dsimp [center,i]; omega)
      rw [eq,act_center p a b hi,lift_center,lift_center]
    · let j : Fin L := ⟨x.val-(m+L+1),by omega⟩
      have eq : x = far j := Fin.ext (by dsimp [far,j]; omega)
      rw [eq,act_far,lift_far]
      exact lift_near b c (b j).castSucc

/-- A single global orbit forces the collar return map to have a single orbit,
without a prior assumption on the old permutation. -/
theorem port_of_wrap (all : ∀ x y, (wrap p a b hp).SameCycle x y) (i j : Fin (L+1)) :
    ∃ n : ℕ, ((port a b hL)^[n]) i=j := by
  classical
  let q := portPerm a b hL
  let c (z : Fin (L+1)) : ℕ := if q.SameCycle i z then 1 else 0
  have inv (z : Fin (L+1)) : c (port a b hL z) = c z := by
    change c (q z) = _
    simp [c]
  have H := constant_of_orbit (wrap p a b hp) (liftPorts b c) all (lift_preserved a b hL p c inv)
    (near i) (near j)
  simp only [lift_near] at H
  have conn : q.SameCycle i j := by
    by_contra ne
    simp [c,ne,Perm.SameCycle.refl q i] at H
  exact conn.exists_nat_pow_eq

end Ports

/-- Restrict a conserved statistic of the original permutation along the old
sites. The entire outer collar receives the value at the original first site. -/
private def liftOld (c : Fin (m+1) → ℕ) (x : Sites m L) : ℕ :=
  if hx : L<x.val ∧ x.val≤L+m then c ⟨x.val-L,by omega⟩ else c 0

private theorem old_near (c : Fin (m+1) → ℕ) (i : Fin (L+1)) :
    liftOld c (near (m:=m) i) = c 0 := dif_neg (by dsimp [near]; omega)

private theorem old_far (c : Fin (m+1) → ℕ) (i : Fin L) :
    liftOld c (far (m:=m) i) = c 0 := dif_neg (by dsimp [far]; omega)

private theorem old_center (c : Fin (m+1) → ℕ) (i : Fin (m+1)) :
    liftOld (L:=L) c (center i) = c i := by
  by_cases hi : i=0
  · subst i
    exact dif_neg (by dsimp [center]; omega)
  · have h : 0 < i.val := by simpa [Fin.pos_iff_ne_zero] using hi
    unfold liftOld
    rw [dif_pos (show L<(center (L:=L) i).val ∧ (center (L:=L) i).val≤L+m by dsimp [center]; omega)]
    congr 1
    apply Fin.ext
    dsimp [center]
    omega

variable (a b : Perm (Fin L)) (hL : 0<L) (p : Perm (Fin (m+1))) (hp : p 0 = Fin.last m)

include hp in
private theorem old_upper (c : Fin (m+1) → ℕ) (inv : ∀ i, c (p i) = c i) (i : Fin L) :
    liftOld c (upper i) = c 0 := by
  by_cases hi : i.val=0
  · have E : upper (m:=m) i = center (L:=L) (Fin.last m) := Fin.ext (by simp [upper,center,hi,Nat.add_comm])
    rw [E,old_center,←hp,inv]
  · exact dif_neg (by dsimp [upper]; omega)

theorem old_of_wrap (hL : 0<L) (all : ∀ x y, (wrap p a b hp).SameCycle x y) :
    ∀ i j, p.SameCycle i j := by
  classical
  intro i j
  let c (z : Fin (m+1)) : ℕ := if p.SameCycle i z then 1 else 0
  have inv (z : Fin (m+1)) : c (p z) = c z := by simp [c]
  have keep (x : Sites m L) : liftOld c (act p a b x) = liftOld c x := by
    by_cases hn : x.val≤L
    · let z : Fin (L+1) := ⟨x,by omega⟩
      have E : x = near z := rfl
      rw [E,old_near]
      induction z using Fin.cases with
      | zero =>
        change liftOld c (act p a b 0) = _
        rw [act_zero]
        exact dif_neg (by dsimp; omega)
      | succ z =>
        rw [act_near]
        exact old_upper p hp c inv (a z)
    · by_cases hm : x.val≤L+m
      · let z : Fin (m+1) := ⟨x.val-L,by omega⟩
        have hz : z≠0 := by intro e; have := congrArg Fin.val e; change x.val-L=0 at this; omega
        have E : x = center z := Fin.ext (by dsimp [center,z]; omega)
        rw [E,act_center p a b hz,old_center,old_center,inv]
      · let z : Fin L := ⟨x.val-(m+L+1),by omega⟩
        have E : x = far z := Fin.ext (by dsimp [far,z]; omega)
        rw [E,act_far,old_far]
        exact old_near c (b z).castSucc
  have H := constant_of_orbit (wrap p a b hp) (liftOld c) all keep (center i) (center j)
  simp only [old_center] at H
  by_contra ne
  simp [c,ne,Perm.SameCycle.refl p i] at H

theorem transitive_iff :
    (∀ x y, (wrap p a b hp).SameCycle x y) ↔
    (∀ i j, p.SameCycle i j) ∧ (∀ i j, ∃ n : ℕ, ((port a b hL)^[n]) i=j) :=
  ⟨fun all => ⟨old_of_wrap a b p hp hL all,port_of_wrap a b hL p hp all⟩,
    fun ⟨old,cap⟩ => wrap_transitive p a b hp hL old cap⟩

end CyclicEndpoints.Collar

#print axioms CyclicEndpoints.Collar.port_of_wrap
