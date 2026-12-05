import MarkerRecords

/-! Lossless encoding of an actual eligible permutation. The orientation,
compressed marker records, last paired cell, and at most three middle
boundaries are recorded separately from the ternary fringe and collar word. -/

namespace CyclicEndpoints.Fold
open Equiv Collar Renewal
variable {m : ℕ} {p p' : Perm (Fin (m+1))}

abbrev Middle := Fin 3 → Bool
noncomputable def middle (p : Perm (Fin (m+1))) : Middle := by
  classical exact fun t => decide (boundary p (2*(m/4)+1+t.val))

def cellOf (a w t : ℕ) := if t<a then t else t+w
abbrev Core (k : ℕ) := Bool × Fin (k+1) × Slots k × Quad × Middle
abbrev Description (q : ℕ) :=
  Σ k : Fin (q+1), Core k.val × (Fin k.val → Fin 3) × Fin (words h (q-k.val))

def encodes (p : Perm (Fin (m+1))) : Description (m/4) → Prop
  | ⟨k,⟨b,a,slots,edge,mid⟩,digs,id⟩ =>
    let f := oriented p b
    let w := m/4-k.val
    let ws := decodeWord w id
    Frame f a.val w ∧ records f a.val w slots ∧ quad f (a.val+w)=edge ∧ middle f=mid ∧
    (∀ t : Fin k.val, ternary f (cellOf a.val w t.val)=digs t) ∧
    weight ws=w ∧ realizes f a.val ws

theorem description_exists (hp : Eligible p) : ∃ z, encodes p z := by
  obtain ⟨b,a,w,zone⟩ := exists_frame hp
  let q := m/4
  let k := q-w
  have zw := zone.limit
  have ak : a ≤ k := by dsimp [k,q]; omega
  have wl : m/4-k=w := by dsimp [k,q]; omega
  obtain ⟨s,ok⟩ := exists_records (oriented_eligible hp b) zone (show k=m/4-w from rfl)
  obtain ⟨ws,weightEq,spell⟩ := zone.spelling
  have represent := word_representable ws
  rw [weightEq,←wl] at represent
  obtain ⟨id,dw⟩ := represent
  let f := oriented p b
  refine ⟨⟨⟨k,by dsimp [k,q]; omega⟩,⟨b,⟨a,Nat.lt_succ_of_le ak⟩,s,quad f (a+w),middle f⟩,
    (fun t => ternary f (cellOf a w t.val)),id⟩,?_⟩
  change Frame f a (m/4-k) ∧ records f a (m/4-k) s ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [dw]
  rw [wl]
  exact ⟨zone,ok,rfl,rfl,fun _ => rfl,weightEq,spell⟩

theorem fold_injective (ap : Avoids p) (bp : Avoids p') (mid : middle p=middle p')
    (cells : ∀ j < m/4, agreeAt p p' j) : p=p' := by
  apply equal_of_rises ap bp
  ext t
  have h : 0<t.val+1 ∧ t.val+1 ≤ m := by have := t.isLt; omega
  let x := t.val+1
  have opposite {y : ℕ} (hy : 0<y) (hy' : y ≤ 2*(m/4)) :
      (boundary p y ↔ boundary p' y) ∧ (boundary p (m+1-y) ↔ boundary p' (m+1-y)) := by
    let j := (y-1)/2
    let d := (y-1)%2
    have eq : carrier j+d=y := by dsimp [carrier,j,d]; omega
    simpa only [eq] using cells j (by dsimp [j]; omega) d (by dsimp [d]; omega)
  have eq : boundary p x ↔ boundary p' x := by
    by_cases lo : x ≤ 2*(m/4)
    · exact (opposite h.1 lo).1
    by_cases hi : m+1-x ≤ 2*(m/4)
    · have y := (opposite (y:=m+1-x) (by dsimp [x]; omega) hi).2
      rwa [show m+1-(m+1-x)=x by dsimp [x]; omega] at y
    let d := x-(2*(m/4)+1)
    have bound : d<3 := by dsimp [d]; omega
    have tEq : 2*(m/4)+1+d=x := by dsimp [d]; omega
    simpa only [middle,decide_eq_decide,tEq] using congrFun mid (⟨d,bound⟩ : Fin 3)
  have L := boundary_at_descent p ap t
  have R := boundary_at_descent p' bp t
  exact not_iff_not.mp (L.symm.trans (eq.trans R))

theorem description_unique (hp : Eligible p) (hp' : Eligible p') (z : Description (m/4))
    (f : encodes p z) (g : encodes p' z) : p=p' := by
  rcases z with ⟨kk,⟨b,aa,s,ed,mi⟩,dig,id⟩
  let a := aa.val
  let k := kk.val
  let w := m/4-k
  let P := oriented p b
  let Q := oriented p' b
  let ws := decodeWord w id
  obtain ⟨A,ma,ea,ca,da,weightEq,ra⟩ := f
  obtain ⟨B,mb,eb,cb,db,_,rb⟩ := g
  have v := oriented_eligible hp b
  have v' := oriented_eligible hp' b
  obtain ⟨marks,smarked⟩ := records_same ma mb
  apply oriented_injective b
  apply fold_injective v.1 v'.1 (ca.trans cb.symm)
  intro j hj
  by_cases inner : a ≤ j ∧ j < a+w
  · exact realizes_agree ws inner.1 (by change weight ws=w at weightEq; omega) ra rb
  by_cases last : j=a+w
  · subst j; exact agree_of_quad (ea.trans eb.symm)
  by_cases norm : regular P j
  · let t := if j<a then j else j-w
    have kkbound := kk.isLt
    have tlim : t<k := by dsimp [t]; split <;> dsimp [w,k] at * <;> omega
    have jt : cellOf a w t=j := by dsimp [cellOf,t]; split <;> (try split) <;> omega
    have dEq := (da ⟨t,tlim⟩).trans (db ⟨t,tlim⟩).symm
    change ternary P (cellOf a w t)=ternary Q (cellOf a w t) at dEq
    rw [jt] at dEq
    have exterior : j<a ∨ a+w<j := by omega
    exact ternary_agree v.1 v'.1 hj marks norm (A.unpaired j hj exterior) (B.unpaired j hj exterior) dEq
  · obtain ⟨x,mk,eq⟩ := irregular_has_mark hj norm
    exact agree_of_quad (eq ▸ smarked x mk)

noncomputable def toDescription (m : ℕ) : ↥(total (m+1)) ↪ Description (m/4) := by
  classical
  let witness (p : ↥(total (m+1))) := description_exists ((mem_total _).mp p.property)
  exact ⟨fun p => (witness p).choose,by
    intro p q e
    apply Subtype.ext
    apply description_unique ((mem_total _).mp p.property) ((mem_total _).mp q.property) (witness p).choose (witness p).choose_spec
    change (witness p).choose=(witness q).choose at e
    exact e.symm ▸ (witness q).choose_spec⟩

end CyclicEndpoints.Fold
#print axioms CyclicEndpoints.Fold.toDescription
