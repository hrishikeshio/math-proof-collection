import CyclicClassification

/-! The single long cycle case follows Adin, Hegedüs and Roichman, Proposition 7.11. -/
noncomputable section
namespace CyclicDescents
open Equiv Equiv.Perm Finset

private def rotateTail (a : ℕ) : Perm (Fin (a+4+1)) :=
  (finRotate (a+4)).extendDomain (finSuccAboveEquiv 0)
private theorem rotateTail_type (a : ℕ) : (rotateTail a).cycleType={a+4} := by
  rw [rotateTail,cycleType_extendDomain,(isCycle_finRotate_of_le (show 2 ≤ a+4 by omega)).cycleType,
    support_finRotate_of_le (by omega),card_univ,Fintype.card_fin]

private theorem rotateTail_val (a : ℕ) (i : Fin (a+4+1)) :
    (rotateTail a i).val=if i.val=0 then 0 else if i.val=a+4 then 1 else i.val+1 := by
  induction i using Fin.cases with
  | zero =>
    have h := Equiv.Perm.extendDomain_apply_not_subtype (finRotate (a+4)) (finSuccAboveEquiv 0)
      (show ¬(0 : Fin (a+4+1))≠0 by simp)
    simp [rotateTail,h]
  | succ j =>
    have he := Equiv.Perm.extendDomain_apply_image (finRotate (a+4)) (finSuccAboveEquiv 0) j
    have he' : rotateTail a j.succ = (finRotate (a+4) j).succ := by
      simpa [rotateTail,finSuccAboveEquiv_apply] using he
    rw [he']; simp only [Fin.val_succ]
    by_cases hh : j=Fin.last (a+3)
    · subst j; simp
    · have hn : j.val ≠ a+3 := fun h => hh (Fin.ext h)
      rw [coe_finRotate_of_ne_last hh]; simp [hn]

private def tailSwap (a : ℕ) : Perm (Fin (a+4+1)) :=
  swap ⟨a+2,by omega⟩ ⟨a+3,by omega⟩
private def tailWord (a : ℕ) : Perm (Fin (a+4+1)) :=
  (tailSwap a).permCongr (rotateTail a)
private theorem tailWord_type (a : ℕ) : (tailWord a).cycleType={a+4} := by
  have h : IsConj (rotateTail a) (tailWord a) := isConj_iff.mpr ⟨tailSwap a,rfl⟩
  exact (isConj_iff_cycleType_eq.mp h).symm.trans (rotateTail_type a)

private def swapNat (a i : ℕ) := if i=a+2 then a+3 else if i=a+3 then a+2 else i
private theorem swapVal (a : ℕ) (i : Fin (a+4+1)) : (tailSwap a i).val=swapNat a i.val := by
  simp only [tailSwap,swap_apply_def,Fin.ext_iff,swapNat]
  split_ifs <;> rfl

private def wordVal (a i : ℕ) : ℕ :=
  if i=0 then 0 else if i<a+1 then i+1 else if i=a+1 then a+3 else if i=a+2 then a+4
    else if i=a+3 then a+2 else 1
private theorem word_val (a : ℕ) (i : Fin (a+4+1)) : (tailWord a i).val=wordVal a i.val := by
  have his : (tailSwap a).symm i=tailSwap a i := by simp [tailSwap]
  change (tailSwap a (rotateTail a ((tailSwap a).symm i))).val=_
  rw [his,swapVal,rotateTail_val]
  generalize hsi : ((tailSwap a) i).val=s
  rw [swapVal] at hsi
  have hi := i.isLt
  generalize i.val=z at *
  simp only [swapNat,wordVal] at hsi ⊢
  split_ifs at * <;> first | contradiction | omega

private theorem tail_rises (a : ℕ) (i : Fin (a+4+1)) (hi : i.val<a+2) :
    tailWord a i < tailWord a (next i) := by
  change (tailWord a i).val < (tailWord a (next i)).val
  simp only [word_val,next_val (show i.val < a+4 by omega),wordVal]
  split_ifs <;> first | contradiction | omega

private theorem initial_criterion {k : ℕ} {T : Finset (Fin (k+1))}
    (h : ∀ x y, x ≤ y → y∈T → x∈T) (x : Fin (k+1)) : x∈T ↔ x.val<T.card := by
  by_cases hx : x∈T
  · have hs : Iic x ⊆ T := fun a ha => h a x (mem_Iic.mp ha) hx
    have hh := card_le_card hs
    rw [Fin.card_Iic] at hh
    exact iff_of_true hx (by omega)
  · have hs : T ⊆ Iio x := by
      intro y hy; apply mem_Iio.mpr; by_contra! hxy; exact hx (h x y hxy hy)
    have hh := card_le_card hs
    rw [Fin.card_Iio] at hh
    exact iff_of_false hx (by omega)

private theorem forbidden {a : ℕ} (t : Perm (Fin (a+4+1))) (hcycle : t.IsCycle)
    (ha : t ⟨1,by omega⟩ < t 0) (hb : t 0 < t (Fin.last (a+4)))
    (hc : t (Fin.last (a+4)) < t ⟨a+3,by omega⟩)
    (hinc : StrictMonoOn t {i : Fin (a+4+1) | 1 ≤ i.val ∧ i.val ≤ a+3}) : False := by
  let k := a+4
  let A := t 0
  have hA : (0 : Fin (a+4+1)) < A := (Fin.zero_le _).trans_lt ha
  have hB : A < Fin.last (a+4) := hb.trans_le (Fin.le_last _)
  have hm0 : t 0≠0 := hA.ne'
  have hml : t (Fin.last (a+4))≠Fin.last (a+4) := (hc.trans_le (Fin.le_last _)).ne
  let I := (Iio A).map t.symm.toEmbedding
  have memI (u : Fin (a+4+1)) : u∈I ↔ t u<A := by
    constructor
    · rintro hu; obtain ⟨v,hv,hvu⟩ := Finset.mem_map.mp hu
      change t.symm v=u at hvu
      rw [←hvu,t.apply_symm_apply]; exact mem_Iio.mp hv
    · intro hu; exact Finset.mem_map.mpr ⟨t u,mem_Iio.mpr hu,t.symm_apply_apply _⟩
  let T := insert 0 I
  have memT (u : Fin (a+4+1)) : u∈T ↔ u=0 ∨ t u<A := by simp only [T,mem_insert,memI]
  have hT : T.card=A.val+1 := by
    have hn : 0∉I := fun h => (lt_irrefl A) ((memI _).1 h)
    simp only [T,card_insert_of_notMem hn,I,card_map,Fin.card_Iio]
  have hdown (x y : Fin (a+4+1)) (hxy : x ≤ y) (hy : y∈T) : x∈T := by
    apply (memT _).2
    by_cases hx : x=0
    · exact Or.inl hx
    · right
      obtain he|he := (memT _).1 hy
      · exact (hx (le_antisymm (he ▸ hxy) (Fin.zero_le _))).elim
      · have hy' : y≠Fin.last (a+4) := fun h => hb.not_gt (h ▸ he)
        have h1 : 1 ≤ x.val := by have hn : x.val≠0 := fun hh => hx (Fin.ext hh); omega
        have h2 : y.val ≤ a+3 := by
          have hn : y.val≠a+4 := fun hh => hy' (Fin.ext hh)
          omega
        have xy : x.val ≤ y.val := hxy
        exact (hinc.monotoneOn (show 1 ≤ x.val ∧ x.val ≤ a+3 from ⟨h1,by omega⟩)
          (show 1 ≤ y.val ∧ y.val ≤ a+3 from ⟨by omega,h2⟩) hxy).trans_lt he
  have proper (x : Fin (a+4+1)) : x∈T ↔ x ≤ A := by
    rw [initial_criterion hdown,hT]; exact Nat.lt_succ_iff
  have stable (x : Fin (a+4+1)) (hx : x ≤ A) : t x ≤ A := by
    obtain he|he := (memT _).1 ((proper _).2 hx)
    · simpa only [he] using (le_refl A)
    · exact he.le
  obtain ⟨n,hn⟩ := hcycle.exists_pow_eq hm0 hml
  have stays (d : ℕ) : (t^d) 0 ≤ A := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ',mul_apply]; exact stable _ ih
  exact hB.not_ge (hn ▸ stays n)

theorem single_long_cycle_not_closed (a : ℕ) (p : Perm (Fin (a+4+1)))
    (hp : p.cycleType={a+4}) : ¬rotationsClosed p := by
  intro H
  let q := tailWord a
  obtain ⟨t,ht,hh⟩ := H q (isConj_iff_cycleType_eq.mpr (hp.trans (tailWord_type a).symm))
  have hc : t.IsCycle := card_cycleType_eq_one.mp (by rw [←isConj_iff_cycleType_eq.mp ht,hp]; simp)
  let A : Fin (a+4+1) := ⟨a+2,by omega⟩
  let B : Fin (a+4+1) := ⟨a+3,by omega⟩
  let C := Fin.last (a+4)
  have hab : next A=B := Fin.ext (next_val (by change a+2 < a+4; omega))
  have hbc : next B=C := Fin.ext (next_val (by change a+3 < a+4; omega))
  have hcz : next C = 0 := next_last _
  have hone : next (0:Fin (a+4+1)) = ⟨1,by omega⟩ := Fin.ext (next_val (by change 0 < a+4; omega))
  have hq (u v : Fin (a+4+1)) : q u<q v ↔ wordVal a u.val<wordVal a v.val := by
    change (tailWord a u).val < (tailWord a v).val ↔ _
    rw [word_val,word_val]
  have hfirst : t (next (next C)) < t (next C) := (mem_cdes _ _).mp ((hh C).2 ((mem_cdes _ _).mpr
    ((hq _ _).2 (by rw [hcz]; simp [C,wordVal]))))
  have hsecond : t (next (next B)) < t (next B) := (mem_cdes _ _).mp ((hh B).2 ((mem_cdes _ _).mpr
    ((hq _ _).2 (by rw [hbc]; simp [C,B,wordVal]))))
  have hthird : t (next (next A)) < t (next A) := (mem_cdes _ _).mp ((hh A).2 ((mem_cdes _ _).mpr
    ((hq _ _).2 (by rw [hab]; simp [B,A,wordVal]))))
  rw [hcz,hone] at hfirst
  rw [hbc,hcz] at hsecond
  rw [hab,hbc] at hthird
  apply forbidden t hc hfirst hsecond hthird
  intro x hx y hy hxy
  apply interval_rise (a:=1) (b:=a+4) t _ x y hxy hx.1 (by have := hy.2; omega)
  intro i hi hj _
  let z : Fin (a+4+1) := ⟨i.val-1,by omega⟩
  have hz : z.val+1=i.val := by dsimp [z]; omega
  have he : next z=i := Fin.ext ((next_val (by omega)).trans hz)
  have hs := transfer (by omega : 0<a+4) hh (tail_rises a z (by omega))
  simpa only [he] using hs

#print axioms single_long_cycle_not_closed
end CyclicDescents
