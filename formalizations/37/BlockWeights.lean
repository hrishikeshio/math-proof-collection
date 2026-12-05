import BoundedBlocks
import PositiveRenewal

/-! Counting the large right component by its indecomposable alphabet. -/
namespace VatterBlocks
open VatterRange Filter
open scoped Topology BigOperators
noncomputable section

def avoidShift {n : ℕ} (r : ℕ) (π : Perm n) := ∀ i, (π i).val≠r+i.val

theorem avoid_join {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (r : ℕ) :
    avoidShift r (join ha p q) ↔ avoidShift r p ∧ avoidShift r q := by
  constructor
  · intro h
    constructor
    · intro i
      let v : Fin n := ⟨i.val,i.isLt.trans_le ha⟩
      have e := h v
      rwa [join_left _ _ _ _ (show v.val < a from i.isLt)] at e
    · intro i eq
      let v : Fin n := ⟨a+i.val,by have := i.isLt; omega⟩
      have e := h v
      rw [join_right _ _ _ _ (by dsimp [v]; omega)] at e
      simp only [v,Nat.add_sub_cancel_left] at e
      change a+(q i).val ≠ r+(a+i.val) at e
      omega
  · rintro ⟨hp,hq⟩ i
    by_cases hi : i.val < a
    · rw [join_left _ _ _ _ hi]
      exact hp ⟨i.val,hi⟩
    · let j : Fin (n-a) := ⟨i.val-a,by have := i.isLt; omega⟩
      rw [join_right _ _ _ _ (by omega)]
      have e := hq j
      change (q j).val≠r+(i.val-a) at e
      change a+(q j).val≠r+i.val
      omega

abbrev SafeAtoms (r n : ℕ) := {π : Perm n // atom π ∧ avoidShift r π}
abbrev SafeBlocks (L r n : ℕ) := {π : Perm n // π∈bounded L n ∧ avoidShift r π}
abbrev SafeHeads (L r n : ℕ) := (k : Fin L) ×
    (SafeAtoms r (k.val+1) × SafeBlocks L r (n-(k.val+1)))

def forgetSafe {L r n} : SafeHeads L r n → headTail L n :=
  fun x => ⟨x.1,⟨x.2.1.val,x.2.1.property.1⟩,⟨x.2.2.val,x.2.2.property.1⟩⟩

def safeFactors {L r n} (hL : 0 < L) (hn : L ≤ n) : SafeHeads L r n ≃ SafeBlocks L r n := by
  let E := factorEquiv hL hn
  let F (x : SafeHeads L r n) : SafeBlocks L r n :=
    ⟨(E (forgetSafe x)).val,(E (forgetSafe x)).property,
      (avoid_join _ _ _ _).mpr ⟨x.2.1.property.2,x.2.2.property.2⟩⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y he
    have ex : E (forgetSafe x) = E (forgetSafe y) := Subtype.ext (congrArg (fun x : SafeBlocks L r n => x.val) he)
    have h := E.injective ex
    rcases x with ⟨i,p,q⟩
    rcases y with ⟨j,p',q'⟩
    obtain rfl : i=j := congrArg Sigma.fst h
    have h' := (Sigma.mk.inj h).2
    have hh : (forgetSafe (r:=r) ⟨i,p,q⟩).2=(forgetSafe (r:=r) ⟨i,p',q'⟩).2 := eq_of_heq h'
    congr 2
    · exact Subtype.ext (congrArg (fun v => v.1.val) hh)
    · exact Subtype.ext (congrArg (fun v => v.2.val) hh)
  · intro π
    obtain ⟨⟨i,p,q⟩,he⟩ := E.surjective ⟨π.val,π.property.1⟩
    have eq := congrArg Subtype.val he
    change join _ p.val q.val=π.val at eq
    have hsafe := π.property.2
    rw [←eq,avoid_join] at hsafe
    exact ⟨⟨i,⟨p.val,p.property,hsafe.1⟩,⟨q.val,q.property,hsafe.2⟩⟩,Subtype.ext eq⟩

theorem safe_rec {L r n : ℕ} (hL : 0 < L) (h : L ≤ n) :
    Nat.card (SafeBlocks L r n) =
      ∑ k : Fin L, Nat.card (SafeAtoms r (k.val+1))*Nat.card (SafeBlocks L r (n-(k.val+1))) := by
  rw [←Nat.card_congr (safeFactors hL h)]
  simp [SafeHeads,Nat.card_sigma,Nat.card_prod]

private theorem atom_of_max {n : ℕ} (hn : 0 < n) {π : Perm n}
    (h : (π ⟨0,hn⟩).val=n-1) : atom π := by
  intro a ha han hc
  have e := (hc ⟨0,hn⟩).mp ha
  omega

theorem max_rotation (n : ℕ) (hn : 0 < n) : ∃ π : Perm n, atom π ∧ (π ⟨0,hn⟩).val=n-1 := by
  let π := blockPerm n 0 1 (by omega)
  have h : (π ⟨0,hn⟩).val=n-1 := by
    change (if (0:ℕ) < 0 then 0 else if (0:ℕ) < 0+1 then 0+(n-0-1) else 0-1)=n-1
    simp
  exact ⟨π,atom_of_max hn h,h⟩

theorem atomCount_pos {n} (hn : 0 < n) : 0 < atomCount n := by
  obtain ⟨π,hπ,_⟩ := max_rotation n hn
  have : Nonempty {p : Perm n // atom p} := ⟨π,hπ⟩
  exact Nat.card_pos

theorem atom_le (r n : ℕ) : Nat.card (SafeAtoms r n)  ≤  atomCount n :=
  Nat.card_le_card_of_injective (fun x : SafeAtoms r n => (⟨x.val,x.property.1⟩ : {π : Perm n // atom π}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {π : Perm n // atom π} => x.val) h))

theorem atom_lt (r : ℕ) : Nat.card (SafeAtoms r (r+1))  <  atomCount (r+1) := by
  classical
  let A : Set (Perm (r+1)) := {π | atom π}
  let B : Set (Perm (r+1)) := {π | atom π ∧ avoidShift r π}
  have sub : B ⊂ A := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ h => h.1,?_⟩
    intro eq
    obtain ⟨π,ha,hv⟩ := max_rotation (r+1) (by omega)
    have hπ : π∈B := eq.symm ▸ ha
    have bad := hπ.2 ⟨0,by omega⟩
    simp at hv bad
    exact bad hv
  exact Set.ncard_lt_ncard sub

theorem count_pos {L n : ℕ} (hL : 0 < L) : 0 < blockCount L n := by
  let π := Equiv.refl (Fin n)
  have hp : π ∈ bounded L n := fun i =>
    ⟨i.val,i.val+1,by omega,by omega,by have := i.isLt; omega,by omega,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  have : Nonempty (bounded L n) := ⟨π,hp⟩
  exact Nat.card_pos

end
end VatterBlocks
