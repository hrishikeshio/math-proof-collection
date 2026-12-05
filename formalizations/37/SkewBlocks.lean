import BoundedBlocks
import SelectablePatterns

namespace VatterSkew
open VatterRange VatterBlocks VatterFork
noncomputable section

def flip {n : ℕ} (π : Perm n) : Perm n := π.trans Fin.revPerm

@[simp] theorem flip_flip {n : ℕ} (π : Perm n) : flip (flip π)=π := by
  apply Equiv.ext; intro i
  exact Fin.rev_rev _

theorem flip_pattern {m n : ℕ} {σ : Perm m} {π : Perm n} (h : Contains σ π) :
    Contains (flip σ) (flip π) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,?_⟩
  intro i j
  change (σ i).rev  <  (σ j).rev ↔ (π (f i)).rev  <  (π (f j)).rev
  simpa only [Fin.rev_lt_rev] using (hf j i)

def skew {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) : Perm n :=
  flip (join ha (flip p) (flip q))

theorem skew_left {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (i : Fin n) (hi : i.val < a) :
    ((skew ha p q) i).val=n-a+(p ⟨i.val,hi⟩).val := by
  change n-(((join ha (flip p) (flip q)) i).val+1)=_
  rw [join_left _ _ _ _ hi]
  change n-((a-((p ⟨i.val,hi⟩).val+1))+1)=_
  have := (p ⟨i.val,hi⟩).isLt
  omega

theorem skew_right {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (i : Fin n) (hi : a ≤ i.val) :
    ((skew ha p q) i).val=(q ⟨i.val-a,by have := i.isLt; omega⟩).val := by
  let j : Fin (n-a) := ⟨i.val-a,by have := i.isLt; omega⟩
  change n-(((join ha (flip p) (flip q)) i).val+1)=_
  rw [join_right _ _ _ _ hi]
  change n-((a+((n-a)-((q j).val+1)))+1)=(q j).val
  have := (q j).isLt
  omega

/-- A right factor longer than the entire left factor contributes every
possible fixed point. The relevant displacement in its own coordinates is a. -/
theorem skew_der_iff {n a} (ha : a ≤ n) (hbig : a ≤ n-a) (p : Perm a) (q : Perm (n-a)) :
    isDer (skew ha p q) ↔ ∀ i : Fin (n-a), (q i).val≠a+i.val := by
  constructor
  · intro h i he
    let v : Fin n := ⟨a+i.val,by have := i.isLt; omega⟩
    apply h v
    apply Fin.ext
    rw [skew_right _ _ _ _ (by dsimp [v]; omega)]
    simpa [v] using he
  · intro h i hh
    have e := congrArg (fun x : Fin n => x.val) hh
    by_cases hi : i.val < a
    · rw [skew_left _ _ _ _ hi] at e
      omega
    · rw [skew_right _ _ _ _ (by omega)] at e
      exact h ⟨i.val-a,by have := i.isLt; omega⟩ (by dsimp; omega)

theorem skew_der_of_large {n a L} (ha : a ≤ n) (hbig : a ≤ n-a) (hL : L ≤ a) (p : Perm a)
    (q : Perm (n-a)) (hq : q ∈ bounded L (n-a)) : isDer (skew ha p q) := by
  apply (skew_der_iff _ hbig _ _).mpr
  intro i
  have := (bounded_displacement hq i).1
  omega

/-- A permutation moving all points by strictly less than L cannot have
a nontrivial skew cut once its length is at least 2L. -/
theorem no_skew_cut {n L k} {q : Perm n} (hq : q ∈ bounded L n) (hlen : 2*L ≤ n)
    (hk : 0 < k) (hkn : k < n) : ¬Cut (flip q) k := by
  intro h
  let lo : Fin n := ⟨0,by omega⟩
  let hi : Fin n := ⟨n-1,by omega⟩
  have hlo := h lo
  have hhi := h hi
  change 0 < k ↔ n-((q lo).val+1) < k at hlo
  change n-1 < k ↔ n-((q hi).val+1) < k at hhi
  have dl := (bounded_displacement hq lo).1
  have dh := (bounded_displacement hq hi).2
  change (q lo).val < 0+L at dl
  change n-1 < (q hi).val+L at dh
  have l := (q lo).isLt
  have u := (q hi).isLt
  omega

/-- Any two representations with long bounded-component right factors
have the same cut, so their left and right permutations are unique. -/
theorem skew_cut_unique {n a b L} (ha : a ≤ n) (hb : b ≤ n)
    (p : Perm a) (q : Perm (n-a)) (p' : Perm b) (q' : Perm (n-b))
    (hq : q ∈ bounded L _) (hq' : q' ∈ bounded L _)
    (hl : 2*L ≤ n-a) (hl' : 2*L ≤ n-b) (hL : 0 < L)
    (eq : skew ha p q=skew hb p' q') : a=b := by
  have h := congrArg flip eq
  simp only [skew,flip_flip] at h
  have h₁ := cut_join ha (flip p) (flip q)
  have h₂ := cut_join hb (flip p') (flip q')
  rw [←h] at h₂
  rw [h] at h₁
  rcases lt_trichotomy a b with lt | he | gt
  · rw [show b=a+(b-a) by omega, join_suffix_cut] at h₂
    exact (no_skew_cut hq hl (by omega) (by omega) h₂).elim
  · exact he
  · rw [show a=b+(a-b) by omega, join_suffix_cut] at h₁
    exact (no_skew_cut hq' hl' (by omega) (by omega) h₁).elim

private theorem subPieces {m n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (σ : Perm m)
    (hp : Contains σ (join ha p q)) :
    ∃ b, ∃ hb : b ≤ m, ∃ u : Perm b, ∃ v : Perm (m-b),
      Contains u p ∧ Contains v q ∧ join hb u v=σ := by
  obtain ⟨f,hf⟩ := hp
  let b := (small f a).card
  have hb : b ≤ m := by simpa [b] using Finset.card_le_univ (small f a)
  have hc : Cut σ b := cut_select f hf a (cut_join ha p q)
  let u := leftPart hb σ hc
  let v := rightPart hb σ hc
  have he : join hb u v=σ := join_parts hb σ hc
  let l (i : Fin b) : Fin m := ⟨i.val,i.isLt.trans_le hb⟩
  let r (i : Fin (m-b)) : Fin m := ⟨b+i.val,by have := i.isLt; omega⟩
  have hl (i : Fin b) : (f (l i)).val < a := (cut_spec f a _).mp i.isLt
  have hr (i : Fin (m-b)) : a ≤ (f (r i)).val := by
    have h := cut_spec f a (r i)
    change b+i.val < b ↔ _ at h
    omega
  let g (i : Fin b) : Fin a := ⟨(f (l i)).val,hl i⟩
  let h (i : Fin (m-b)) : Fin (n-a) := ⟨(f (r i)).val-a,by have := (f (r i)).isLt; have := hr i; omega⟩
  have gm : StrictMono g := fun _ _ hij => f.strictMono (show l _ < l _ from hij)
  have rm : StrictMono r := fun _ _ hij => Nat.add_lt_add_iff_left.mpr hij
  have hm : StrictMono h := by
    intro i j hij
    have h1 := f.strictMono (rm hij)
    change (f (r i)).val < (f (r j)).val at h1
    have := hr i
    change (f (r i)).val-a < (f (r j)).val-a
    omega
  refine ⟨b,hb,u,v,⟨OrderEmbedding.ofStrictMono g gm,?_⟩,⟨OrderEmbedding.ofStrictMono h hm,?_⟩,he⟩
  · intro i j
    have e := hf (l i) (l j)
    rw [←he] at e
    change ((join hb u v) (l i)).val < ((join hb u v) (l j)).val ↔
      ((join ha p q) (f (l i))).val < ((join ha p q) (f (l j))).val at e
    rw [join_left hb u v (l i) i.isLt,join_left hb u v (l j) j.isLt,
      join_left _ _ _ _ (hl i),join_left _ _ _ _ (hl j)] at e
    exact e
  · intro i j
    have e := hf (r i) (r j)
    rw [←he] at e
    change ((join hb u v) (r i)).val < ((join hb u v) (r j)).val ↔
      ((join ha p q) (f (r i))).val < ((join ha p q) (f (r j))).val at e
    rw [join_right _ _ _ _ (by dsimp [r]; omega),join_right _ _ _ _ (by dsimp [r]; omega),
      join_right _ _ _ _ (hr i),join_right _ _ _ _ (hr j)] at e
    simpa [r,Nat.add_lt_add_iff_left,h] using e

def skewFamily (A T : (n : ℕ) → Set (Perm n)) (n : ℕ) : Set (Perm n) :=
  {π | ∃ a, ∃ h : a ≤ n, ∃ p ∈ A a, ∃ q ∈ T (n-a), π=skew h p q}

theorem skewFamily_closed {A T : (n : ℕ) → Set (Perm n)} (hA : IsClass A) (hT : IsClass T) :
    IsClass (skewFamily A T) := by
  rintro m n σ π ⟨a,ha,p,hp,q,hq,rfl⟩ hc
  have hrev := flip_pattern hc
  simp only [skew,flip_flip] at hrev
  obtain ⟨b,hb,u,v,hu,hv,he⟩ := subPieces _ _ _ _ hrev
  have hu' := flip_pattern hu
  have hv' := flip_pattern hv
  simp only [flip_flip] at hu' hv'
  refine ⟨b,hb,flip u,hA hp hu',flip v,hT hq hv',?_⟩
  simpa [skew] using (congrArg flip he).symm

end
end VatterSkew
#print axioms VatterSkew.skew_der_iff
#print axioms VatterSkew.skew_cut_unique
