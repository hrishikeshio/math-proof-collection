import SkewBlocks
import BlockWeights

noncomputable section
namespace VatterLayers
open VatterRange VatterSkew VatterBlocks Filter
open scoped Topology BigOperators

abbrev Family := (n : ℕ) → Set (Perm n)
abbrev cls (A : Family) (L : ℕ) := skewFamily A (bounded L)
private def represents (A : Family) (L : ℕ) {n} (π : Perm n) (k : ℕ) : Prop :=
  ∃ h : k  ≤  n, ∃ p ∈ A k, ∃ q ∈ bounded L (n-k), π=skew h p q
private def size {A : Family} {L n} (p : cls A L n) : ℕ := by
  classical
  exact Nat.find (show ∃ k, represents A L p.val k from p.property)
private theorem size_spec {A : Family} {L n} (p : cls A L n) : represents A L p.val (size p) := by
  classical
  exact Nat.find_spec (show ∃ k, represents A L p.val k from p.property)
private theorem size_le {A : Family} {L n k} (p : cls A L n) (h : represents A L p.val k) : size p  ≤  k := by
  classical
  exact Nat.find_min' (show ∃ k, represents A L p.val k from p.property) h
private theorem size_long {A : Family} {L n k} (hL : 0 < L) (p : cls A L n)
    (h : represents A L p.val k) (hl : 2*L  ≤  n-k) : size p=k := by
  have hm := size_le p h
  obtain ⟨hk,u,hu,v,hv,eq⟩ := h
  obtain ⟨hj,u',hu',v',hv',eq'⟩ := size_spec p
  exact skew_cut_unique hj hk u' v' u v hv' hv (by omega) hl hL (eq'.symm.trans eq)

abbrev Selected (A : Family) (L n : ℕ) (P : Perm n → Prop) := {p : cls A L n // P p.val}
def Layer (A : Family) (L n k : ℕ) (P : Perm n → Prop) :=
  {p : Selected A L n P // size p.val=k}
private def slot {A : Family} {L n} {P : Perm n → Prop} (p : Selected A L n P) : Fin (n+1) :=
  ⟨size p.val,by obtain ⟨h,_⟩ := size_spec p.val; omega⟩

theorem by_size (A : Family) (L n : ℕ) (P : Perm n → Prop) :
    Nat.card (Selected A L n P) = ∑ k : Fin (n+1), Nat.card (Layer A L n k.val P) := by
  classical
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv (@slot A L n P)),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun p => Fin.ext_iff)

private theorem skew_inj {n k} (h : k ≤ n) {p p' : Perm k} {q q' : Perm (n-k)}
    (e : skew h p q=skew h p' q') : p=p' ∧ q=q' := by
  have v := congrArg VatterSkew.flip e
  simp only [skew,VatterSkew.flip_flip] at v
  obtain ⟨a,b⟩ := join_injective h v
  exact ⟨by simpa using congrArg VatterSkew.flip a,by simpa using congrArg VatterSkew.flip b⟩

private abbrev Pair (A : Family) (L n k : ℕ) := A k × bounded L (n-k)
private def PairWhere (A : Family) (L n k : ℕ) (h : k ≤ n) (P : Perm n → Prop) :=
  {v : Pair A L n k // P (skew h v.1.val v.2.val)}
private theorem pair_eq {A : Family} {L n k} (h : k ≤ n) (u v : Pair A L n k)
    (e : skew h u.1.val u.2.val=skew h v.1.val v.2.val) : u=v := by
  obtain ⟨a,b⟩ := skew_inj h e
  exact Prod.ext (Subtype.ext a) (Subtype.ext b)
private theorem factor_exists {A : Family} {L n k} {P : Perm n → Prop}
    (p : Layer A L n k P) (h : k ≤ n) : ∃ t : PairWhere A L n k h P,
    skew h t.val.1.val t.val.2.val=p.val.val.val := by
  have he := size_spec p.val.val
  rw [p.property] at he
  obtain ⟨_,a,ha,b,hb,e⟩ := he
  exact ⟨⟨(⟨a,ha⟩,⟨b,hb⟩),e ▸ p.val.property⟩,e.symm⟩

theorem layer_le {A : Family} {L n k} {P : Perm n → Prop} (h : k ≤ n) :
    Nat.card (Layer A L n k P)  ≤  Nat.card (A k)*blockCount L (n-k) := by
  classical
  let f (p : Layer A L n k P) := (factor_exists p h).choose.val
  have hf : Function.Injective f := by
    intro p q e
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact (factor_exists p h).choose_spec.symm.trans
      ((congrArg (fun t : Pair A L n k => skew h t.1.val t.2.val) e).trans (factor_exists q h).choose_spec)
  simpa [Pair,blockCount,Nat.card_prod] using Nat.card_le_card_of_injective f hf

private def goodEquiv {A : Family} {L n k} {P : Perm n → Prop} (hL : 0 < L) (h : k ≤ n) (hl : 2*L ≤ n-k) :
    Layer A L n k P ≃ PairWhere A L n k h P := by
  classical
  let f (p : Layer A L n k P) := (factor_exists p h).choose
  apply Equiv.ofBijective f
  constructor
  · intro p q e
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact (factor_exists p h).choose_spec.symm.trans
      ((congrArg (fun t : PairWhere A L n k h P => skew h t.val.1.val t.val.2.val) e).trans (factor_exists q h).choose_spec)
  · intro t
    let π := skew h t.val.1.val t.val.2.val
    have rep : represents A L π k := ⟨h,_,t.val.1.property,_,t.val.2.property,rfl⟩
    let v : cls A L n := ⟨π,k,rep⟩
    let p : Layer A L n k P := ⟨⟨v,t.property⟩,size_long hL v rep hl⟩
    refine ⟨p,Subtype.ext (pair_eq h _ _ ?_)⟩
    exact (factor_exists p h).choose_spec

theorem exact_all {A : Family} {L n k} (hL : 0 < L) (h : k ≤ n) (hl : 2*L ≤ n-k) :
    Nat.card (Layer A L n k (fun _ => True))=Nat.card (A k)*blockCount L (n-k) := by
  rw [Nat.card_congr (goodEquiv (A:=A) (P:=fun _ => True) hL h hl)]
  change Nat.card {v : A k × bounded L (n-k) // True}=_
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),Nat.card_prod]
  rfl

theorem exact_moving {A : Family} {L n k} (hL : 0 < L) (h : k ≤ n) (hl : 2*L ≤ n-k) (hk : k ≤ n-k) :
    Nat.card (Layer A L n k isDer)=Nat.card (A k)*Nat.card (SafeBlocks L k (n-k)) := by
  rw [Nat.card_congr (goodEquiv (A:=A) (P:=isDer) hL h hl)]
  rw [←Nat.card_prod]
  apply Nat.card_congr
  exact {
    toFun := fun t => (t.val.1,⟨t.val.2.val,t.val.2.property,(skew_der_iff h hk _ _).mp t.property⟩)
    invFun := fun t => ⟨(t.1,⟨t.2.val,t.2.property.1⟩),(skew_der_iff h hk _ _).mpr t.2.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem safe_all {L n k} (h : L ≤ k) :
    Nat.card (SafeBlocks L k n)=blockCount L n := by
  apply Nat.card_congr
  exact {
    toFun := fun t => ⟨t.val,t.property.1⟩
    invFun := fun t => ⟨t.val,t.property,fun i eq => by have := (bounded_displacement t.property i).1; omega⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end VatterLayers
