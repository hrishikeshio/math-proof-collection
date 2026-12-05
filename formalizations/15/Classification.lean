import LastCycle

/-! The two exceptional small classes and the full classification. -/
namespace CyclicDescents
open Equiv Equiv.Perm Finset

private def smallClosure (k : ℕ) : Prop :=
  ∀ q : Perm (Fin (k+1)), q.support.card=k →
    ∃ t : Perm (Fin (k+1)), t.support.card=k ∧
      ∀ i, t (next (next i)) < t (next i) ↔ q (next i) < q i

private instance (k : ℕ) : Decidable (smallClosure k) := by
  letI : Fintype (Perm (Fin (k+1))) := fintypePerm
  unfold smallClosure
  infer_instance

set_option maxRecDepth 10000 in
private theorem closure_two : smallClosure 2 := by decide +kernel

set_option maxRecDepth 16000 in
private theorem closure_three : smallClosure 3 := by decide +kernel

private theorem exceptional_closed {k : ℕ} (p : Perm (Fin (k+1)))
    (hk : k=2 ∨ k=3) (hp : p.cycleType={k}) : rotationsClosed p := by
  have hs : smallClosure k := hk.elim (fun h => h ▸ closure_two) (fun h => h ▸ closure_three)
  intro q hq
  have htype := (isConj_iff_cycleType_eq.mp hq).symm.trans hp
  have hcard : q.support.card=k := by rw [←sum_cycleType,htype,Multiset.sum_singleton]
  obtain ⟨t,ht,hr⟩ := hs q hcard
  have htc : t.cycleType={k} := by
    obtain rfl|rfl := hk
    · rw [(card_support_eq_two.mp ht).isCycle.cycleType,ht]
    · exact (card_support_eq_three_iff.mp ht).cycleType
  exact ⟨t,isConj_iff_cycleType_eq.mpr (hp.trans htc.symm),by simpa only [mem_cdes] using hr⟩

/-- Adin–Hegedüs–Roichman Conjecture 7.12, for symmetric groups on at least two points. -/
theorem rotation_classification {k : ℕ} (hk : 0<k) (p : Perm (Fin (k+1))) :
    rotationsClosed p ↔ (k=2 ∨ k=3) ∧ p.cycleType={k} := by
  constructor
  · intro H
    have hne : p≠1 := fun he => identity_not_closed hk (he ▸ H)
    have hpos := card_cycleType_pos.mpr hne
    have htwo : ¬ 2 ≤ p.cycleFactorsFinset.card := fun h => not_closed_two_cycles hk p h H
    have hsize : p.cycleType.card=p.cycleFactorsFinset.card := by
      simp only [Finset.card,cycleType_def,Multiset.card_map]
    have hone : p.cycleFactorsFinset.card=1 := by omega
    have hc : p.IsCycle := card_cycleType_eq_one.mp (hsize.trans hone)
    obtain ⟨w,hw⟩ : ∃ w, p w=w := by
      by_contra! hf
      exact not_closed_without_fixed_points hk p hf H
    have hsup := hc.two_le_card_support
    have hsub : p.support.card < k+1 := by
      have hproper : p.support ⊂ univ := ssubset_univ_iff.mpr (fun h =>
        (mem_support.mp (show w∈p.support from h ▸ mem_univ w)) hw)
      have h := card_lt_card hproper
      simpa only [card_univ,Fintype.card_fin] using h
    have huk : 2≤k := by omega
    have hu (y : Fin (k+1)) (hy : p y=y) : y=w := by
      by_contra h
      exact one_cycle_two_fixed huk p hone hy hw h H
    have hfc : Fintype.card (Function.fixedPoints p)=1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨w,hw⟩,fun y => Subtype.ext (hu y.val y.prop)⟩
    rw [card_fixedPoints,Fintype.card_fin,sum_cycleType] at hfc
    have he : p.support.card=k := by omega
    have ht : p.cycleType={k} := hc.cycleType.trans (by rw [he])
    refine ⟨?_,ht⟩
    by_contra! h
    obtain ⟨a,ha⟩ : ∃ a, k=a+4 := ⟨k-4,by omega⟩
    subst k
    exact single_long_cycle_not_closed a p ht H
  · rintro ⟨h,hp⟩
    exact exceptional_closed p h hp

#print axioms rotation_classification
end CyclicDescents
