import Mathlib

/-! Classical cyclic descent sets of a conjugacy class. Hrishikesh Huilgolkar.
The obstruction below uses the actual disjoint cycles of a permutation. -/
noncomputable section
namespace CyclicDescents
open Equiv Equiv.Perm Finset
variable {α : Type*} [Fintype α] [LinearOrder α]

theorem omitted_in_cycle {p c : Perm α} (hc : c ∈ p.cycleFactorsFinset)
    {S : Finset α} (hS : StrictMonoOn p S) : ∃ x ∈ c.support, x ∉ S := by
  by_contra! h
  obtain ⟨hcycle,hcp⟩ := mem_cycleFactorsFinset_iff.mp hc
  let f : c.support → c.support := fun x => ⟨c x,apply_mem_support.mpr x.prop⟩
  have hf : StrictMono f := by
    intro x y hxy
    change c x < c y
    rw [hcp x x.prop,hcp y y.prop]
    exact hS (h _ x.prop) (h _ y.prop) hxy
  obtain ⟨x,hx⟩ := hcycle.nonempty_support
  have he := congrFun hf.eq_id (⟨x,hx⟩ : c.support)
  exact mem_support.mp hx (congrArg Subtype.val he)

private def missing {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (c : p.cycleFactorsFinset) : (Sᶜ : Finset α) :=
  ⟨(omitted_in_cycle c.prop hS).choose,mem_compl.mpr (omitted_in_cycle c.prop hS).choose_spec.2⟩

private theorem missing_mem {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (c : p.cycleFactorsFinset) : (missing hS c : α) ∈ (c : Perm α).support :=
  (omitted_in_cycle c.prop hS).choose_spec.1

private theorem missing_injective {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S) :
    Function.Injective (missing hS) := by
  intro c d he
  have h := congrArg Subtype.val he
  apply Subtype.ext
  exact ((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff c c.prop _).2 (missing_mem hS c)).trans
    (by rw [h]; exact ((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff d d.prop _).2 (missing_mem hS d)).symm)

/-- An increasing sequence omits at least one position in every moving cycle. -/
theorem increasing_length_bound {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S) :
    S.card + p.cycleFactorsFinset.card ≤ Fintype.card α := by
  have h := Finset.card_le_card_of_injective (missing_injective hS)
  rw [card_compl] at h
  have h' := Finset.card_le_univ S
  omega

private theorem missing_onto {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (he : S.card+p.cycleFactorsFinset.card=Fintype.card α) : Function.Surjective (missing hS) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨missing_injective hS,?_⟩).2
  simp only [Fintype.card_coe,card_compl]
  omega

theorem fixed_in_maximum {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (he : S.card+p.cycleFactorsFinset.card=Fintype.card α) {j : α} (hj : p j=j) : j∈S := by
  by_contra hn
  obtain ⟨c,hc⟩ := missing_onto hS he (⟨j,mem_compl.mpr hn⟩ : (Sᶜ : Finset α))
  have hh := missing_mem hS c
  have hj' : (missing hS c : α) = j := congrArg Subtype.val hc
  rw [hj'] at hh
  exact mem_support.mp hh (((mem_cycleFactorsFinset_iff.mp c.prop).2 j hh).trans hj)

theorem unique_missing_in_maximum {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (he : S.card+p.cycleFactorsFinset.card=Fintype.card α) {c : Perm α} (hc : c∈p.cycleFactorsFinset)
    {x y : α} (hx : x∈c.support) (hy : y∈c.support) (hx' : x∉S) (hy' : y∉S) : x=y := by
  have point {z : α} (hz : z∈c.support) (hz' : z∉S) : (missing hS ⟨c,hc⟩ : α) = z := by
    obtain ⟨d,hd⟩ := missing_onto hS he (⟨z,mem_compl.mpr hz'⟩ : (Sᶜ : Finset α))
    have hd' : (missing hS d : α) = z := congrArg Subtype.val hd
    have hz'' := missing_mem hS d
    rw [hd'] at hz''
    have heq : d = ⟨c,hc⟩ := Subtype.ext (((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ d.prop _).2 hz'').trans
      ((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ hc _).2 hz).symm)
    simpa only [←heq] using hd'
  exact (point hx hx').symm.trans (point hy hy')

/-- Each transition out of a finite subset has a transition back into it. -/
private theorem return_crossing (c : Perm α) (T : Finset α) {x : α} (hx : x∈T) (hx' : c x∉T) :
    ∃ y ∉ T, c y∈T := by
  by_contra! h
  have ht (z : T) : c.symm z ∈ T := by
    by_contra hz
    exact h _ hz (by simp)
  let g : T → T := fun z => ⟨c.symm z, ht z⟩
  have hg : Function.Injective g := fun _ _ he => Subtype.ext (c.symm.injective (congrArg Subtype.val he))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hg (⟨x,hx⟩ : T)
  have hh : c.symm z = x := congrArg Subtype.val hz
  exact hx' (by rw [←hh,c.apply_symm_apply]; exact z.prop)

/-- A maximum increasing sequence containing a fixed point forces every image
to stay on the same side of that fixed point. -/
theorem fixed_point_separates {p : Perm α} {S : Finset α} (hS : StrictMonoOn p S)
    (he : S.card+p.cycleFactorsFinset.card=Fintype.card α) {j : α} (hj : p j=j)
    (x : α) : p x < j ↔ x < j := by
  have hjS := fixed_in_maximum hS he hj
  let T : Finset α := univ.filter (· < j)
  have hT (u : α) : u ∈ T ↔ u < j := by simp [T]
  have forwards (u : α) (hu : u<j) : p u < j := by
    by_contra! hh
    have hmu : p u ≠ u := by intro h; rw [h] at hh; exact hu.not_ge hh
    let c := p.cycleOf u
    have hc : c ∈ p.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hmu)
    have hcu : c u=p u := cycleOf_apply_self p u
    obtain ⟨v,hv,hv'⟩ := return_crossing c T ((hT u).2 hu) (by rw [hcu,hT]; exact hh.not_gt)
    have hvj : j ≤ v := le_of_not_gt (fun h => hv ((hT v).2 h))
    have hcvj := (hT (c v)).1 hv'
    have huv : u∈c.support := mem_support.mpr (by rwa [hcu])
    have hvv : v∈c.support := mem_support.mpr (by intro h; rw [h] at hcvj; exact hvj.not_gt hcvj)
    have hpvc := (mem_cycleFactorsFinset_iff.mp hc).2 v hvv
    have hu' : u ∉ S := fun h => hh.not_gt (by simpa only [hj] using hS h hjS hu)
    have hv' : v ∉ S := by
      intro h
      have ha := hS.monotoneOn hjS h hvj
      rw [hj,←hpvc] at ha; exact hcvj.not_ge ha
    have heq := unique_missing_in_maximum hS he hc huv hvv hu' hv'
    exact hu.not_ge (heq ▸ hvj)
  refine ⟨?_,forwards x⟩
  intro hx
  by_contra hn
  obtain ⟨u,hu,hu'⟩ := return_crossing p.symm T ((hT _).2 hx) (by simpa [hT] using hn)
  have hless := forwards _ ((hT _).1 hu')
  exact hu ((hT _).2 (by simpa using hless))

#print axioms increasing_length_bound
#print axioms fixed_point_separates
end CyclicDescents
