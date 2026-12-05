import AdmissibleDeterminant

/-! Split a deletion order at a designated cell.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.FirstExitFormula
open scoped BigOperators

variable {C : Type} [DecidableEq C]
variable (pre : C → C → Prop) [DecidableRel pre]

theorem mem_labelOrders {s : Finset C} {xs : List C} :
    xs ∈ labelOrders pre s ↔
      xs.Nodup ∧ xs.toFinset = s ∧ xs.Pairwise (fun a b => ¬ pre b a) := by
  simp only [labelOrders, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp.nodup_iff.mpr s.nodup_toList,
      (List.toFinset_eq_of_perm _ _ hp).trans s.toList_toFinset, h⟩
  · rintro ⟨hn, he, h⟩
    exact ⟨List.perm_of_nodup_nodup_toFinset_eq hn s.nodup_toList
      (he.trans s.toList_toFinset.symm), h⟩

/-- Residual sets immediately before the pivot. Every cell in `new` is still unfilled. -/
noncomputable def pivotResiduals (s t new : Finset C) (x : C) : Finset (Finset C) := by
  classical
  exact s.powerset.filter fun u => t ⊆ u ∧ Good pre u ∧ x ∈ available pre u ∧ new ⊆ u

@[simp] theorem mem_pivotResiduals {s t new u : Finset C} {x : C} :
    u ∈ pivotResiduals pre s t new x ↔
      u ⊆ s ∧ t ⊆ u ∧ Good pre u ∧ x ∈ available pre u ∧ new ⊆ u := by
  classical
  simp [pivotResiduals]

section
variable [Fintype C]

private theorem split_at_pivot {s t : Finset C} {x : C} {as bs : List C}
    (hs : Good pre s) (ht : Good pre t) (hts : t ⊆ s)
    (hl : as ++ x :: bs ∈ labelOrders pre (s \ t)) :
    let u := s \ as.toFinset
    u ⊆ s ∧ t ⊆ u ∧ Good pre u ∧ x ∈ available pre u ∧
      as ∈ labelOrders pre (s \ u) ∧ bs ∈ labelOrders pre (u.erase x \ t) := by
  dsimp
  obtain ⟨hn, he, hp⟩ := (mem_labelOrders pre).mp hl
  rw [List.toFinset_append] at he
  obtain ⟨hna, hnb, hdis⟩ := List.nodup_append'.mp hn
  obtain ⟨hpa, hpb, hcross⟩ := List.pairwise_append.mp hp
  have hleft : as.toFinset ⊆ s \ t := by
    intro y hy
    rw [← he]
    exact Finset.mem_union_left _ hy
  have hright (y : C) :
      y ∈ (x :: bs).toFinset ↔ y ∈ (s \ as.toFinset) \ t := by
    constructor
    · intro hy
      have hs' : y ∈ s \ t := he ▸ Finset.mem_union_right _ hy
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs').1, ?_⟩,
        (Finset.mem_sdiff.mp hs').2⟩
      intro hy'
      exact List.disjoint_left.mp hdis (List.mem_toFinset.mp hy') (List.mem_toFinset.mp hy)
    · intro hy
      have hy' := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1
      have hs' : y ∈ s \ t := Finset.mem_sdiff.mpr ⟨hy'.1, (Finset.mem_sdiff.mp hy).2⟩
      rw [← he, Finset.mem_union] at hs'
      exact hs'.resolve_left hy'.2
  have hts' : t ⊆ s \ as.toFinset := by
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨hts hy, fun h => (Finset.mem_sdiff.mp (hleft h)).2 hy⟩
  have hx : x ∈ (s \ as.toFinset) \ t :=
    (hright x).mp (List.mem_toFinset.mpr List.mem_cons_self)
  refine ⟨Finset.sdiff_subset, hts', ?_, (mem_av pre).mpr ⟨(Finset.mem_sdiff.mp hx).1, ?_⟩,
    (mem_labelOrders pre).mpr ⟨hna, ?_, hpa⟩, (mem_labelOrders pre).mpr ⟨hnb.of_cons, ?_, hpb.of_cons⟩⟩
  · intro y hy z hyz
    have hz := hs y (Finset.mem_sdiff.mp hy).1 z hyz
    refine Finset.mem_sdiff.mpr ⟨hz, fun hza => ?_⟩
    have hyt : y ∉ t := fun h => (Finset.mem_sdiff.mp (hleft hza)).2 (ht y h z hyz)
    have hyr := (hright y).mpr (Finset.mem_sdiff.mpr ⟨hy, hyt⟩)
    exact hcross z (List.mem_toFinset.mp hza) y (List.mem_toFinset.mp hyr) hyz
  · intro y hy hyx
    have hy' := Finset.mem_erase.mp hy
    have hyt : y ∉ t := fun h => (Finset.mem_sdiff.mp hx).2 (ht y h x hyx)
    have hyr := List.mem_toFinset.mp ((hright y).mpr (Finset.mem_sdiff.mpr ⟨hy'.2, hyt⟩))
    exact (List.pairwise_cons.mp hpb).1 y ((List.mem_cons.mp hyr).resolve_left hy'.1) hyx
  · ext y
    simp only [Finset.mem_sdiff]
    exact ⟨fun hy => ⟨(Finset.mem_sdiff.mp (hleft hy)).1, fun h => h.2 hy⟩,
      fun ⟨hy, hn⟩ => by_contra fun h => hn ⟨hy, h⟩⟩
  · have hh : (x :: bs).toFinset = (s \ as.toFinset) \ t := Finset.ext hright
    rw [List.toFinset_cons] at hh
    have hnxb : x ∉ bs.toFinset := by simpa using (List.nodup_cons.mp hnb).1
    simpa only [Finset.erase_insert hnxb, Finset.erase_sdiff_comm] using
      congrArg (fun v : Finset C => v.erase x) hh

private theorem join_at_pivot {s t u : Finset C} {x : C} {as bs : List C}
    (hus : u ⊆ s) (htu : t ⊆ u) (hu : Good pre u) (ht : Good pre t)
    (hx : x ∈ available pre u) (hxt : x ∉ t)
    (ha : as ∈ labelOrders pre (s \ u)) (hb : bs ∈ labelOrders pre (u.erase x \ t)) :
    as ++ x :: bs ∈ labelOrders pre (s \ t) := by
  obtain ⟨hna, hea, hpa⟩ := (mem_labelOrders pre).mp ha
  obtain ⟨hnb, heb, hpb⟩ := (mem_labelOrders pre).mp hb
  have hx' : x ∈ available pre (u \ t) := by
    rw [available_diff pre u t ht]
    exact Finset.mem_filter.mpr ⟨hx, hxt⟩
  have hxc := (mem_av pre).mp hx'
  have hbr : (x :: bs).toFinset = u \ t := by
    rw [List.toFinset_cons, heb, Finset.erase_sdiff_comm, Finset.insert_erase hxc.1]
  have hsep {a : C} (ham : a ∈ as) : a ∉ u :=
    (Finset.mem_sdiff.mp (hea ▸ List.mem_toFinset.mpr ham)).2
  have hrear {b : C} (hbm : b ∈ x :: bs) : b ∈ u :=
    (Finset.mem_sdiff.mp (hbr ▸ List.mem_toFinset.mpr hbm)).1
  refine (mem_labelOrders pre).mpr ⟨List.nodup_append'.mpr ⟨hna, ?_, ?_⟩, ?_,
    List.pairwise_append.mpr ⟨hpa, ?_, fun a ham b hbm hab => hsep ham (hu b (hrear hbm) a hab)⟩⟩
  · exact List.nodup_cons.mpr ⟨fun h => Finset.notMem_erase x u
      (Finset.mem_sdiff.mp (heb ▸ List.mem_toFinset.mpr h)).1, hnb⟩
  · exact List.disjoint_left.mpr (fun _ ham hbm => hsep ham (hrear hbm))
  · rw [List.toFinset_append, hea, hbr]
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hy : y ∈ u
    · simp [hy, hus hy]
    · have hyt : y ∉ t := fun h => hy (htu h)
      simp [hy, hyt]
  · refine List.pairwise_cons.mpr ⟨fun b hbm => hxc.2 b ?_, hpb⟩
    rw [← Finset.erase_sdiff_comm, ← heb]
    exact List.mem_toFinset.mpr hbm

omit [DecidableEq C] [Fintype C] in
private theorem pivot_append_inj {x : C} {as bs cs ds : List C}
    (ha : x ∉ as) (hc : x ∉ cs) (he : as ++ x :: bs = cs ++ x :: ds) :
    as = cs ∧ bs = ds := by
  induction as generalizing cs with
  | nil =>
    cases cs with
    | nil => simpa using he
    | cons c cs =>
      have h := (List.cons.inj he).1
      exact (hc (List.mem_cons.mpr (Or.inl h))).elim
  | cons a as ih =>
    cases cs with
    | nil =>
      have h := (List.cons.inj he).1
      exact (ha (List.mem_cons.mpr (Or.inl h.symm))).elim
    | cons c cs =>
      obtain ⟨hac, he'⟩ := List.cons.inj he
      obtain ⟨hc', hb'⟩ := ih (fun h => ha (List.mem_cons_of_mem _ h))
        (fun h => hc (List.mem_cons_of_mem _ h)) he'
      exact ⟨by rw [hac, hc'], hb'⟩

private theorem pivot_not_prefix {s u : Finset C} {x : C} {as : List C}
    (hx : x ∈ available pre u) (ha : as ∈ labelOrders pre (s \ u)) : x ∉ as := by
  intro h
  have hm : x ∈ s \ u := ((mem_labelOrders pre).mp ha).2.1 ▸ List.mem_toFinset.mpr h
  exact (Finset.mem_sdiff.mp hm).2 ((mem_av pre).mp hx).1

/-- The pivot determines a unique residual set. Within that fiber, the prefix
and suffix orders can be chosen independently. -/
theorem orders_pivot_split (s t new : Finset C) (x : C)
    (hs : Good pre s) (ht : Good pre t) (hts : t ⊆ s) (hx : x ∈ s \ t)
    (hnew : ∀ u : Finset C, Good pre u → x ∈ u → new ⊆ u) :
    (labelOrders pre (s \ t)).card =
      ∑ u ∈ pivotResiduals pre s t new x,
        (labelOrders pre (s \ u)).card * (labelOrders pre (u.erase x \ t)).card := by
  classical
  let pieces (u : Finset C) := (labelOrders pre (s \ u)) ×ˢ (labelOrders pre (u.erase x \ t))
  let join (p : List C × List C) := p.1 ++ x :: p.2
  have hj : labelOrders pre (s \ t) = (pivotResiduals pre s t new x).biUnion
      (fun u => (pieces u).image join) := by
    ext xs
    constructor
    · intro hxs
      have hm : x ∈ xs := List.mem_toFinset.mp (((mem_labelOrders pre).mp hxs).2.1.symm ▸ hx)
      obtain ⟨as, bs, rfl⟩ := List.append_of_mem hm
      obtain ⟨hus, htu, hu, hav, ha, hb⟩ := split_at_pivot pre hs ht hts hxs
      exact Finset.mem_biUnion.mpr ⟨_, (mem_pivotResiduals pre).mpr
        ⟨hus, htu, hu, hav, hnew _ hu ((mem_av pre).mp hav).1⟩,
        Finset.mem_image.mpr ⟨(as, bs), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩
    · intro hxs
      obtain ⟨u, hu, hxs⟩ := Finset.mem_biUnion.mp hxs
      obtain ⟨hus, htu, hu', hav, _⟩ := (mem_pivotResiduals pre).mp hu
      obtain ⟨⟨as, bs⟩, hp, rfl⟩ := Finset.mem_image.mp hxs
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact join_at_pivot pre hus htu hu' ht hav (Finset.mem_sdiff.mp hx).2 ha hb
  rw [hj, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro u hu
    have hav := ((mem_pivotResiduals pre).mp hu).2.2.2.1
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro p hp q hq he
    obtain ⟨ha, hb⟩ := pivot_append_inj
      (pivot_not_prefix pre hav (Finset.mem_product.mp hp).1)
      (pivot_not_prefix pre hav (Finset.mem_product.mp hq).1) he
    exact Prod.ext ha hb
  · intro u hu v hv huv
    refine Finset.disjoint_left.mpr ?_
    intro xs hxu hxv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxu
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hxv
    have hu' := (mem_pivotResiduals pre).mp hu
    have hv' := (mem_pivotResiduals pre).mp hv
    have hp' := (Finset.mem_product.mp hp).1
    have hq' := (Finset.mem_product.mp hq).1
    have hprefix := (pivot_append_inj
      (pivot_not_prefix pre hv'.2.2.2.1 hq') (pivot_not_prefix pre hu'.2.2.2.1 hp') he).1
    have hsets : s \ u = s \ v := by
      rw [← ((mem_labelOrders pre).mp hp').2.1, ← ((mem_labelOrders pre).mp hq').2.1, hprefix]
    apply huv
    ext y
    have hdiff := Finset.ext_iff.mp hsets y
    simp only [Finset.mem_sdiff] at hdiff
    constructor
    · intro hy
      by_contra hn
      exact ((hdiff.mpr ⟨hu'.1 hy, hn⟩).2) hy
    · intro hy
      by_contra hn
      exact ((hdiff.mp ⟨hv'.1 hy, hn⟩).2) hy

end

/-- Reindex the cells of an order by an embedding that preserves the comparisons
on the cell set in question. -/
theorem orders_equiv {D : Type} [DecidableEq D] (rel : D → D → Prop) [DecidableRel rel]
    (f : C ↪ D) (s : Finset C)
    (hf : ∀ a ∈ s, ∀ b ∈ s, rel (f a) (f b) ↔ pre a b) :
    (labelOrders rel (s.map f)).card = (labelOrders pre s).card := by
  have hmap (as : List C) : (as.map f).toFinset = as.toFinset.map f := by
    ext a
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map]
  have hlift (bs : List D) (h : ∀ b ∈ bs, b ∈ s.map f) : ∃ as : List C, as.map f = bs := by
    induction bs with
    | nil => exact ⟨[], rfl⟩
    | cons b bs ih =>
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (h b List.mem_cons_self)
      obtain ⟨as, rfl⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
      exact ⟨a :: as, rfl⟩
  have hpair {as : List C} (h : as.toFinset = s) :
      (as.map f).Pairwise (fun a b => ¬ rel b a) ↔ as.Pairwise (fun a b => ¬ pre b a) := by
    rw [List.pairwise_map]
    have hm {a : C} (ha : a ∈ as) : a ∈ s := h ▸ List.mem_toFinset.mpr ha
    constructor
    · intro hp
      exact hp.imp_of_mem fun {a b} ha hb hl hr => hl ((hf b (hm hb) a (hm ha)).mpr hr)
    · intro hp
      exact hp.imp_of_mem fun {a b} ha hb hl hr => hl ((hf b (hm hb) a (hm ha)).mp hr)
  have he : labelOrders rel (s.map f) = (labelOrders pre s).image (List.map f) := by
    ext bs
    constructor
    · intro hb
      obtain ⟨hn, he, hp⟩ := (mem_labelOrders rel).mp hb
      obtain ⟨as, rfl⟩ := hlift bs (fun b hm => he ▸ List.mem_toFinset.mpr hm)
      have hs := Finset.map_injective f ((hmap as).symm.trans he)
      exact Finset.mem_image.mpr ⟨as, (mem_labelOrders pre).mpr
        ⟨(List.nodup_map_iff f.injective).mp hn, hs, (hpair hs).mp hp⟩, rfl⟩
    · intro hb
      obtain ⟨as, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hn, hs, hp⟩ := (mem_labelOrders pre).mp ha
      exact (mem_labelOrders rel).mpr
        ⟨(List.nodup_map_iff f.injective).mpr hn, hs ▸ hmap as, (hpair hs).mpr hp⟩
  rw [he, Finset.card_image_of_injective _ (List.map_injective_iff.mpr f.injective)]

#print axioms orders_pivot_split
#print axioms orders_equiv

end AdmissibleTableaux.FirstExitFormula
