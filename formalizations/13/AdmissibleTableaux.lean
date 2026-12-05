import Mathlib

/-!
# Counting admissible tableaux by deletion of cells

Hrishikesh Huilgolkar. For Problem 6.8 of Du Preez et al. (arXiv:2412.18058).
An ordered list of cells records the positions of the labels in increasing order.
The recurrence uses only subsets of cells and precedence comparisons. This is
the independent deletion method in the manuscript, not the skew-determinant formula.
-/

namespace AdmissibleTableaux

variable {C : Type} [DecidableEq C] (before : C → C → Prop) [DecidableRel before]

/-- Independently enumerate every bijective labeling that respects the comparisons. -/
noncomputable def labelOrders (s : Finset C) : Finset (List C) :=
  s.toList.permutations.toFinset.filter (List.Pairwise fun x y => ¬ before y x)

private theorem mem_orders {s : Finset C} {xs : List C} :
    xs ∈ labelOrders before s ↔ xs.Nodup ∧ xs.toFinset = s ∧
      xs.Pairwise (fun x y => ¬ before y x) := by
  simp only [labelOrders, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp.nodup_iff.mpr s.nodup_toList,
      (List.toFinset_eq_of_perm _ _ hp).trans s.toList_toFinset, h⟩
  · rintro ⟨hn, he, h⟩
    exact ⟨List.perm_of_nodup_nodup_toFinset_eq hn s.nodup_toList
      (he.trans s.toList_toFinset.symm), h⟩

/-- Cells eligible for the next label when precisely the cells in `s` remain. -/
def available (s : Finset C) : Finset C :=
  s.filter fun x => ∀ y ∈ s.erase x, ¬ before y x

private theorem cons_mem {s : Finset C} {x : C} {xs : List C} :
    x :: xs ∈ labelOrders before s ↔
      x ∈ available before s ∧ xs ∈ labelOrders before (s.erase x) := by
  simp only [mem_orders, List.nodup_cons, List.toFinset_cons, List.pairwise_cons,
    available, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hx, hn⟩, rfl, hall, hp⟩
    have hx' : x ∉ xs.toFinset := by simpa using hx
    simp only [Finset.erase_insert hx', Finset.mem_insert_self, true_and]
    exact ⟨fun y hy => hall y (List.mem_toFinset.mp hy), hn, hp⟩
  · rintro ⟨⟨hx, hall⟩, hn, he, hp⟩
    have hnot : x ∉ xs := by
      intro h
      have h' : x ∈ s.erase x := he ▸ List.mem_toFinset.mpr h
      exact Finset.notMem_erase _ _ h'
    refine ⟨⟨hnot, hn⟩, ?_, ?_, hp⟩
    · rw [he, Finset.insert_erase hx]
    · intro y hy
      exact hall y (he ▸ List.mem_toFinset.mpr hy)

private theorem orders_split (s : Finset C) (hs : s.Nonempty) :
    labelOrders before s = (available before s).biUnion
      (fun x => (labelOrders before (s.erase x)).image (List.cons x)) := by
  ext xs
  cases xs with
  | nil =>
    simp [mem_orders, hs.ne_empty.symm]
  | cons x xs =>
    simp [cons_mem]

private theorem count_step (s : Finset C) (hs : s.Nonempty) :
    (labelOrders before s).card =
      ∑ x ∈ available before s, (labelOrders before (s.erase x)).card := by
  rw [orders_split before s hs, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v, _, h⟩ := Finset.mem_image.mp hz'
    exact hxy (List.cons.inj h).1.symm

/-- Transfer recurrence. A table indexed by subsets reuses the same smaller count. -/
def subsetCount : ℕ → Finset C → ℕ
  | 0, s => if s = ∅ then 1 else 0
  | k + 1, s => ∑ x ∈ available before s, subsetCount k (s.erase x)

theorem count_labelOrders (s : Finset C) :
    (labelOrders before s).card = subsetCount before s.card s := by
  generalize he : s.card = k
  induction k generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp he
    subst s
    have hempty : labelOrders before ∅ = {[]} := by
      ext xs
      cases xs <;> simp [mem_orders]
    simp [hempty, subsetCount]
  | succ k ih =>
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    rw [count_step before s hs, subsetCount]
    apply Finset.sum_congr rfl
    intro x hx
    exact ih _ (by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hx).1, he]; omega)

/-- A cell consists of its column and its row measured from the top, both zero-based. -/
abbrev Cell {w : ℕ} (h : Fin w → ℕ) := (j : Fin w) × Fin (h j)

/-- Comparisons down a column, across an ordinary row, and across a bottom-justified row. -/
def tableauBefore {w : ℕ} (h : Fin w → ℕ) (a b : Cell h) : Prop :=
  (a.1 = b.1 ∧ a.2.val < b.2.val) ∨
  (a.1 < b.1 ∧ (a.2.val = b.2.val ∨ h a.1 - a.2.val = h b.1 - b.2.val))

instance {w : ℕ} (h : Fin w → ℕ) : DecidableRel (tableauBefore h) :=
  fun _ _ => by unfold tableauBefore; infer_instance

/-- The subset formula for every shape, including the empty diagram. A Young
diagram uses nonincreasing column heights; the same formula also works for
arbitrary column heights. Label positions are listed from 1 through the size. -/
theorem admissible_tableau_count {w : ℕ} (h : Fin w → ℕ) :
    (labelOrders (tableauBefore h) Finset.univ).card =
      subsetCount (tableauBefore h) (Fintype.card (Cell h)) Finset.univ := by
  simpa using count_labelOrders (tableauBefore h) (Finset.univ : Finset (Cell h))

end AdmissibleTableaux

#print axioms AdmissibleTableaux.admissible_tableau_count
