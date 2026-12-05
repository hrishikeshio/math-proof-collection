import MarkedStages
import TableauGroupGeometry
import TableauSkewStages

/-! The split at the first cell of the last equal-height column group.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.Residual
open FirstExitFormula
open scoped BigOperators

variable {k m : ℕ}

/-- Possible preceding residual partitions. Components list the parts in
reverse order and range from zero to one less than the next height. -/
noncomputable def groupChoices (H : ℕ) (b : Fin (k + (m + 1)) → ℕ) :
    Finset (Fin k → Fin H) := by
  classical
  exact Finset.univ.filter fun q => Monotone q ∧ ∀ i, left b i ≤ (q i).val

@[simp] theorem mem_groupChoices {H : ℕ} {b : Fin (k + (m + 1)) → ℕ} {q : Fin k → Fin H} :
    q ∈ groupChoices H b ↔ Monotone q ∧ ∀ i, left b i ≤ (q i).val := by
  classical
  simp [groupChoices]

private theorem group_new_subset (H : ℕ) (h a : Fin k → ℕ) :
    newCells (m := m) H h ⊆ cells (group H h) (group H a) := by
  rintro ⟨j,x⟩ hx
  rw [mem_cells]
  change group H h j - x.val ≤ group H a j
  revert x hx
  refine Fin.addCases ?_ ?_ j
  · intro i x hi
    have hlt := i.isLt
    have hi' : k ≤ i.val := (Finset.mem_filter.mp hi).2
    omega
  · intro i x _
    simp [group]

private theorem profile_at_new {H : ℕ} {h : Fin k → ℕ} {s : Finset (Cell (group (m := m) H h))}
    (hp : 0 < H) (hs : Good (tableauBefore (group H h)) s) (hnew : newCells H h ⊆ s) :
    profile (group H h) s = group H (left (profile (group H h) s)) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [group, left]
  · intro i
    let c : Cell (group (m := m) H h) :=
      ⟨Fin.natAdd k i, ⟨0, by simpa [group] using hp⟩⟩
    have hc : c ∈ newCells H h := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change k ≤ k + i.val
      omega
    have hlow := mem_cells.mp ((cells_profile hs).symm ▸ hnew hc)
    change group H h (Fin.natAdd k i) - 0 ≤ profile (group H h) s (Fin.natAdd k i) at hlow
    have hhigh : profile (group H h) s (Fin.natAdd k i) ≤ group H h (Fin.natAdd k i) :=
      profile_le _ _ _
    simp [group] at hlow hhigh ⊢
    exact le_antisymm hhigh hlow

private theorem target_le_enter {H : ℕ} {a : Fin k → ℕ} {b : Fin (k + (m + 1)) → ℕ}
    (hb : ∀ j, b j < H) (hba : left b ≤ a) : b ≤ enter H a := by
  intro i
  change b i ≤ enter H a i
  refine Fin.addCases ?_ ?_ i
  · intro i
    simpa [left, enter] using hba i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [enter] using (show b (Fin.natAdd k (0 : Fin (m + 1))) ≤ H - 1 by
        have := hb (Fin.natAdd k (0 : Fin (m + 1))); omega)
    · have hh := hb (Fin.natAdd k i.succ)
      simp [enter]
      omega

private theorem target_le_shape {H : ℕ} {h : Fin k → ℕ} {b : Fin (k + (m + 1)) → ℕ}
    (hH : ∀ i, H < h i) (hb : ∀ j, b j < H) : b ≤ group H h := by
  intro i
  change b i ≤ group H h i
  refine Fin.addCases ?_ ?_ i
  · intro i
    simpa [group] using ((hb (i.castAdd (m + 1))).trans (hH i)).le
  · intro i
    simpa [group] using (hb (Fin.natAdd k i)).le

/-- Pivot residuals are exactly partitions of the old prefix subject to the
new height bound and to retaining the prescribed final cells. -/
private theorem candidate_residual {H : ℕ} {h : Fin k → ℕ} {b : Fin (k + (m + 1)) → ℕ}
    (hp : 0 < H) (hs : Antitone (group (m := m) H h)) (hH : ∀ i, H < h i)
    (hb : ∀ j, b j < H) {q : Fin k → Fin H} (hq : q ∈ groupChoices H b) :
    (cells (group H h) (group H (fun i => (q i).val))) ∈
      pivotResiduals (tableauBefore (group H h)) Finset.univ (cells (group H h) b)
        (newCells H h) (pivot H h hp) := by
  obtain ⟨hmon,hle⟩ := mem_groupChoices.mp hq
  have hmono : Monotone (fun i => (q i).val) := fun _ _ hi => hmon hi
  have hqbound (i : Fin k) : (q i).val < H := (q i).isLt
  have hqh : (fun i => (q i).val) ≤ h := fun i => ((hqbound i).trans (hH i)).le
  refine (mem_pivotResiduals _).mpr ⟨Finset.subset_univ _, ?_,
    good_cells hs (valid_of_mono _ (group_mono hmono fun i => (hqbound i).le)),
    (pivot_available_iff hp hs hqh).mpr hqbound, group_new_subset H h _⟩
  apply cells_mono
  intro i
  change b i ≤ group H (fun j => (q j).val) i
  refine Fin.addCases ?_ ?_ i
  · intro i
    simpa [group, left] using hle i
  · intro i
    simpa [group] using (hb (Fin.natAdd k i)).le

private theorem residual_candidate {H : ℕ} {h : Fin k → ℕ} {b : Fin (k + (m + 1)) → ℕ}
    (hp : 0 < H) (hs : Antitone (group (m := m) H h)) (hH : ∀ i, H < h i)
    {u : Finset (Cell (group (m := m) H h))}
    (hu : u ∈ pivotResiduals (tableauBefore (group H h)) Finset.univ
      (cells (group H h) b) (newCells H h) (pivot H h hp))
    (hb : ∀ j, b j < H) :
    ∃ q ∈ groupChoices H b, cells (group H h) (group H (fun i => (q i).val)) = u := by
  obtain ⟨_,ht,hu,hpiv,hnew⟩ := (mem_pivotResiduals _).mp hu
  let a := left (profile (group H h) u)
  have he : cells (group H h) (group H a) = u := by
    rw [← profile_at_new hp hu hnew, cells_profile hu]
  have hah : a ≤ h := by
    intro i
    have hh : profile (group H h) u (i.castAdd (m+1)) ≤ group H h (i.castAdd (m+1)) :=
      profile_le _ _ _
    simpa [a, left, group] using hh
  have hal : ∀ i, a i < H := (pivot_available_iff hp hs hah).mp (he.symm ▸ hpiv)
  have hval : valid (group H h) (group H a) := valid_of_good_cells hs (he.symm ▸ hu)
  let q : Fin k → Fin H := fun i => ⟨a i, hal i⟩
  refine ⟨q, mem_groupChoices.mpr ⟨?_, ?_⟩, he⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hj
    · exact le_rfl
    have hlt : i.castAdd (m + 1) < j.castAdd (m + 1) := hj
    have hj' : group H a (j.castAdd (m + 1)) < group H h (j.castAdd (m + 1)) := by
      simpa [group] using (hal j).trans (hH j)
    simpa [group, q] using hval _ _ hlt hj'
  · intro i
    have ht' := (cells_subset_iff (target_le_shape hH hb)).mp (he.symm ▸ ht)
    simpa [group, left, q] using ht' (i.castAdd (m+1))

/-- Split the actual order count at its forced entry to the last group,
then evaluate the remaining skew interval by Aitken's determinant. -/
theorem group_split {H : ℕ} {h : Fin k → ℕ} {b : Fin (k + (m + 1)) → ℕ}
    (hp : 0 < H) (hh : Antitone h) (hH : ∀ i, H < h i)
    (hbm : Monotone b) (hb : ∀ j, b j < H) :
    ((labelOrders (tableauBefore (group H h)) (Finset.univ \ cells (group H h) b)).card : ℚ) =
      ∑ q ∈ groupChoices H b,
        ((labelOrders (tableauBefore h) (Finset.univ \ cells h (fun i => (q i).val))).card : ℚ) *
          skewWeight (enter H (fun i => (q i).val)) b := by
  classical
  let g := group (m := m) H h
  have hga : Antitone g := group_antitone hh fun i => (hH i).le
  have hx : pivot H h hp ∈ (Finset.univ \ cells g b) := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_cells]
    change ¬ group H h (Fin.natAdd k (0 : Fin (m + 1))) - 0 ≤ b (Fin.natAdd k (0 : Fin (m + 1)))
    simpa [group] using (Nat.not_le_of_lt (hb (Fin.natAdd k (0 : Fin (m + 1)))))
  rw [orders_pivot_split (tableauBefore g) Finset.univ (cells g b) (newCells H h) (pivot H h hp)
    (by simp [Good]) (good_cells hga (valid_of_mono g hbm)) (Finset.subset_univ _) hx
    (fun u hu hxu => pivot_forces_new hp u hu hxu), Nat.cast_sum]
  push_cast
  symm
  refine Finset.sum_bij (fun q _ => cells g (group H (fun i => (q i).val))) ?_ ?_ ?_ ?_
  · intro q hq
    exact candidate_residual hp hga hH hb hq
  · intro q hq r hr he
    have hqle : (fun i => (q i).val) ≤ h := fun i => ((q i).isLt.trans (hH i)).le
    have hrle : (fun i => (r i).val) ≤ h := fun i => ((r i).isLt.trans (hH i)).le
    have heq : group (m := m) H (fun i => (q i).val) = group H (fun i => (r i).val) := by
      exact le_antisymm ((cells_subset_iff (group_le_group hqle)).mp he.le)
        ((cells_subset_iff (group_le_group hrle)).mp he.ge)
    funext i
    apply Fin.ext
    simpa [group] using congrFun heq (i.castAdd (m + 1))
  · intro u hu
    obtain ⟨q, hq, he⟩ := residual_candidate hp hga hH hu hb
    exact ⟨q, hq, he⟩
  · intro q hq
    let a : Fin k → ℕ := fun i => (q i).val
    obtain ⟨hqm,hqb⟩ := mem_groupChoices.mp hq
    have hqa : a ≤ h := fun i => ((q i).isLt.trans (hH i)).le
    have he : (labelOrders (tableauBefore g) (Finset.univ \ cells g (group H a))).card =
        (labelOrders (tableauBefore h) (Finset.univ \ cells h a)).card := by
      rw [← oldEmbed_sdiff]
      exact orders_equiv _ _ _ _ fun a _ b _ => oldEmbed_before_iff H h a b
    rw [he, erase_pivot hp hqa]
    rw [orders_eq_aitken hga (enter_le_group hqa) (target_le_enter hb hqb)
      (enter_mono (fun _ _ hi => hqm hi) (fun i => (q i).isLt)) hbm]

#print axioms group_split
end AdmissibleTableaux.Residual
