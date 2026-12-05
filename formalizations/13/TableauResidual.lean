import AdmissibleDeterminant

/-! Residual column heights in bottom-aligned admissible tableaux.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.Residual
open FirstExitFormula
open scoped BigOperators

variable {w : ℕ}

/-- The remaining cells are the bottom `r j` cells of column `j`. -/
def cells (h r : Fin w → ℕ) : Finset (Cell h) :=
  Finset.univ.filter fun a => h a.1 - a.2.val ≤ r a.1

@[simp] theorem mem_cells {h r : Fin w → ℕ} {a : Cell h} :
    a ∈ cells h r ↔ h a.1 - a.2.val ≤ r a.1 := by
  simp [cells]

def lower (r : Fin w → ℕ) (j : Fin w) : Fin w → ℕ :=
  Function.update r j (r j - 1)

@[simp] theorem lower_self (r : Fin w → ℕ) (j : Fin w) : lower r j j = r j - 1 := by
  simp [lower]

theorem lower_other (r : Fin w → ℕ) {i j : Fin w} (hne : i ≠ j) :
    lower r j i = r i := by simp [lower, hne]

theorem lower_le (r : Fin w → ℕ) (j : Fin w) : lower r j ≤ r := by
  intro i
  by_cases hi : i = j
  · subst i; simp
  · simp [lower_other r hi]

theorem cells_mono (h : Fin w → ℕ) {r s : Fin w → ℕ} (hrs : r ≤ s) :
    cells h r ⊆ cells h s := fun a ha => mem_cells.mpr ((mem_cells.mp ha).trans (hrs a.1))

@[simp] theorem cells_full (h : Fin w → ℕ) : cells h h = Finset.univ := by
  ext a; simp

@[simp] theorem cells_zero (h : Fin w → ℕ) : cells h 0 = ∅ := by
  ext a
  have := a.2.isLt
  simp only [mem_cells, Pi.zero_apply, Finset.notMem_empty, iff_false]
  omega

/-- A started column has residual height at least that of every column to its left. -/
def valid (h r : Fin w → ℕ) : Prop :=
  ∀ i j, i < j → r j < h j → r i ≤ r j

theorem valid_of_mono (h : Fin w → ℕ) {r : Fin w → ℕ} (hr : Monotone r) :
    valid h r := fun _ _ hij _ => hr hij.le

theorem good_cells {h r : Fin w → ℕ} (hh : Antitone h) (hr : valid h r) :
    Good (tableauBefore h) (cells h r) := by
  rintro ⟨i,a⟩ ha ⟨j,b⟩ (⟨e, hv⟩ | ⟨hij, hv | hv⟩)
  · change i = j at e
    subst j
    rw [mem_cells] at ha ⊢
    change a.val < b.val at hv
    change h i - a.val ≤ r i at ha
    change h i - b.val ≤ r i
    omega
  · change a.val = b.val at hv
    rw [mem_cells] at ha ⊢
    change h i - a.val ≤ r i at ha
    change h j - b.val ≤ r j
    have hheight : h j ≤ h i := hh hij.le
    by_contra! hbad
    have hstarted : r j < h j := by omega
    have hbound := hr i j hij hstarted
    omega
  · change h i - a.val = h j - b.val at hv
    rw [mem_cells] at ha ⊢
    change h i - a.val ≤ r i at ha
    change h j - b.val ≤ r j
    by_contra! hbad
    have hstarted : r j < h j := by omega
    have hbound := hr i j hij hstarted
    omega

/-- The next label in column `j` goes in the highest remaining cell. -/
def top (h r : Fin w → ℕ) (j : Fin w) (hp : 0 < r j) (hb : r ≤ h) : Cell h :=
  ⟨j, ⟨h j - r j, Nat.sub_lt (hp.trans_le (hb j)) hp⟩⟩

theorem top_in {h r : Fin w → ℕ} {j : Fin w} (hp : 0 < r j) (hb : r ≤ h) :
    top h r j hp hb ∈ cells h r := by
  have hj := hb j
  rw [mem_cells]
  change h j - (h j - r j) ≤ r j
  omega

theorem erase_top (h r : Fin w → ℕ) (j : Fin w) (hp : 0 < r j) (hb : r ≤ h) :
    (cells h r).erase (top h r j hp hb) = cells h (lower r j) := by
  ext a
  obtain ⟨i,x⟩ := a
  by_cases hi : i = j
  · subst i
    rw [Finset.mem_erase]
    simp only [mem_cells, lower_self]
    have he : (⟨j,x⟩ : Cell h) = top h r j hp hb ↔ x.val = h j - r j := by
      simp [top, Fin.ext_iff]
    rw [ne_eq, he]
    change (x.val ≠ h j - r j ∧ h j - x.val ≤ r j) ↔ h j - x.val ≤ r j - 1
    have hx : x.val < h j := x.isLt
    have hh : r j ≤ h j := hb j
    omega
  · simp only [Finset.mem_erase, mem_cells, lower_other _ hi]
    exact and_iff_right (fun he => hi (congrArg Sigma.fst he))

/-- Eligibility compares the residual after the removal with every column on its left. -/
def eligible (r : Fin w → ℕ) (j : Fin w) : Prop :=
  0 < r j ∧ ∀ i < j, r i < r j

instance (r : Fin w → ℕ) : DecidablePred (eligible r) := fun j => by
  unfold eligible
  infer_instance

theorem top_available {h r : Fin w → ℕ} {j : Fin w} (hp : 0 < r j)
    (hh : Antitone h) (hb : r ≤ h) :
    top h r j hp hb ∈ available (tableauBefore h) (cells h r) ↔
      eligible r j := by
  rw [mem_av]
  refine ⟨?_, ?_⟩
  · intro ha
    refine ⟨hp, fun i hij => ?_⟩
    by_contra! hle
    have hji : r j ≤ h i := (hb j).trans (hh hij.le)
    let a : Cell h := ⟨i, ⟨h i - r j, by omega⟩⟩
    have hne : a ≠ top h r j hp hb := fun e => (ne_of_lt hij) (congrArg Sigma.fst e)
    have hmem : a ∈ cells h r := by
      rw [mem_cells]
      change h i - (h i - r j) ≤ r i
      omega
    apply ha.2 a (Finset.mem_erase.mpr ⟨hne, hmem⟩)
    have hbj : r j ≤ h j := hb j
    refine Or.inr ⟨hij, Or.inr ?_⟩
    change h i - (h i - r j) = h j - (h j - r j)
    omega
  · intro he
    refine ⟨top_in hp hb, ?_⟩
    rintro ⟨i,a⟩ ha (⟨e,ha'⟩ | ⟨hij, ha' | ha'⟩)
    · have hmem := mem_cells.mp (Finset.mem_erase.mp ha).2
      change h i - a.val ≤ r i at hmem
      change i = j at e
      subst i
      have hlt : a.val < h j - r j := ha'
      have hb' : r j ≤ h j := hb j
      omega
    · have hmem := mem_cells.mp (Finset.mem_erase.mp ha).2
      change h i - a.val ≤ r i at hmem
      have hstrict := he.2 i hij
      have hheight : h j ≤ h i := hh hij.le
      change a.val = h j - r j at ha'
      have hbj : r j ≤ h j := hb j
      omega
    · have hmem := mem_cells.mp (Finset.mem_erase.mp ha).2
      change h i - a.val ≤ r i at hmem
      have hstrict := he.2 i hij
      change h i - a.val = h j - (h j - r j) at ha'
      have hbj : r j ≤ h j := hb j
      omega

theorem available_is_top {h r : Fin w → ℕ} (hb : r ≤ h) {a : Cell h}
    (ha : a ∈ available (tableauBefore h) (cells h r)) :
    ∃ hp : 0 < r a.1, a = top h r a.1 hp hb := by
  obtain ⟨i,x⟩ := a
  have hav := (mem_av _).mp ha
  have hx := x.isLt
  have hcell := mem_cells.mp hav.1
  change h i - x.val ≤ r i at hcell
  have hp : 0 < r i := by omega
  have hbound := hb i
  refine ⟨hp, ?_⟩
  by_contra hne
  have hlt : h i - r i < x.val := by
    have hval : x.val ≠ h i - r i := by
      intro e
      apply hne
      simp [top, Fin.ext_iff, e]
    omega
  exact hav.2 _ (Finset.mem_erase.mpr ⟨Ne.symm hne, top_in hp hb⟩)
    (Or.inl ⟨rfl, hlt⟩)

theorem total_lower (r : Fin w → ℕ) (j : Fin w) (hp : 0 < r j) :
    (∑ i, lower r j i) + 1 = ∑ i, r i := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ r (Finset.mem_univ j)]
  have he : ∑ i ∈ Finset.univ.erase j, lower r j i = ∑ i ∈ Finset.univ.erase j, r i :=
    Finset.sum_congr rfl fun i hi => lower_other _ (Finset.mem_erase.mp hi).1
  rw [he, lower_self]
  omega

theorem eligible_mono_lower {r : Fin w → ℕ} {j : Fin w}
    (hr : Monotone r) (he : eligible r j) : Monotone (lower r j) := by
  intro a b hab
  rcases hab.eq_or_lt with hab | hab
  · simp [hab]
  by_cases hb : b = j
  · subst b
    rw [lower_self, lower_other _ (ne_of_lt hab)]
    have := he.2 a hab
    omega
  by_cases ha : a = j
  · rw [lower_other _ hb]
    exact (lower_le _ _ _).trans (hr hab.le)
  · simpa only [lower_other _ ha, lower_other _ hb] using hr hab.le

theorem eligible_of_mono_lower {r : Fin w → ℕ} {j : Fin w}
    (hp : 0 < r j) (hr : Monotone (lower r j)) : eligible r j := by
  refine ⟨hp, fun i hi => ?_⟩
  have he := hr hi.le
  rw [lower_other _ (ne_of_lt hi), lower_self] at he
  omega

theorem top_mem_target {h a b : Fin w → ℕ} {j : Fin w} (ha : a ≤ h) (hp : 0 < a j) :
    top h a j hp ha ∈ cells h b ↔ a j ≤ b j := by
  have hh : a j ≤ h j := ha j
  rw [mem_cells]
  change h j - (h j - a j) ≤ b j ↔ a j ≤ b j
  omega

theorem cells_subset_iff {h a b : Fin w → ℕ} (ha : a ≤ h) :
    cells h a ⊆ cells h b ↔ a ≤ b := by
  refine ⟨?_, cells_mono h⟩
  intro hh j
  by_cases ha' : 0 < a j
  · exact (top_mem_target ha ha').mp (hh (top_in ha' ha))
  · change a j ≤ b j
    omega

/-- The column profile of a remaining-cell set, recovered from its highest cells. -/
def profile (h : Fin w → ℕ) (s : Finset (Cell h)) (j : Fin w) : ℕ :=
  (s.filter fun a => a.1 = j).sup fun a => h j - a.2.val

theorem profile_le (h : Fin w → ℕ) (s : Finset (Cell h)) : profile h s ≤ h :=
  fun _ => Finset.sup_le fun _ _ => Nat.sub_le _ _

theorem cells_profile {h : Fin w → ℕ} {s : Finset (Cell h)} (hs : Good (tableauBefore h) s) :
    cells h (profile h s) = s := by
  ext a
  rw [mem_cells]
  have hpos : 0 < h a.1 - a.2.val := Nat.sub_pos_of_lt a.2.isLt
  change h a.1 - a.2.val ≤ (s.filter (fun c => c.1 = a.1)).sup
    (fun c => h a.1 - c.2.val) ↔ a ∈ s
  rw [Finset.le_sup_iff hpos]
  refine ⟨?_, fun ha => ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, le_rfl⟩⟩
  rintro ⟨⟨i,c⟩, hc, hlevel⟩
  obtain ⟨hcs, hi⟩ := Finset.mem_filter.mp hc
  obtain ⟨j,b⟩ := a
  change i = j at hi
  subst j
  change h i - b.val ≤ h i - c.val at hlevel
  have hb : b.val < h i := b.isLt
  have hc' : c.val < h i := c.isLt
  by_cases e : c.val = b.val
  · obtain rfl : c = b := Fin.ext e
    exact hcs
  · exact hs _ hcs _ (Or.inl ⟨rfl, show c.val < b.val by omega⟩)

theorem valid_of_good_cells {h r : Fin w → ℕ} (hh : Antitone h)
    (hr : Good (tableauBefore h) (cells h r)) : valid h r := by
  intro i j hij hj
  by_contra! hbad
  have hheight : h j ≤ h i := hh hij.le
  let a : Cell h := ⟨i, ⟨h i - (r j + 1), by omega⟩⟩
  let b : Cell h := ⟨j, ⟨h j - (r j + 1), by omega⟩⟩
  have ha : a ∈ cells h r := by
    rw [mem_cells]
    change h i - (h i - (r j + 1)) ≤ r i
    omega
  have hb : tableauBefore h a b := by
    refine Or.inr ⟨hij, Or.inr ?_⟩
    change h i - (h i - (r j + 1)) = h j - (h j - (r j + 1))
    omega
  have hbad' := mem_cells.mp (hr _ ha _ hb)
  change h j - (h j - (r j + 1)) ≤ r j at hbad'
  omega

theorem sum_steps {R : Type*} [AddCommMonoid R] {h a b : Fin w → ℕ}
    (hh : Antitone h) (ha : a ≤ h) (hb : valid h b) (f : Finset (Cell h) → R) :
    (∑ z ∈ available (tableauBefore h) (cells h a \ cells h b), f ((cells h a \ cells h b).erase z)) =
    ∑ j ∈ Finset.univ.filter (fun j => eligible a j ∧ b j < a j),
      f (cells h (lower a j) \ cells h b) := by
  classical
  rw [available_diff _ _ _ (good_cells hh hb)]
  have out {z : Cell h}
      (hz : z ∈ (available (tableauBefore h) (cells h a)).filter (· ∉ cells h b)) :
      ∃ hp : 0 < a z.1, z = top h a z.1 hp ha ∧ eligible a z.1 ∧ b z.1 < a z.1 := by
    obtain ⟨hz, hnot⟩ := Finset.mem_filter.mp hz
    obtain ⟨hp, he⟩ := available_is_top ha hz
    refine ⟨hp, he, (top_available hp hh ha).mp (he ▸ hz), ?_⟩
    rw [he, top_mem_target ha hp] at hnot
    omega
  refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨_, _, h₁, h₂⟩ := out hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩
  · intro z hz y hy he
    obtain ⟨_, hz', _, _⟩ := out hz
    obtain ⟨_, hy', _, _⟩ := out hy
    exact hz'.trans (by simpa [he] using hy'.symm)
  · intro j hj
    obtain ⟨_, he, hgt⟩ := Finset.mem_filter.mp hj
    refine ⟨top h a j he.1 ha, Finset.mem_filter.mpr ⟨(top_available he.1 hh ha).mpr he, ?_⟩, rfl⟩
    rw [top_mem_target ha he.1]
    omega
  · intro z hz
    obtain ⟨hp, he, _, _⟩ := out hz
    have heq := congrArg ((cells h a).erase) he
    rw [erase_top h a z.1 hp ha] at heq
    rw [← Finset.erase_sdiff_comm, heq]

end AdmissibleTableaux.Residual
