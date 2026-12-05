import TableauResidual

/-! The geometry of appending one equal-height column group.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.Residual
open FirstExitFormula

variable {k m : ℕ}

def group (H : ℕ) (h : Fin k → ℕ) : Fin (k + (m + 1)) → ℕ :=
  Fin.append h (fun _ => H)

def enter (H : ℕ) (a : Fin k → ℕ) : Fin (k + (m + 1)) → ℕ :=
  Fin.append a (Fin.cons (H - 1) (fun _ => H))

def left (b : Fin (k + (m + 1)) → ℕ) (i : Fin k) : ℕ :=
  b (i.castAdd (m + 1))

def pivot (H : ℕ) (h : Fin k → ℕ) (hH : 0 < H) : Cell (group (m := m) H h) :=
  ⟨Fin.natAdd k (0 : Fin (m + 1)), ⟨0, by simpa [group] using hH⟩⟩

def newCells (H : ℕ) (h : Fin k → ℕ) : Finset (Cell (group (m := m) H h)) :=
  Finset.univ.filter fun x => k ≤ x.1.val

private theorem append_order {a : Fin k → ℕ} {b : Fin (m + 1) → ℕ} (R : ℕ → ℕ → Prop)
    (ha : ∀ ⦃i j⦄, i ≤ j → R (a i) (a j))
    (hb : ∀ ⦃i j⦄, i ≤ j → R (b i) (b j))
    (hc : ∀ i j, R (a i) (b j)) :
    ∀ ⦃i j⦄, i ≤ j → R (Fin.append a b i) (Fin.append a b j) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
  · simpa only [Fin.append_left] using ha (show i ≤ j from hij)
  · simpa only [Fin.append_left, Fin.append_right] using hc i j
  · have h₁ : k + i.val ≤ j.val := hij
    exact False.elim (by have := j.isLt; omega)
  · have h₁ : k + i.val ≤ k + j.val := hij
    have h₂ : i ≤ j := show i.val ≤ j.val by omega
    simpa only [Fin.append_right] using hb h₂

theorem group_antitone {H : ℕ} {h : Fin k → ℕ} (hh : Antitone h) (hH : ∀ i, H ≤ h i) :
    Antitone (group (m := m) H h) :=
  append_order (· ≥ ·) hh (by intros; exact le_rfl) (fun i _ => hH i)

theorem group_mono {H : ℕ} {a : Fin k → ℕ} (ha : Monotone a) (hH : ∀ i, a i ≤ H) :
    Monotone (group (m := m) H a) :=
  append_order (· ≤ ·) ha (by intros; exact le_rfl) (fun i _ => hH i)

theorem group_le_group {H : ℕ} {a h : Fin k → ℕ} (ha : a ≤ h) :
    group (m := m) H a ≤ group H h := by
  intro i
  change group H a i ≤ group H h i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [group, Fin.append_left] using ha i
  · simp [group]

private theorem cons_between {H : ℕ} (i : Fin (m + 1)) :
    H - 1 ≤ Fin.cons (α := fun _ => ℕ) (H - 1) (fun _ : Fin m => H) i ∧
      Fin.cons (α := fun _ => ℕ) (H - 1) (fun _ : Fin m => H) i ≤ H := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem enter_mono {H : ℕ} {a : Fin k → ℕ} (ha : Monotone a) (hH : ∀ i, a i < H) :
    Monotone (enter (m := m) H a) := by
  apply append_order (· ≤ ·) ha
  · intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _
      simpa using (cons_between (H := H) j).1
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        have he : i.val + 1 ≤ 0 := hij
        omega
      · simp
  · intro i j
    exact (show a i ≤ H - 1 from by have := hH i; omega).trans (cons_between j).1

theorem enter_le_group {H : ℕ} {h a : Fin k → ℕ} (ha : a ≤ h) :
    enter (m := m) H a ≤ group H h := by
  intro i
  change enter H a i ≤ group H h i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [enter, group, Fin.append_left] using ha i
  · simpa only [enter, group, Fin.append_right] using (cons_between (H := H) i).2

theorem pivot_forces_new {H : ℕ} {h : Fin k → ℕ} (hp : 0 < H)
    (u : Finset (Cell (group (m := m) H h))) (hu : Good (tableauBefore (group H h)) u)
    (hx : pivot H h hp ∈ u) : newCells H h ⊆ u := by
  rintro ⟨j,b⟩ hb
  have hj := (Finset.mem_filter.mp hb).2
  change k ≤ j.val at hj
  have hheight : group (m := m) H h j = H := by
    revert hj
    refine Fin.addCases ?_ (fun i _ => ?_) j
    · intro i hi
      have hh : k ≤ i.val := hi
      exact False.elim (Nat.not_le_of_lt i.isLt hh)
    · simp [group]
  let z : Cell (group (m := m) H h) := ⟨j, ⟨0, by rw [hheight]; exact hp⟩⟩
  have hz : z ∈ u := by
    by_cases he : j.val = k
    · have hj0 : j = Fin.natAdd k (0 : Fin (m + 1)) := Fin.ext (by simpa using he)
      subst j
      exact hx
    · apply hu _ hx
      exact Or.inr ⟨show k + (0 : ℕ) < j.val by omega, Or.inl rfl⟩
  by_cases he : b.val = 0
  · have hEq : (⟨j, b⟩ : Cell (group (m := m) H h)) = z := by
      simp [z, Fin.ext_iff, he]
    rwa [hEq]
  · exact hu _ hz _ (Or.inl ⟨rfl, Nat.pos_of_ne_zero he⟩)

/-- Before the new group starts, the residual is unchanged on all its columns. -/
theorem erase_pivot {H : ℕ} {h a : Fin k → ℕ} (hp : 0 < H) (ha : a ≤ h) :
    (cells (group (m := m) H h) (group H a)).erase (pivot H h hp) =
      cells (group H h) (enter H a) := by
  have hb : group (m := m) H a ≤ group H h := group_le_group ha
  let j := Fin.natAdd k (0 : Fin (m + 1))
  have hj : 0 < group H a j := by simpa [j, group] using hp
  have he : top (group H h) (group H a) j hj hb = pivot H h hp := by
    simp [top, pivot, j, group]
  rw [← he, erase_top]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have hne : i.castAdd (m + 1) ≠ j := by
      intro h
      have hh : i.val = k + 0 := congrArg Fin.val h
      have hi := i.isLt
      omega
    simp [lower_other _ hne, group, enter]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [j, group, enter]
    · have hne : Fin.natAdd k i.succ ≠ j := by
        intro h
        have hh : k + (i.val + 1) = k + 0 := congrArg Fin.val h
        omega
      simp [lower_other _ hne, group, enter]

theorem pivot_available_iff {H : ℕ} {h a : Fin k → ℕ} (hp : 0 < H)
    (hshape : Antitone (group (m := m) H h)) (ha : a ≤ h) :
    pivot (m := m) H h hp ∈ available (tableauBefore (group H h)) (cells (group H h) (group H a)) ↔
      ∀ i, a i < H := by
  have hb : group (m := m) H a ≤ group H h := group_le_group ha
  let j := Fin.natAdd k (0 : Fin (m + 1))
  have hj : 0 < group H a j := by simpa [j, group] using hp
  have he : top (group H h) (group H a) j hj hb = pivot H h hp := by
    simp [top, pivot, j, group]
  rw [← he, top_available hj hshape hb]
  refine ⟨fun hs i => ?_, fun hs => ⟨hj, ?_⟩⟩
  · have hi : i.castAdd (m + 1) < j := show i.val < k + 0 by omega
    simpa [group, j] using hs.2 _ hi
  · intro i
    refine Fin.addCases (fun i _ => ?_) (fun i hi => ?_) i
    · simpa [group, j] using hs i
    · have hi' : k + i.val < k + 0 := hi
      exact False.elim (by omega)

def oldEmbed (H : ℕ) (h : Fin k → ℕ) : Cell h ↪ Cell (group (m := m) H h) where
  toFun x := ⟨x.1.castAdd (m + 1), x.2.cast (by simp [group])⟩
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have h : i = j := Fin.ext (congrArg (fun c : Cell (group (m := m) H h) => c.1.val) he)
    subst j
    have h : a = b := Fin.ext
      (congrArg (fun c : Cell (group (m := m) H h) => c.2.val) he)
    subst b
    rfl

theorem oldEmbed_before_iff (H : ℕ) (h : Fin k → ℕ) (a b : Cell h) :
    tableauBefore (group H h) (oldEmbed (m := m) H h a) (oldEmbed H h b) ↔ tableauBefore h a b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change ((i.castAdd (m + 1) = j.castAdd (m + 1) ∧ a.val < b.val) ∨
      (i.castAdd (m + 1) < j.castAdd (m + 1) ∧
        (a.val = b.val ∨ group H h (i.castAdd (m + 1)) - a.val =
          group H h (j.castAdd (m + 1)) - b.val))) ↔
      (i = j ∧ a.val < b.val) ∨ (i < j ∧ (a.val = b.val ∨ h i - a.val = h j - b.val))
  simp only [Fin.castAdd_inj, Fin.lt_def, Fin.val_castAdd, group, Fin.append_left]

theorem oldEmbed_sdiff {H : ℕ} {h a : Fin k → ℕ} :
    (Finset.univ \ cells h a).map (oldEmbed (m := m) H h) =
      Finset.univ \ cells (group H h) (group H a) := by
  ext z
  rcases z with ⟨j,z⟩
  revert z
  refine Fin.addCases (fun i z => ?_) (fun i z => ?_) j
  · let z' : Cell h := ⟨i, z.cast (by simp [group])⟩
    change oldEmbed H h z' ∈ _ ↔ oldEmbed H h z' ∈ _
    rw [Finset.mem_map']
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_cells]
    change (¬ h i - z.val ≤ a i) ↔
      ¬ group H h (i.castAdd (m + 1)) - z.val ≤ group H a (i.castAdd (m + 1))
    simp [group]
  · constructor
    · intro hz
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hz
      have he : x.1.val = k + i.val := congrArg (fun c : Cell (group (m := m) H h) => c.1.val) hx
      have := x.1.isLt
      omega
    · intro hz
      exfalso
      apply (Finset.mem_sdiff.mp hz).2
      rw [mem_cells]
      change group H h (Fin.natAdd k i) - z.val ≤ group H a (Fin.natAdd k i)
      simp [group]

end AdmissibleTableaux.Residual
