import TableauStagedFormula

/-! Coverage of every nonempty Young shape by the consecutive height groups
used in the staged determinant formula. Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.Residual.HeightGroups

private theorem lastHeight_eq_at_last {k : ℕ} (g : HeightGroups k) (i : Fin k)
    (hi : i.val + 1 = k) : g.lastHeight = g.heights i := by
  cases g with
  | rectangle H m => rfl
  | @append k old H m =>
    have he : i = Fin.natAdd k (Fin.last m) := by
      apply Fin.ext
      change i.val = k + m
      omega
    rw [he]
    simp only [lastHeight, heights, group, Fin.append_right]

/-- Increase the multiplicity of the rightmost group by one column. -/
private def growLast {k : ℕ} : HeightGroups k → HeightGroups (k + 1)
  | .rectangle H m => .rectangle H (m + 1)
  | .append old H m => .append old H (m + 1)

private theorem growLast_proper {k : ℕ} (g : HeightGroups k) (hg : g.proper) :
    g.growLast.proper := by
  cases g <;> exact hg

private theorem snoc_const (H n : ℕ) :
    Fin.snoc (fun _ : Fin n => H) H = fun _ => H := by
  funext i
  cases i using Fin.lastCases <;> simp

private theorem heights_growLast {k : ℕ} (g : HeightGroups k) :
    g.growLast.heights = Fin.snoc g.heights g.lastHeight := by
  cases g with
  | rectangle H m => exact (snoc_const H (m + 1)).symm
  | @append k old H m =>
    change Fin.append old.heights (fun _ : Fin (m + 1 + 1) => H) =
      Fin.snoc (Fin.append old.heights (fun _ : Fin (m + 1) => H)) H
    rw [← Fin.append_snoc, snoc_const]

private theorem heights_append_singleton {k H : ℕ} (g : HeightGroups k) :
    (g.append H 0).heights = Fin.snoc g.heights H := by
  exact Fin.append_right_eq_snoc g.heights (fun _ : Fin 1 => H)

/-- Every positive antitone height profile comes from strictly decreasing groups
of equal column height. A new column either extends the last group or starts a
singleton group. -/
theorem exists_of_antitone {w : ℕ} (h : Fin (w + 1) → ℕ) (hm : Antitone h)
    (hp : ∀ i, 0 < h i) : ∃ g : HeightGroups (w + 1), g.proper ∧ g.heights = h := by
  induction w with
  | zero =>
    refine ⟨.rectangle (h 0) 0, hp 0, ?_⟩
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have hlt := i.isLt
      change i.val = 0
      omega
    subst i
    rfl
  | succ w ih =>
    have hi : Antitone (Fin.init h) := by
      intro i j hij
      exact hm (show i.castSucc ≤ j.castSucc from hij)
    obtain ⟨g, hg, he⟩ := ih (Fin.init h) hi (fun i => hp i.castSucc)
    have hl : g.lastHeight = h (Fin.last w).castSucc := by
      rw [lastHeight_eq_at_last g (Fin.last w) rfl, he]
      rfl
    have hn : h (Fin.last (w + 1)) ≤ g.lastHeight := by
      rw [hl]
      exact hm (Fin.le_last _)
    rcases eq_or_lt_of_le hn with hsame | hlt
    · refine ⟨g.growLast, g.growLast_proper hg, ?_⟩
      rw [heights_growLast, he, ← hsame, Fin.snoc_init_self]
    · let H := h (Fin.last (w + 1))
      refine ⟨g.append H 0, ⟨hg, hp _, hlt⟩, ?_⟩
      rw [heights_append_singleton, he]
      exact Fin.snoc_init_self h

/-- The staged sum of products of Aitken determinants counts actual admissible
tableaux for every nonempty Young diagram in column-height coordinates. -/
theorem admissible_tableau_staged_formula_of_antitone {w : ℕ}
    (h : Fin (w + 1) → ℕ) (hm : Antitone h) (hp : ∀ i, 0 < h i) :
    ∃ g : HeightGroups (w + 1), g.proper ∧ g.heights = h ∧
      ((labelOrders (tableauBefore h) Finset.univ).card : ℚ) = g.stagedCount 0 := by
  obtain ⟨g, hg, he⟩ := exists_of_antitone h hm hp
  refine ⟨g, hg, he, ?_⟩
  rw [← he]
  exact g.admissible_tableau_staged_formula hg

end AdmissibleTableaux.Residual.HeightGroups

#print axioms AdmissibleTableaux.Residual.HeightGroups.admissible_tableau_staged_formula_of_antitone
