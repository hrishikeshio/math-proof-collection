import TableauGroupSplit

/-! The sum of products of Aitken determinants for the admissible tableaux
of a Young diagram, grouped by equal column heights. Hrishikesh Huilgolkar,
with AI assistance. The counting question is Problem 6.8 of Du Preez et al. -/

namespace AdmissibleTableaux.Residual
open scoped BigOperators

/-- A nonempty diagram is specified by its consecutive groups of equal
column height. Each multiplicity is one plus the supplied natural number. -/
inductive HeightGroups : ℕ → Type where
  | rectangle (H m : ℕ) : HeightGroups (m+1)
  | append {k : ℕ} (old : HeightGroups k) (H m : ℕ) : HeightGroups (k+(m+1))

namespace HeightGroups

def heights : {k : ℕ} → HeightGroups k → Fin k → ℕ
  | _, .rectangle H _ => fun _ => H
  | _, .append old H _ => group H old.heights

def lastHeight : {k : ℕ} → HeightGroups k → ℕ
  | _, .rectangle H _ => H
  | _, .append _ H _ => H

/-- Run heights are positive and strictly decrease between consecutive runs. -/
def proper : {k : ℕ} → HeightGroups k → Prop
  | _, .rectangle H _ => 0 < H
  | _, .append old H _ => old.proper ∧ 0 < H ∧ H < old.lastHeight

theorem profile_properties {k : ℕ} (g : HeightGroups k) (hg : g.proper) :
    0 < g.lastHeight ∧ Antitone g.heights ∧ ∀ i, g.lastHeight ≤ g.heights i := by
  induction g with
  | rectangle H m => exact ⟨hg, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  | @append k old H m ih =>
    obtain ⟨ho,hp,hl⟩ := hg
    obtain ⟨_,ha,hmin⟩ := ih ho
    refine ⟨hp,group_antitone ha (fun i => hl.le.trans (hmin i)),?_⟩
    intro i
    change H ≤ group H old.heights i
    exact Fin.addCases (fun i => by simpa [group] using hl.le.trans (hmin i))
      (fun i => by simp [group]) i

/-- Evaluate the manuscript's determinant sum, read from the last group
backwards. The terminal profile `b` specifies the boxes left unfilled.
The previous group's admissible ending profiles form `groupChoices H b`. -/
noncomputable def stagedCount :
    {k : ℕ} → HeightGroups k → (Fin k → ℕ) → ℚ
  | _, .rectangle H _, b => skewWeight (fun _ => H) b
  | _, .append old H _, b =>
      ∑ q ∈ groupChoices H b,
        stagedCount old (fun i => (q i).val) * skewWeight (enter H (fun i => (q i).val)) b

theorem partial_fillings {k : ℕ} (g : HeightGroups k) (hg : g.proper)
    (b : Fin k → ℕ) (hbm : Monotone b) (hb : ∀ i, b i < g.lastHeight) :
    ((labelOrders (tableauBefore g.heights) (Finset.univ \ cells g.heights b)).card : ℚ) =
      g.stagedCount b := by
  classical
  induction g with
  | rectangle H m =>
    let h : Fin (m+1) → ℕ := fun _ => H
    have hmono : Monotone h := fun _ _ _ => le_rfl
    have hanti : Antitone h := fun _ _ _ => le_rfl
    have hle : b ≤ h := fun i => (hb i).le
    change ((labelOrders (tableauBefore h) (Finset.univ \ cells h b)).card : ℚ) =
      skewWeight h b
    have eq := orders_eq_aitken (h := h) (a := h) hanti le_rfl hle hmono hbm
    rw [cells_full h] at eq
    exact eq
  | @append k old H m ih =>
    obtain ⟨ho,hp,hl⟩ := hg
    obtain ⟨_,ha,hmin⟩ := old.profile_properties ho
    rw [stagedCount]
    change ((labelOrders (tableauBefore (group H old.heights))
      (Finset.univ \ cells (group H old.heights) b)).card : ℚ) = _
    rw [group_split hp ha (fun i => hl.trans_le (hmin i)) hbm hb]
    apply Finset.sum_congr rfl
    intro q hq
    have hqm : Monotone (fun i => (q i).val) := by
      have hq' := (mem_groupChoices.mp hq).1
      exact fun i j hij => hq' hij
    rw [ih ho (fun i => (q i).val) hqm (fun i => (q i).isLt.trans hl)]

/-- The number of admissible tableaux of each positive grouped shape.
The target counts actual labellings satisfying ordinary and gravity order. -/
theorem admissible_tableau_staged_formula {k : ℕ} (g : HeightGroups k) (hg : g.proper) :
    ((labelOrders (tableauBefore g.heights) Finset.univ).card : ℚ) = g.stagedCount 0 := by
  simpa using g.partial_fillings hg 0 monotone_const (fun _ => (g.profile_properties hg).1)

/-- The empty diagram has exactly one admissible tableau. -/
theorem empty_shape (h : Fin 0 → ℕ) :
    (labelOrders (tableauBefore h) Finset.univ).card = 1 := by
  have he : (Finset.univ : Finset (Cell h)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x
    exact x.1.elim0
  rw [he,FirstExitFormula.orders_empty]

end HeightGroups
end AdmissibleTableaux.Residual

#print axioms AdmissibleTableaux.Residual.HeightGroups.admissible_tableau_staged_formula
#print axioms AdmissibleTableaux.Residual.HeightGroups.empty_shape
