import ColoringSemantics

/-! The permutation requirement for the output tableau follows from the arrow
equations. It is unnecessary to enforce distinct output labels a second time. -/

namespace TableauColoring

private theorem flows_balance {A : Type*} {a b : A} {p : List (Arrow A)} (h : Flows a b p) :
    {a} + (p.map Prod.fst : Multiset A) = {b} + (p.map Prod.snd : Multiset A) := by
  induction p generalizing a with
  | nil =>
    change a = b at h
    simp [h]
  | cons x p ih =>
    obtain ⟨ha, hr⟩ := h
    change {a} + ({x.1} + (p.map Prod.fst : Multiset A)) =
      {b} + ({x.2} + (p.map Prod.snd : Multiset A))
    rw [ih hr, ha]
    ac_rfl

theorem cyclic_perm {A : Type*} {p : List (Arrow A)} (h : Cyclic p) :
    (p.map Prod.fst).Perm (p.map Prod.snd) := by
  rcases h with rfl | ⟨a, ha⟩
  · rfl
  · exact Multiset.coe_eq_coe.mp (add_left_cancel (flows_balance ha))

private theorem partition_labels {X K A : Type*} [DecidableEq K] [Fintype K] (tag : X → K)
    (label : X → A) (xs : List X) :
    ∑ c : K, ((xs.filter (fun x => decide (tag x = c))).map label : Multiset A) =
      (xs.map label : Multiset A) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    calc
      _ = ∑ c : K, ((if tag x = c then {label x} else 0) +
          (((xs.filter (fun y => decide (tag y = c))).map label : Multiset A))) := by
            apply Finset.sum_congr rfl
            intro c _
            by_cases hc : tag x = c <;> simp [hc]
      _ = _ := by rw [Finset.sum_add_distrib, ih]; simp

/-- A source-valid decorated board has exactly the same labels, with
multiplicities, before and after the inverse-arrow moves. -/
theorem output_permutation {n k : ℕ} {d : Fin k → ℕ} {t : Board (Site n k)} (h : Valid d t) :
    (t.flatten.map Site.output).Perm (t.flatten.map Site.input) := by
  apply Multiset.coe_eq_coe.mp
  rw [← partition_labels Site.color Site.output, ← partition_labels Site.color Site.input]
  apply Finset.sum_congr rfl
  intro c _
  apply Multiset.coe_eq_coe.mpr
  have hv : (visits Site.color c t).Perm (t.flatten.filter (fun x => decide (x.color = c))) := by
    rw [List.filter_flatten]
    exact spiral_perm _
  have hc := (cyclic_perm (h.2 c).2).symm
  simp only [arrows, List.map_map, Function.comp_def, arrow] at hc
  exact (hv.map Site.output).symm.trans (hc.trans (hv.map Site.input))

end TableauColoring

#print axioms TableauColoring.output_permutation
