import TableauColoring

/-! Adapter for the column/row cell convention also used by the separate
formalization of Problem 6.8. A recording tableau is supplied by its bijective
labeling, so the caller need not prove a list-level distinctness hypothesis. -/

namespace TableauColoring

abbrev Box {w : ℕ} (h : Fin w → ℕ) := (j : Fin w) × Fin (h j)

def ordinaryColumns {n w : ℕ} {h : Fin w → ℕ} (Q : Box h ≃ Fin n) : Board (Fin n) :=
  List.ofFn (fun j => List.ofFn (fun i => Q ⟨j,i⟩))

theorem ordinaryColumns_distinct {n w : ℕ} {h : Fin w → ℕ} (Q : Box h ≃ Fin n) :
    (ordinaryColumns Q).flatten.Nodup := by
  simp only [ordinaryColumns, List.nodup_flatten, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
  constructor
  · intro j
    apply List.nodup_ofFn_ofInjective
    intro a b he
    have hh := Q.injective he
    simpa using hh
  · intro j l hj
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha⟩ := List.mem_ofFn.mp hx
    obtain ⟨b, hb⟩ := List.mem_ofFn.mp hy
    exact hj.ne (congrArg Sigma.fst (Q.injective (ha.trans hb.symm)))

/-- A bijectively labeled shape in column/row coordinates, including the
canonical tableau and every admissible recording tableau of that shape. -/
theorem problem_6_9_for_cells {n k w : ℕ} {h : Fin w → ℕ}
    (Q : Box h ≃ Fin n) (d : Fin k → ℕ) :
    (colorings d ((ordinaryColumns Q).map List.reverse)).card =
      transfer k ((ordinaryColumns Q).map List.reverse) (fun s => if accept d s then 1 else 0) :=
  problem_6_9 d _ (ordinaryColumns_distinct Q)

/-- Fill ordinary columns consecutively from the input labels. -/
def fillColumns {X : Type*} : List ℕ → List X → Board X
  | [], _ => []
  | h :: hs, xs => xs.take h :: fillColumns hs (xs.drop h)

theorem fillColumns_flatten {X : Type*} (h : List ℕ) (xs : List X)
    (hx : xs.length = h.sum) : (fillColumns h xs).flatten = xs := by
  induction h generalizing xs with
  | nil =>
    have hh : xs = [] := List.length_eq_zero_iff.mp (by simpa using hx)
    simp [hh, fillColumns]
  | cons a h ih =>
    simp only [List.sum_cons] at hx
    rw [fillColumns, List.flatten_cons, ih]
    · exact List.take_append_drop _ _
    · simp [hx]

def canonical (h : List ℕ) : Board (Fin h.sum) := fillColumns h (List.finRange h.sum)

/-- The first part of Problem 6.9 needs only the column heights of λ. -/
theorem problem_6_9_canonical {k : ℕ} (h : List ℕ) (d : Fin k → ℕ) :
    (colorings d ((canonical h).map List.reverse)).card =
      transfer k ((canonical h).map List.reverse) (fun s => if accept d s then 1 else 0) := by
  apply problem_6_9
  rw [canonical, fillColumns_flatten h _ (by simp)]
  exact List.nodup_finRange _

end TableauColoring

#print axioms TableauColoring.problem_6_9_for_cells
#print axioms TableauColoring.problem_6_9_canonical
