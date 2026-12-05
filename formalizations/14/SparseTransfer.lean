import TableauColoring

/-! Sparse transition tables for the column recurrence. -/

namespace TableauColoring

variable {n k : ℕ}

/-- A finite table of interface multiplicities. 'mapDomain' adds the counts
of all suffixes that lead to the same new state. -/
noncomputable def histogram (k : ℕ) : Board (Fin n) → (Frame n k →₀ ℕ)
  | [] => Finsupp.single (base n k) 1
  | col :: q => ∑ a ∈ columns k col, (histogram k q).mapDomain (advance a)

theorem histogram_eq (q : Board (Fin n)) :
    histogram k q = transfer k q (fun s => Finsupp.single s 1) := by
  induction q with
  | nil => rfl
  | cons col q ih =>
    rw [histogram, ih, transfer, transfer_identity, transfer_identity, Finset.sum_comm]
    simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]

/-- Named count read directly from the accepted entry of the sparse table. -/
theorem count_from_histogram (d : Fin k → ℕ) (q : Board (Fin n)) (hq : q.flatten.Nodup) :
    (colorings d q).card = ((histogram k q).mapDomain (accept d)) true := by
  rw [coloring_count d q hq, histogram_eq, transfer_identity, transfer_identity]
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]


end TableauColoring

#print axioms TableauColoring.count_from_histogram
