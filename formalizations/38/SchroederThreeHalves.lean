import SchroederRecordCoverage
import SeparableUpperConcrete

/-!
The cutoff, finite count ratio, and actual permutation transfer are supplied
by checked theorems. Only the stated upper bound on survival of actual
direct side children is an input to this endpoint.
-/

noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace SeparableSource.SchroederChildren

theorem excludes_cowan_of_critical_cutoff_survival {β C : ℝ} (hβ : 1 < β) (hC : 0 ≤ C)
    (survival : ∀ᶠ n : ℕ in atTop, ∀ positive,
      (∑ r ∈ (criticalCutoffRecords positive n).filter (fun r => r.directSidesMiss 0),
        criticalRadius ^ r.sideSize) ≤ C * (Real.log n) ^ (-β)) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  let input : CowanPrefixInputs β (1 / 12) :=
    { tailConstant := criticalCutoffConstant
      survivalConstant := C
      tail_nonneg := criticalCutoffConstant_nonneg
      survival_nonneg := hC
      depth := criticalPrefixDepth
      records := criticalCutoffRecords
      fixedDepth := fun sign n r h => ((mem_criticalCutoffRecords sign n r).1 h).1
      eligible := fun sign n r h => ((mem_criticalCutoffRecords sign n r).1 h).2
      coverage := criticalCutoffRecords_coverage
      survival := survival }
  exact excludes_cowan_of_actual_prefixes hβ (by norm_num) input

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.excludes_cowan_of_critical_cutoff_survival
