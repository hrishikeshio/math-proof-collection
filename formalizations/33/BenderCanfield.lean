import CayleyTreeOverlap
import TreeEncoding

/-! # The degree criterion stated directly in terms of undirected labelled trees -/
noncomputable section
namespace CayleyOverlap
open Filter Finset SimpleGraph
open scoped Classical BigOperators Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform counting measure on simple undirected trees. The mark count is the cardinality of
the common edge set. -/
def graphMass (G : SimpleGraph (Option V)) (k : ℕ) : ℝ :=
  (Nat.card {T : {S : SimpleGraph (Option V) // S.IsTree} //
    Nat.card (T.1 ⊓ G).edgeSet = k} : ℝ) / Nat.card {S : SimpleGraph (Option V) // S.IsTree}

theorem graphMass_eq_treeMass (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (k : ℕ) :
    graphMass G k = treeMass G k := by
  classical
  let e := rootedTreeEquiv (V:=V)
  let h : ∀ f : {f : V → Option V // Rooted f}, k = overlap G f.1 ↔
      Nat.card ((e f).1 ⊓ G).edgeSet = k := by
    intro f
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    change k = overlap G f.1 ↔ ((parentGraph f.1 f.2 ⊓ G).edgeFinset).card = k
    rw [parent_edges]; exact eq_comm
  let P : (V → Option V) → Prop := fun f => k = overlap G f
  let Q : {S : SimpleGraph (Option V) // S.IsTree} → Prop :=
    fun T => Nat.card (T.1 ⊓ G).edgeSet = k
  let e1 := (Equiv.subtypeSubtypeEquivSubtypeInter (Rooted (V:=V)) P).symm
  let e2 := Equiv.subtypeEquiv (p:=fun f => P f.1) (q:=Q) e h
  let en := e1.trans e2
  rw [graphMass,← Nat.card_congr en, ← Nat.card_congr e, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter,
    Finset.card_filter]
  simp [treeMass,treePolynomial,P]

/-- Bender–Canfield's fixed-k statement, for trees represented as Mathlib undirected simple graphs. -/
theorem undirected_degree_criterion (G : GraphSequence) :
    (∀ k : ℕ, Tendsto (fun n => graphMass (G n) k - poissonMass (mean (G n)) k) atTop (𝓝 0)) ↔
      boundedMeanCriterion G := by
  simpa only [graphMass_eq_treeMass, pointwisePoisson] using pointwisePoisson_iff G

theorem sublinear_maximum_degree (G : GraphSequence)
    (hΔ : Tendsto (degreeRatio G) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => graphMass (G n) k - poissonMass (mean (G n)) k) atTop (𝓝 0) := by
  simpa only [graphMass_eq_treeMass] using bender_canfield G hΔ k

#print axioms CayleyOverlap.undirected_degree_criterion
#print axioms CayleyOverlap.sublinear_maximum_degree
end CayleyOverlap
