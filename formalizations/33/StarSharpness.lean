import BenderCanfield

noncomputable section
namespace CayleyOverlap
open Finset SimpleGraph Filter
open scoped Classical Topology BigOperators

private def starRel {n : ℕ} (s : Finset (Fin n)) : Option (Fin n) → Option (Fin n) → Prop
  | none, some i => i ∈ s
  | some i, none => i ∈ s
  | _, _ => False

private def starGraph {n : ℕ} (s : Finset (Fin n)) : SimpleGraph (Option (Fin n)) where
  Adj := starRel s
  symm.symm a b := by cases a <;> cases b <;> exact id
  loopless.irrefl x := by cases x <;> simp [starRel]

private theorem star_degree_root {n : ℕ} (s : Finset (Fin n)) :
    (starGraph s).degree none = s.card := by
  rw [show (starGraph s).degree none = (∑ j, if (starGraph s).Adj none j then 1 else 0) from
      (starGraph s).degree_eq_sum_if_adj (R:=ℕ) none, Fintype.sum_option]
  simp [starGraph,starRel]
  calc
    _ = ∑ i : Fin n, if i∈s then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl; intro i _; split <;> rename_i hi <;> simp [hi]
    _ = s.card := by simp

private theorem star_degree_leaf {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (starGraph s).degree (some i) = if i∈s then 1 else 0 := by
  rw [show (starGraph s).degree (some i) = (∑ j, if (starGraph s).Adj (some i) j then 1 else 0)
      from (starGraph s).degree_eq_sum_if_adj (R:=ℕ) (some i), Fintype.sum_option]
  simp [starGraph,starRel]; split <;> rename_i hi <;> simp [hi]

private theorem star_degree {n : ℕ} (s : Finset (Fin n)) : (starGraph s).maxDegree = s.card := by
  apply le_antisymm _ (star_degree_root s ▸ (starGraph s).degree_le_maxDegree none)
  apply (starGraph s).maxDegree_le_of_forall_degree_le
  rintro (_|i)
  · exact (star_degree_root s).le
  · rw [star_degree_leaf]; split_ifs with h
    · exact Finset.card_pos.mpr ⟨i,h⟩
    · omega

private theorem star_edges {n : ℕ} (s : Finset (Fin n)) : (starGraph s).edgeFinset.card=s.card := by
  have h := (starGraph s).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option,star_degree_root] at h
  simp [star_degree_leaf] at h
  omega

private def leaves (n d : ℕ) (hd : d ≤ n) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb hd)

/-- At index n this is a single star with floor(n/m) leaves, all remaining vertices isolated. -/
def thinStars (m : ℕ) : GraphSequence := fun n => starGraph (leaves n (n/m) (Nat.div_le_self ..))

private theorem thinStars_ratio (n m : ℕ) :
    degreeRatio (thinStars m) n = ((n/m : ℕ):ℝ) / (n+1) := by
  unfold degreeRatio thinStars
  let s := leaves n (n/m) (Nat.div_le_self ..)
  have h : (starGraph s).maxDegree = n/m := by rw [star_degree]; simp [s,leaves]
  change (↑(starGraph s).maxDegree : ℝ)/population (Fin n) = _
  rw [h]; simp [population]

private theorem thinStars_mean (n m : ℕ) : mean (thinStars m n) ≤ 2 := by
  unfold mean thinStars
  let s := leaves n (n/m) (Nat.div_le_self ..)
  have h : (starGraph s).edgeFinset.card = n/m := by rw [star_edges]; simp [s,leaves]
  change 2*(↑(starGraph s).edgeFinset.card : ℝ)/population (Fin n) ≤ 2
  rw [h]; simp only [population,Fintype.card_fin]
  apply (div_le_iff₀ (by positivity)).mpr
  have : ((n/m : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n m
  linarith

/-- No positive linear allowance on the maximum degree is sufficient, even for uniformly
bounded means and even if only overlap zero is tested. -/
theorem positive_linear_allowance_fails {α : ℝ} (hα : 0 < α) :
    ∃ G : GraphSequence, (∀ n, degreeRatio G n ≤ α) ∧ (∀ n, mean (G n) ≤ 2) ∧
      ¬ Tendsto (fun n => graphMass (G n) 0 - poissonMass (mean (G n)) 0) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1/α)
  have hmR : 0 < (m:ℝ) := lt_trans (by positivity : 0 < 1/α) hm
  have hmN : 0 < m := by exact_mod_cast hmR
  refine ⟨thinStars m,?_,fun n => thinStars_mean n m,?_⟩
  · intro n
    rw [thinStars_ratio]
    have hdiv : ((n/m:ℕ):ℝ)*m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
    have hmα := (div_lt_iff₀ hα).mp hm
    apply le_trans _ ((div_le_iff₀ hmR).mpr (by linarith : 1 ≤ α*m) : 1/(m:ℝ) ≤ α)
    apply (div_le_div_iff₀ (by positivity) hmR).mpr; linarith
  · intro hlim
    simp only [graphMass_eq_treeMass] at hlim
    have hh := boundedMeanCriterion_of_zero (thinStars m) hlim 2 (1/(2*m)) (by positivity)
    obtain ⟨n,hn,hN⟩ := (hh.and (eventually_ge_atTop m)).exists
    specialize hn (thinStars_mean n m)
    rw [thinStars_ratio] at hn
    have hf := Nat.lt_mul_div_succ n hmN
    have hd : 1 ≤ n / m := (Nat.one_le_div_iff hmN).mpr hN
    have hni : n+1 ≤ (n/m)*(2*m) := by nlinarith [Nat.mul_le_mul_left m hd]
    have hcast : (n:ℝ)+1 ≤ ((n/m:ℕ):ℝ)*(2*m) := by exact_mod_cast hni
    have := (div_lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1) (by positivity : 0 < 2*(m:ℝ))).mp hn
    linarith

#print axioms CayleyOverlap.positive_linear_allowance_fails
end CayleyOverlap
