import GlobalEncoding
import CertifiedPrefix

/-! A complete Lean proof for Robert Laudone, §4, Question 4.13.
The two limits and the positive uniform final-singleton proportion count
actual cyclic permutations avoiding 132 and 213. -/

namespace CyclicEndpoints.Fold
open Equiv Filter Topology Collar Renewal
open scoped BigOperators

private theorem core_bound (k : ℕ) : Fintype.card (Core k) ≤ 1081600*(k+1)^5 := by
  have exactSize : Fintype.card (Core k)=256*(k+1)*(64*(k+1)+1)^2 := by
    simp [Core,Slots,MarkData,Quad,Middle,Fintype.card_prod]
    ring
  rw [exactSize]
  calc 256*(k+1)*(64*(k+1)+1)^2 ≤ 256*(k+1)*(65*(k+1))^2 := by gcongr; omega
       _ = 1081600*(k+1)^3 := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5))

private theorem description_bound (q : ℕ) :
    Fintype.card (Description q) ≤ Fintype.card (FringeCode 1081600 q) := by
  have general {X Y Z D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype D]
      (h : Fintype.card X ≤ Fintype.card Y*Fintype.card Z) :
      Fintype.card (X × D) ≤ Fintype.card (Y × Z × D) := by
    simp only [Fintype.card_prod,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h
  unfold Description FringeCode
  rw [Fintype.card_sigma,Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro i _
  apply general
  simpa only [Fintype.card_fin,Fintype.card_fun] using core_bound i.val

/-- Unconditional upper bound on the actual number of eligible permutations.
The constant covers both orientations and the fixed number of end choices. -/
theorem global_fold (m : ℕ) :
    ((total (m+1)).card:ℝ) ≤ (32*1081600:ℝ) *
      ∑ k ∈ Finset.range (m/4+1), fringe k * words h (m/4-k) := by
  have orig := Fintype.card_le_of_injective _ (toDescription m).injective
  have cap : (total (m+1)).card ≤ Fintype.card (FringeCode 1081600 (m/4)) :=
    (show (total (m+1)).card ≤ Fintype.card (Description (m/4)) by simpa only [Fintype.card_coe] using orig).trans (description_bound _)
  exact (Nat.cast_le.mpr cap).trans (fringe_code_bound 1081600 (m/4))

/-- The final-singleton subclass and the whole cyclic avoidance class have
the same positive exponential growth limit. At every positive length the
subclass is a uniformly positive fraction of the entire class. -/
theorem question_4_13 :
    (∃ G : ℝ, 0<G ∧
      Tendsto (fun m : ℕ => ((finalBlock m).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G) ∧
      Tendsto (fun m : ℕ => ((total (m+1)).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G)) ∧
    ∃ δ : ℝ, 0<δ ∧ ∀ m, δ ≤ ((finalBlock m).card:ℝ)/(total (m+1)).card :=
  question_of_global_fold (A:=32*1081600) (by norm_num) global_fold

/-- The stronger clause in Question 4.13, with the literal liminf. -/
theorem final_proportion_liminf :
    0 < liminf (fun m : ℕ => ((finalBlock m).card:ℝ)/(total (m+1)).card) atTop := by
  obtain ⟨δ,positive,lower⟩ := question_4_13.2
  let u (m : ℕ) := ((finalBlock m).card:ℝ)/(total (m+1)).card
  have upper (m : ℕ) : u m ≤ 1 := by
    have sub : (finalBlock m).card ≤ (total (m+1)).card := Finset.card_le_card (Finset.filter_subset _ _)
    apply div_le_one_of_le₀ <;> first | exact_mod_cast sub | positivity
  exact positive.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop upper) (Eventually.of_forall lower))

end CyclicEndpoints.Fold
#print axioms CyclicEndpoints.Fold.final_proportion_liminf
#print axioms CyclicEndpoints.Fold.global_fold
#print axioms CyclicEndpoints.Fold.question_4_13
