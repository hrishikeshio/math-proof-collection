import FoldReduction

/-! Counting a folded description with five bounded fringe lengths, three
possibilities per fringe cell, a finite number of end conventions, and a
word of genuine extracted collars. -/

namespace CyclicEndpoints.Fold
open Equiv Collar Renewal
open scoped BigOperators

abbrev Tile := Σ k : ℕ, Letters (k+1)

def weight : List Tile → ℕ
  | [] => 0
  | t::ws => (t.1+1)+weight ws

private noncomputable def wordStep (q : ℕ) :
    (Σ i : Fin (q+1), Letters (i.val+1) × Fin (words h (q-i.val))) ≃ Fin (words h (q+1)) :=
  (Fintype.equivFin _).trans (finCongr (by
    rw [Fintype.card_sigma,words_succ,←Fin.sum_univ_eq_sum_range]
    simp [Fintype.card_prod,h]))

noncomputable def decodeWord (q : ℕ) (id : Fin (words h q)) : List Tile := match q with
  | 0 => []
  | j+1 =>
    let z := (wordStep j).symm id
    ⟨z.1.val,z.2.1⟩ :: decodeWord (j-z.1.val) z.2.2
termination_by q
decreasing_by omega

/-- Every list of extracted letters is representable by an integer below
the genuine renewal count at its own total weight. -/
theorem word_representable (ws : List Tile) :
    ∃ id : Fin (words h (weight ws)), decodeWord (weight ws) id=ws := by
  induction ws with
  | nil =>
    change ∃ id : Fin (words h 0), decodeWord 0 id = []
    refine ⟨⟨0,by rw [words_zero]; decide⟩,?_⟩
    rw [decodeWord.eq_def]
  | cons t ws ih =>
    obtain ⟨id,eq⟩ := ih
    let q := t.1+weight ws
    have val : weight (t::ws)=q+1 := by simp [weight,q]; omega
    rw [val]
    let i : Fin (q+1) := ⟨t.1,by dsimp [q]; omega⟩
    have idx : q-i.val=weight ws := by dsimp [q,i]; omega
    let tail : Fin (words h (q-i.val)) := Fin.cast (congrArg (words h) idx.symm) id
    let entry := wordStep q ⟨i,t.2,tail⟩
    refine ⟨entry,?_⟩
    rw [decodeWord]
    have dec : (wordStep q).symm entry = ⟨i,t.2,tail⟩ := (wordStep q).symm_apply_apply _
    rw [dec]
    apply congrArg (List.cons t)
    have transported {a b : ℕ} (e : a=b) (j : Fin (words h a)) :
        decodeWord b (Fin.cast (congrArg (words h) e) j)=decodeWord a j := by subst b; rfl
    exact (transported idx.symm id).trans eq

/-- A finite convention records boundary marks, unmatched positions and
orientations. The five length coordinates locate all aligned intervals
and the two ends of the staggered interval. -/
abbrev FringeCode (conventions q : ℕ) :=
  Σ k : Fin (q+1), Fin conventions × (Fin 5 → Fin (k.val+1)) ×
    (Fin k.val → Fin 3) × Fin (words h (q-k.val))

theorem fringe_code_bound (C q : ℕ) :
    (Fintype.card (FringeCode C q):ℝ) ≤ (32*C:ℝ) *
      ∑ k ∈ Finset.range (q+1), fringe k * words h (q-k) := by
  have poly (k : ℕ) : ((k:ℝ)+1)^5≤32*(1+(k:ℝ)^5) := by
    rcases k with _|k
    · norm_num
    · have hle : ((k.succ:ℕ):ℝ)+1 ≤ 2*((k.succ:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
      calc _ ≤ (2*((k.succ:ℕ):ℝ))^5 := pow_le_pow_left₀ (by positivity) hle _
           _ = 32*((k.succ:ℕ):ℝ)^5 := by ring
           _ ≤ _ := by change 32*((k.succ:ℕ):ℝ)^5 ≤ 32*(1+((k.succ:ℕ):ℝ)^5); linarith
  change (Fintype.card (Σ k : Fin (q+1), _):ℝ) ≤ _
  rw [Fintype.card_sigma,←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  push_cast
  apply Finset.sum_le_sum
  intro i _
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,fringe]
  push_cast
  calc _ ≤ (C:ℝ)*(32*(1+(i.val:ℝ)^5))*(3^i.val)*(words h (q-i.val)) := by
         have H := mul_le_mul_of_nonneg_left (poly i.val) (Nat.cast_nonneg C)
         have H' := mul_le_mul_of_nonneg_right H (by positivity : (0:ℝ) ≤ 3^i.val)
         simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right H' (Nat.cast_nonneg _))
       _ = _ := by ring

/-- An injection into these explicitly counted finite codes is sufficient
for the outstanding global folded-fringe estimate. -/
theorem fold_of_codes (C : ℕ) (cover : ∀ m, ↥(total (m+1)) ↪ FringeCode C (m/4)) :
    ∀ m, ((total (m+1)).card:ℝ) ≤ (32*C:ℝ) *
      ∑ k ∈ Finset.range (m/4+1), fringe k * words h (m/4-k) := by
  intro m
  have bound := Fintype.card_le_of_injective _ (cover m).injective
  have base : (total (m+1)).card ≤ Fintype.card (FringeCode C (m/4)) := by simpa using bound
  exact (Nat.cast_le.mpr base).trans (fringe_code_bound C (m/4))

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.fold_of_codes
