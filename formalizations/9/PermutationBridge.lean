import UpstreamDecomposition
import PatternProfiles

/-! Compare the finite run profiles with actual powers of permutations.
The decomposition theorem used below is Archer and Bourne, Lemma 3.1,
formalized in trureturing. See THIRD-PARTY.md. -/

namespace PatternChains
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
namespace Rot
export D5.S3.ConceptDynamics.PatternAvoidance.RotationSumPowerPatternAvoidance
  (rotVal rotVal_eq_of_lt_cut rotVal_eq_of_cut_le Position Before rotationSumPower
   before_iff_fin_lt rotationSumPerm rotationSumPerm_pow_apply_flatten)
end Rot
namespace AB
export D5.S3.ConceptDynamics.PatternAvoidance.ArcherBourneDecomposition
  (rotationSumComposition Avoids312 Avoids321 avoids_312_321_iff_exists_rotationSumComposition
   rotationSumComposition_injective composition_index_sum)
end AB

variable {m n : ℕ} (σ : Equiv.Perm (Fin m))

theorem profile_of_onto {A B : Diagram} (f : A.Point → B.Point) (surj : Function.Surjective f)
    (hp : ∀ x y, A.pos x y ↔ B.pos (f x) (f y))
    (hv : ∀ x y, A.val x y ↔ B.val (f x) (f y)) :
    profile σ A = profile σ B := by
  classical
  ext S
  simp only [mem_profile]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨fun i => f (g i), fun i j => ⟨(hg i j).1.trans (hp _ _), (hg i j).2.trans (hv _ _)⟩⟩
  · rintro ⟨g,hg⟩
    refine ⟨fun i => (surj (g i)).choose, fun i j => ?_⟩
    have h₁ := hp (surj (g i)).choose (surj (g j)).choose
    have h₂ := hv (surj (g i)).choose (surj (g j)).choose
    rw [(surj _).choose_spec, (surj _).choose_spec] at h₁ h₂
    exact ⟨(hg i j).1.trans h₁.symm, (hg i j).2.trans h₂.symm⟩

def permDiagram (π : Equiv.Perm (Fin n)) : Diagram := ⟨Fin n, (· < ·), fun i j => π i < π j⟩

theorem contains_iff_profile (π : Equiv.Perm (Fin n)) :
    Contains σ π ↔ Finset.univ ∈ profile σ (permDiagram π) := by
  rw [mem_profile]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨fun i => f i.val, fun i j => ⟨f.strictMono.lt_iff_lt.symm, hf _ _⟩⟩
  · rintro ⟨f,hf⟩
    let g (i : Fin m) : Fin n := f ⟨i, Finset.mem_univ _⟩
    have hg : StrictMono g := fun i j h => (hf ⟨i,by simp⟩ ⟨j,by simp⟩).1.mp h
    exact ⟨OrderEmbedding.ofStrictMono g hg, fun i j => (hf ⟨i,by simp⟩ ⟨j,by simp⟩).2⟩

def numericBlock (d k : ℕ) : Diagram :=
  ⟨Fin d, (· < ·), fun i j => Rot.rotVal d k i.val < Rot.rotVal d k j.val⟩

def inBlock (d k : ℕ) (hd : 0 < d) : (rotation d k).Point → Fin d
  | .inl i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩
  | .inr j => ⟨d - k % d + j.val, by have := j.isLt; have := Nat.mod_lt k hd; omega⟩

theorem numeric_profile (d k : ℕ) (hd : 0 < d) :
    profile σ (numericBlock d k) = rotationProfile σ d k := by
  rw [← profile_rotation]
  symm
  apply profile_of_onto σ (inBlock d k hd)
  · intro x
    by_cases hx : x.val < d-k%d
    · exact ⟨.inl ⟨x.val,hx⟩, Fin.ext rfl⟩
    · have hl := Nat.mod_lt k hd
      have hu := x.isLt
      exact ⟨.inr ⟨x.val-(d-k%d), by omega⟩, Fin.ext (by dsimp [inBlock]; omega)⟩
  · intro x y
    cases x with
    | inl i => cases y with
      | inl j => rfl
      | inr j => change false = false ↔ i.val < d-k%d+j.val; have := i.isLt; exact iff_of_true rfl (by omega)
    | inr i => cases y with
      | inl j => change false = true ↔ d-k%d+i.val < j.val; have := j.isLt; simp only [Bool.false_eq_true, false_iff]; omega
      | inr j => change i.val < j.val ↔ d-k%d+i.val < d-k%d+j.val; omega
  · intro x y
    have hl := Nat.mod_lt k hd
    have low (i : Fin (d-k%d)) : Rot.rotVal d k i.val = i.val + k%d :=
      Rot.rotVal_eq_of_lt_cut hd (lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) i.isLt
    have high (j : Fin (k%d)) : Rot.rotVal d k (d-k%d+j.val) = j.val := by
      have hj := j.isLt
      rw [Rot.rotVal_eq_of_cut_le hd (by omega) (by omega)]
      omega
    cases x with
    | inl i => cases y with
      | inl j => change i.val < j.val ↔ Rot.rotVal d k i.val < Rot.rotVal d k j.val; rw [low i,low j]; omega
      | inr j => change true = false ↔ Rot.rotVal d k i.val < Rot.rotVal d k (d-k%d+j.val); rw [low i,high j]; simp only [Bool.true_eq_false, false_iff]; have := j.isLt; omega
    | inr i => cases y with
      | inl j => change true = true ↔ Rot.rotVal d k (d-k%d+i.val) < Rot.rotVal d k j.val; rw [high i,low j]; have := i.isLt; exact iff_of_true rfl (by omega)
      | inr j => change i.val < j.val ↔ Rot.rotVal d k (d-k%d+i.val) < Rot.rotVal d k (d-k%d+j.val); rw [high i,high j]

def tagged (ds : List ℕ) (k : ℕ) : Diagram :=
  ⟨Rot.Position ds, Rot.Before,
    fun x y => Rot.Before (Rot.rotationSumPower ds k x) (Rot.rotationSumPower ds k y)⟩

def put (d : ℕ) (ds : List ℕ) : Fin d ⊕ Rot.Position ds → Rot.Position (d::ds)
  | .inl i => ⟨0,i⟩
  | .inr ⟨j,i⟩ => ⟨j.succ,i⟩

private theorem put_onto (d : ℕ) (ds : List ℕ) : Function.Surjective (put d ds) := by
  rintro ⟨j,i⟩
  refine Fin.cases (motive := fun j : Fin (ds.length+1) =>
    ∀ i : Fin ((d::ds).get j), ∃ x, put d ds x = ⟨j,i⟩)
    (fun i => ⟨.inl i,rfl⟩) (fun j i => ⟨.inr ⟨j,i⟩,rfl⟩) j i

theorem tagged_cons (d : ℕ) (ds : List ℕ) (k : ℕ) :
    profile σ (tagged (d::ds) k) =
      merge σ false (profile σ (numericBlock d k)) (profile σ (tagged ds k)) := by
  rw [← profile_stack]
  symm
  apply profile_of_onto σ (put d ds) (put_onto d ds)
  all_goals
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [stack, tagged, Rot.Before, Rot.rotationSumPower, numericBlock, sided, put] <;> rfl
      | inr p => obtain ⟨j,z⟩ := p; simp [stack, tagged, Rot.Before, Rot.rotationSumPower, sided, put]
    | inr p =>
      obtain ⟨j,z⟩ := p
      cases y with
      | inl i => simp [stack, tagged, Rot.Before, Rot.rotationSumPower, sided, put]
      | inr p => obtain ⟨l,v⟩ := p; simp [stack, tagged, Rot.Before, Rot.rotationSumPower, sided, put]

def runBlocks (k : ℕ) (ds : List ℕ) : Profile m :=
  ds.foldr (fun d s => merge σ false (rotationProfile σ d k) s) (increasingProfile σ 0)

theorem profile_nil (k : ℕ) : profile σ (tagged [] k) = increasingProfile σ 0 := by
  rw [← profile_run]
  apply profile_of_onto σ (A := tagged [] k) (B := run 0) (fun p => Fin.elim0 p.1)
  · exact fun y => Fin.elim0 y
  all_goals exact fun x _ => Fin.elim0 x.1

theorem runBlocks_correct (k : ℕ) (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d) :
    profile σ (tagged ds k) = runBlocks σ k ds := by
  induction ds with
  | nil => exact profile_nil σ k
  | cons d ds ih =>
    simp only [runBlocks, List.foldr_cons]
    rw [tagged_cons, numeric_profile σ d k (hd _ (by simp)), ih (fun e he => hd _ (by simp [he]))]
    rfl

theorem flattened_profile (ds : List ℕ) (k : ℕ) :
    profile σ (tagged ds k) = profile σ (permDiagram (Rot.rotationSumPerm ds ^ k)) := by
  let E := @finSigmaFinEquiv ds.length (fun i => ds.get i)
  apply profile_of_onto σ E E.surjective
  · exact fun x y => Rot.before_iff_fin_lt x y
  · intro x y
    change Rot.Before (Rot.rotationSumPower ds k x) (Rot.rotationSumPower ds k y) ↔
      (Rot.rotationSumPerm ds ^ k) (E x) < (Rot.rotationSumPerm ds ^ k) (E y)
    dsimp only [E]
    rw [Rot.rotationSumPerm_pow_apply_flatten ds k x, Rot.rotationSumPerm_pow_apply_flatten ds k y]
    exact Rot.before_iff_fin_lt _ _

private theorem cast_pow {l n : ℕ} (h : l = n) (π : Equiv.Perm (Fin l)) (k : ℕ) :
    profile σ (permDiagram (((finCongr h).permCongr π)^k)) = profile σ (permDiagram (π^k)) := by
  subst n
  have hh : (finCongr rfl).permCongr π = π := by ext; rfl
  rw [hh]

theorem composition_contains (c : Composition n) (k : ℕ) :
    Contains σ (AB.rotationSumComposition c ^ k) ↔
      Finset.univ ∈ runBlocks σ k c.blocks := by
  rw [contains_iff_profile, AB.rotationSumComposition, cast_pow, ← flattened_profile,
    runBlocks_correct σ k _ (fun d hd => c.blocks_pos hd)]

end PatternChains
