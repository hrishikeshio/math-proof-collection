-- Adapted from the-omega-institute/trureturing (Apache-2.0), commit
-- 7b64cef0618d670686d1dcafdc47236cb7a8b312. See THIRD-PARTY.md.
/- GID: D5/S3/ConceptDynamics/PatternAvoidance/RotationSumPowerPatternAvoidance
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/PatternAvoidance/RotationSumPowerPatternAvoidance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Powered rotation sums avoid 2143 iff at most one block stays nonidentity. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.End
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.PatternAvoidance.RotationSumPowerPatternAvoidance

abbrev Position (d : List Nat) :=
  Sigma fun i : Fin d.length => Fin (d.get i)

def rotVal (m r x : Nat) : Nat :=
  (x + r % m) % m

private lemma rotVal_lt {m r x : Nat} (hm : 0 < m) : rotVal m r x < m := by
  exact Nat.mod_lt _ hm

lemma rotVal_eq_of_lt_cut {m r x : Nat} (hm : 0 < m) (_hx : x < m)
    (hcut : x < m - r % m) : rotVal m r x = x + r % m := by
  unfold rotVal
  rw [Nat.mod_eq_of_lt]
  have hk := Nat.mod_lt r hm
  omega

lemma rotVal_eq_of_cut_le {m r x : Nat} (hm : 0 < m) (hx : x < m)
    (hcut : m - r % m <= x) : rotVal m r x = x + r % m - m := by
  unfold rotVal
  have hk := Nat.mod_lt r hm
  have hge : m <= x + r % m := by omega
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt]
  omega


def Before {d : List Nat} (p q : Position d) : Prop :=
  p.1.val < q.1.val ∨ (p.1.val = q.1.val ∧ p.2.val < q.2.val)

def rotationSumPower (d : List Nat) (r : Nat) (p : Position d) : Position d :=
  ⟨p.1, ⟨rotVal (d.get p.1) r p.2.val,
    rotVal_lt (Nat.zero_lt_of_lt p.2.isLt)⟩⟩


private lemma rotVal_add (m r s x : Nat) :
    rotVal m (r + s) x = rotVal m r (rotVal m s x) := by
  unfold rotVal
  calc
    (x + (r + s) % m) % m = (x + (r + s)) % m := Nat.add_mod_mod x (r + s) m
    _ = (x + s + r) % m := by rw [Nat.add_comm r s, ← Nat.add_assoc]
    _ = ((x + s) % m + r) % m := (Nat.mod_add_mod (x + s) m r).symm
    _ = ((x + s % m) % m + r) % m := by rw [Nat.add_mod_mod]
    _ = ((x + s % m) % m + r % m) % m :=
      (Nat.add_mod_mod ((x + s % m) % m) r m).symm

private lemma rotationSumPower_add (d : List Nat) (r s : Nat) (p : Position d) :
    rotationSumPower d (r + s) p =
      rotationSumPower d r (rotationSumPower d s p) := by
  rcases p with ⟨i, x⟩
  change (⟨i, ⟨rotVal (d.get i) (r + s) x.val, _⟩⟩ : Position d) =
    ⟨i, ⟨rotVal (d.get i) r (rotVal (d.get i) s x.val), _⟩⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Fin.ext
  exact rotVal_add (d.get i) r s x.val

/-- The direct sum of the cyclic rotations `epsilon_m = (2, 3, ..., m, 1)`, flattened
to the canonical finite interval. -/
def rotationSumPerm (d : List Nat) :
    Equiv.Perm (Fin (∑ i : Fin d.length, d.get i)) :=
  let e := @finSigmaFinEquiv d.length (fun i => d.get i)
  (e.symm.trans (Equiv.Perm.sigmaCongrRight fun i => finRotate (d.get i))).trans e

private lemma taggedRotation_apply (d : List Nat) (p : Position d) :
    (Equiv.Perm.sigmaCongrRight fun i => finRotate (d.get i)) p =
      rotationSumPower d 1 p := by
  rcases p with ⟨i, x⟩
  change (⟨i, finRotate (d.get i) x⟩ : Position d) =
    ⟨i, ⟨rotVal (d.get i) 1 x.val, rotVal_lt (Nat.zero_lt_of_lt x.isLt)⟩⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Fin.ext
  simp [rotVal, finRotate_apply, Fin.add_def]

private lemma rotationSumPerm_apply_flatten (d : List Nat) (p : Position d) :
    rotationSumPerm d ((@finSigmaFinEquiv d.length (fun i => d.get i)) p) =
      (@finSigmaFinEquiv d.length (fun i => d.get i)) (rotationSumPower d 1 p) := by
  simp only [rotationSumPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact congrArg _ (taggedRotation_apply d p)

lemma rotationSumPerm_pow_apply_flatten (d : List Nat) (r : Nat) (p : Position d) :
    (rotationSumPerm d ^ r) ((@finSigmaFinEquiv d.length (fun i => d.get i)) p) =
      (@finSigmaFinEquiv d.length (fun i => d.get i)) (rotationSumPower d r p) := by
  induction r with
  | zero =>
      rcases p with ⟨i, x⟩
      simp only [pow_zero, Equiv.Perm.one_apply]
      apply congrArg (@finSigmaFinEquiv d.length (fun i => d.get i))
      change (⟨i, x⟩ : Position d) =
        ⟨i, ⟨rotVal (d.get i) 0 x.val, rotVal_lt (Nat.zero_lt_of_lt x.isLt)⟩⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply Fin.ext
      simp only [rotVal, Nat.zero_mod, Nat.add_zero]
      exact (Nat.mod_eq_of_lt x.isLt).symm
  | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, rotationSumPerm_apply_flatten]
      apply congrArg _
      calc
        rotationSumPower d 1 (rotationSumPower d r p) =
            rotationSumPower d (1 + r) p := (rotationSumPower_add d 1 r p).symm
        _ = rotationSumPower d r.succ p := by rw [Nat.one_add]

private def blockOffset (d : List Nat) (k : Nat) : Nat :=
  ∑ x ∈ Finset.range k, d.getD x 0

private lemma finSigmaFinEquiv_val (d : List Nat) (p : Position d) :
    ((@finSigmaFinEquiv d.length (fun i => d.get i)) p : Nat) =
      blockOffset d p.1.val + p.2.val := by
  rw [finSigmaFinEquiv_apply]
  simp only [blockOffset]
  rw [← Fin.sum_univ_eq_sum_range (fun x => d.getD x 0) p.1.val]
  congr 1
  apply Finset.sum_congr rfl
  intro k _hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (k.isLt.trans p.1.isLt)]
  simp only [Option.getD_some, List.get_eq_getElem]
  rfl

private lemma blockOffset_succ (d : List Nat) (k : Nat) :
    blockOffset d (k + 1) = blockOffset d k + d.getD k 0 := by
  simp [blockOffset, Finset.sum_range_succ]

private lemma blockOffset_add_block_le {d : List Nat} {i j : Fin d.length}
    (hij : i.val < j.val) :
    blockOffset d i.val + d.get i ≤ blockOffset d j.val := by
  have hi : d.getD i.val 0 = d.get i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
    simp [List.get_eq_getElem]
  have hfirst : blockOffset d i.val + d.get i = blockOffset d (i.val + 1) := by
    rw [blockOffset_succ, hi]
  have hle : i.val + 1 ≤ j.val := by omega
  have hs := Finset.sum_range_add_sum_Ico (fun x => d.getD x 0) hle
  change blockOffset d (i.val + 1) +
    (∑ k ∈ Finset.Ico (i.val + 1) j.val, d.getD k 0) = blockOffset d j.val at hs
  rw [hfirst, ← hs]
  exact Nat.le_add_right _ _

lemma before_iff_fin_lt {d : List Nat} (p q : Position d) :
    Before p q ↔
      (@finSigmaFinEquiv d.length (fun i => d.get i)) p <
        (@finSigmaFinEquiv d.length (fun i => d.get i)) q := by
  rcases p with ⟨i, x⟩
  rcases q with ⟨j, y⟩
  change (i.val < j.val ∨ (i.val = j.val ∧ x.val < y.val)) ↔ _
  rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val]
  dsimp only
  constructor
  · rintro (hij | ⟨hij, hxy⟩)
    · have hbound := blockOffset_add_block_le hij
      have hxLt : x.val < d.get i := x.isLt
      omega
    · have hidx : i = j := Fin.ext hij
      subst j
      omega
  · intro hlt
    by_cases hij : i.val < j.val
    · exact Or.inl hij
    by_cases hji : j.val < i.val
    · have hbound := blockOffset_add_block_le hji
      have hyLt : y.val < d.get j := y.isLt
      omega
    · right
      have hidx : i = j := Fin.ext (by omega)
      subst j
      exact ⟨rfl, by omega⟩


end D5.S3.ConceptDynamics.PatternAvoidance.RotationSumPowerPatternAvoidance
