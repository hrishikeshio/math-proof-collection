import SchroederChildren

/-!
# Exact diagonal avoidance inside a retained spine

Author: Hrishikesh Huilgolkar.

A spine record of side size `l` in a permutation of size `n` determines
avoidance at every displacement of absolute value at most `n - 2*l`,
up to the avoidance of one translated displacement by the remaining tree.
-/

namespace SeparableSource.SchroederChildren

private def childTotal (ts : List PackedTree) : ℕ := (ts.map Sigma.fst).sum

private theorem childTotal_cons (t : PackedTree) (ts : List PackedTree) :
    childTotal (t :: ts) = t.1 + childTotal ts := rfl

private theorem childTotal_append (as bs : List PackedTree) :
    childTotal (as ++ bs) = childTotal as + childTotal bs := by
  simp [childTotal, List.map_append, List.sum_append]

private theorem miss_of_outside {n : ℕ} (p : Equiv.Perm (Fin n)) (d : ℤ)
    (h : (n : ℤ) ≤ d ∨ d ≤ -(n : ℤ)) : miss p d := by
  intro i hi
  have hi' := i.isLt
  have hp := (p i).isLt
  change ((p i).val : ℤ) - (i.val : ℤ) = d at hi
  omega

private theorem right_children_miss (ts : List PackedTree) (left : ℕ) (d : ℤ)
    (h : d + (left : ℤ) ≥ (childTotal ts : ℤ)) :
    missesChildren false left ts d := by
  induction ts generalizing left with
  | nil => trivial
  | cons a as ih =>
    rw [childTotal_cons, Nat.cast_add] at h
    change miss a.2.toPerm (d - (childTotal as : ℤ) + left) ∧
      missesChildren false (left + a.1) as d
    refine ⟨miss_of_outside _ _ (Or.inl (by omega)), ih (left + a.1) ?_⟩
    rw [Nat.cast_add]
    omega

private theorem skew_miss_iff_central (before after : List PackedTree) (t : PackedTree)
    (left : ℕ) (d : ℤ)
    (hl : - (t.1 : ℤ) + (childTotal before : ℤ) + childTotal after + left ≤ d)
    (hr : d + (left : ℤ) + childTotal before + childTotal after ≤ (t.1 : ℤ)) :
    missesChildren false left (before ++ t :: after) d ↔
      miss t.2.toPerm (d - (childTotal after : ℤ) + (left + childTotal before : ℕ)) := by
  induction before generalizing left with
  | nil =>
    change miss t.2.toPerm (d - (childTotal after : ℤ) + left) ∧
      missesChildren false (left + t.1) after d ↔
      miss t.2.toPerm (d - (childTotal after : ℤ) + left)
    have hs := right_children_miss after (left + t.1) d (by
      change -(t.1 : ℤ) + 0 + childTotal after + left ≤ d at hl
      rw [Nat.cast_add]
      omega)
    simp [hs]
  | cons a as ih =>
    rw [childTotal_cons, Nat.cast_add] at hl hr
    change (miss a.2.toPerm (d - (childTotal (as ++ t :: after) : ℤ) + left) ∧
      missesChildren false (left + a.1) (as ++ t :: after) d) ↔
      miss t.2.toPerm (d - (childTotal after : ℤ) + (left + childTotal (a :: as) : ℕ))
    have ha : miss a.2.toPerm (d - (childTotal (as ++ t :: after) : ℤ) + left) := by
      apply miss_of_outside
      right
      rw [childTotal_append, childTotal_cons, Nat.cast_add, Nat.cast_add]
      omega
    simp only [ha, true_and, childTotal_cons, ← Nat.add_assoc]
    apply ih
    · rw [Nat.cast_add]
      omega
    · rw [Nat.cast_add]
      omega

/-- The target in the distinguished child of a retained node. -/
def RootRecord.childTarget {positive : Bool} (root : RootRecord positive) (d : ℤ) : ℤ :=
  if positive then d else d - (childTotal root.after : ℤ) + childTotal root.before

/-- At a direct level every side child must avoid the current target. -/
def RootRecord.directSideMiss {positive : Bool} (root : RootRecord positive) (d : ℤ) : Prop :=
  if positive then ∀ a ∈ root.before ++ root.after, miss a.2.toPerm d else True

theorem RootRecord.abs_childTarget_le {positive : Bool} (root : RootRecord positive) (d : ℤ) :
    |root.childTarget d| ≤ |d| + (root.sideSize : ℤ) := by
  have h : (root.sideSize : ℤ) = (childTotal root.before : ℤ) + childTotal root.after := by
    simp [RootRecord.sideSize, childTotal]
  have h₀ := le_abs_self d
  have h₁ := neg_abs_le d
  cases positive with
  | false =>
    simp [RootRecord.childTarget, h, abs_le]
    exact ⟨by omega, by omega⟩
  | true =>
    simp only [RootRecord.childTarget, if_true]
    omega

theorem RootRecord.fill_miss_iff_of_interior {positive : Bool} (root : RootRecord positive)
    (t : PackedTree) (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) (d : ℤ)
    (h : |d| + (root.sideSize : ℤ) ≤ (t.1 : ℤ)) :
    miss (root.fill t ht).1.2.toPerm d ↔
      root.directSideMiss d ∧ miss t.2.toPerm (root.childTarget d) := by
  rw [root.fill_miss_iff]
  have hsize : (root.sideSize : ℤ) = (childTotal root.before : ℤ) + childTotal root.after := by
    simp [RootRecord.sideSize, childTotal]
  rw [hsize] at h
  have h₀ := le_abs_self d
  have h₁ := neg_abs_le d
  cases positive with
  | false =>
    simpa [RootRecord.directSideMiss, RootRecord.childTarget] using
      skew_miss_iff_central root.before root.after t 0 d (by simp; omega) (by simp; omega)
  | true =>
    rw [missesChildren_direct_iff]
    simp only [RootRecord.directSideMiss, RootRecord.childTarget, if_true, List.mem_append,
      List.mem_cons]
    constructor
    · intro ha
      exact ⟨fun a hmem => ha a (hmem.imp_right Or.inr), ha t (Or.inr (Or.inl rfl))⟩
    · rintro ⟨hs, ht'⟩ a (ha | rfl | ha)
      · exact hs a (Or.inl ha)
      · exact ht'
      · exact hs a (Or.inr ha)

/-- Translate a target all the way to the remaining subtree. -/
def SpineRecord.bottomTarget : {positive : Bool} → SpineRecord positive → ℤ → ℤ
  | _, .stop _, d => d
  | _, .step root tail, d => tail.bottomTarget (root.childTarget d)

/-- The avoidance events in the direct side children of a retained spine. -/
def SpineRecord.directSidesMiss : {positive : Bool} → SpineRecord positive → ℤ → Prop
  | _, .stop _, _ => True
  | _, .step root tail, d => root.directSideMiss d ∧ tail.directSidesMiss (root.childTarget d)

/-- If the total size is `n` and the side size is `l`, the hypothesis is
`|d| ≤ n - 2*l`. Every skew-side child misses such a displacement. -/
theorem SpineRecord.fill_miss_iff_of_interior {positive : Bool} (record : SpineRecord positive)
    (t : FittingTree record.bottomSign) (d : ℤ)
    (h : |d| + (record.sideSize : ℤ) ≤ (t.1.1 : ℤ)) :
    miss (record.fill t).1.2.toPerm d ↔
      record.directSidesMiss d ∧ miss t.1.2.toPerm (record.bottomTarget d) := by
  induction record generalizing d with
  | stop positive => simp [SpineRecord.fill, SpineRecord.directSidesMiss, SpineRecord.bottomTarget]
  | @step positive root tail ih =>
    change |d| + ((root.sideSize + tail.sideSize : ℕ) : ℤ) ≤ (t.1.1 : ℤ) at h
    rw [Nat.cast_add] at h
    have htail : |root.childTarget d| + (tail.sideSize : ℤ) ≤ (t.1.1 : ℤ) := by
      have htarget := root.abs_childTarget_le d
      omega
    have hroot : |d| + (root.sideSize : ℤ) ≤ ((tail.fill t).1.1 : ℤ) := by
      rw [tail.fill_size t, Nat.cast_add]
      omega
    change (miss (root.fill (tail.fill t).1 _).1.2.toPerm d) ↔
      (root.directSideMiss d ∧ tail.directSidesMiss (root.childTarget d)) ∧
        miss t.1.2.toPerm (tail.bottomTarget (root.childTarget d))
    rw [root.fill_miss_iff_of_interior _ _ _ hroot, ih t (root.childTarget d) htail, and_assoc]

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.RootRecord.fill_miss_iff_of_interior
#print axioms SeparableSource.SchroederChildren.SpineRecord.fill_miss_iff_of_interior
