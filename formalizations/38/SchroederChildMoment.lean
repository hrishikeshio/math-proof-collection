import SchroederMarkedAncestor

/-!
# The marked-child fibers are the ordered children of the actual tree

This identifies the child sum in the outer marked-path recurrence with
the list of children at an actual Schröder root. The binary displacement
identities then give the local equation for the point powers.
-/

noncomputable section
open scoped Classical ENNReal BigOperators

namespace SeparableSource.SchroederChildren

def asFitting {s : Bool} (t : CanonicalRoot s) : FittingTree s :=
  ⟨t.1, t.2.1, Or.inl t.2.2⟩

def orderedChildren {s : Bool} (t : CanonicalRoot s) : List PackedTree :=
  childrenFor s t.1.2

private def listSize (ts : List PackedTree) : ℕ := (ts.map Sigma.fst).sum

private theorem child_fits (s : Bool) (t : PackedTree) :
    Fits (!s) t ↔ t.2.leftIndecomposable ∧ rootKind t.2 ≠ some s := by
  cases s <;> cases h : rootKind t.2 <;> simp [Fits, h]

private abbrev ChildFiber {s : Bool} (t : CanonicalRoot s) :=
  {p : RootRecord s × FittingTree (!s) // fillMarkedChild p = asFitting t}

private theorem children_of_childFiber {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) :
    orderedChildren t = p.1.1.before ++ p.1.2.1 :: p.1.1.after := by
  let u := p.1.1.fill p.1.2.1 ((child_fits s p.1.2.1).1 p.1.2.2)
  have h : u = t := Subtype.ext (congrArg (fun v : FittingTree s => v.1) p.2)
  calc
    _ = orderedChildren u := congrArg orderedChildren h.symm
    _ = _ := p.1.1.fill_children _ _

private def childFiberIndex {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) :
    Fin (orderedChildren t).length :=
  ⟨p.1.1.before.length, by rw [children_of_childFiber t p, List.length_append, List.length_cons]; omega⟩

private theorem childFiberIndex_injective {s : Bool} (t : CanonicalRoot s) :
    Function.Injective (childFiberIndex t) := by
  intro p q h
  have hlen : p.1.1.before.length = q.1.1.before.length := congrArg Fin.val h
  have hlist := (children_of_childFiber t p).symm.trans (children_of_childFiber t q)
  have hb : p.1.1.before = q.1.1.before := by
    calc
      _ = (p.1.1.before ++ p.1.2.1 :: p.1.1.after).take p.1.1.before.length := List.take_left.symm
      _ = _ := by rw [hlist, hlen, List.take_left]
  rw [hb] at hlist
  obtain ⟨hc, ha⟩ := List.cons.inj (List.append_cancel_left hlist)
  have hr (a b : RootRecord s) (hb : a.before = b.before) (ha : a.after = b.after) : a = b := by
    cases a
    cases b
    simp_all
  exact Subtype.ext (Prod.ext (hr _ _ hb ha) (Subtype.ext hc))

private theorem childFiberIndex_surjective {s : Bool} (t : CanonicalRoot s) :
    Function.Surjective (childFiberIndex t) := by
  intro i
  let xs := orderedChildren t
  let before := xs.take i
  let after := xs.drop (i + 1)
  let a := xs[i]
  have hi : i.1 < xs.length := i.isLt
  have hsplit : before ++ a :: after = xs := by
    calc
      _ = xs.take i ++ xs.drop i :=
        congrArg (xs.take i ++ ·) (List.drop_eq_getElem_cons hi).symm
      _ = xs := List.take_append_drop _ _
  let node := nodeEquiv s t
  have hmember : a ∈ node.children := List.getElem_mem i.isLt
  have ha := node.alternating a hmember
  let u : FittingTree (!s) := ⟨a, (child_fits s a).2 ha⟩
  have hSide : before ≠ [] ∨ after ≠ [] := by
    by_contra! h
    have hn : 2 ≤ xs.length := node.arity
    rw [← hsplit, h.1, h.2] at hn
    simp at hn
  let r : RootRecord s :=
    ⟨before, after, hSide, fun b hb => node.alternating b (by
      change b ∈ xs
      rw [← hsplit, List.mem_append, List.mem_cons]
      rcases List.mem_append.mp hb with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h))⟩
  have hnode : r.fillNode a ha = node := NodeData.ext hsplit
  have hfill : fillMarkedChild (r, u) = asFitting t := by
    apply Subtype.ext
    change ((nodeEquiv s).symm (r.fillNode a ha)).1 = t.1
    rw [hnode, Equiv.symm_apply_apply]
  refine ⟨⟨(r, u), hfill⟩, ?_⟩
  apply Fin.ext
  exact List.length_take_of_le i.isLt.le

/-- Each child in the marked-child fiber occurs once, at its ordinal
position in the actual root's ordered list. -/
def childFiberEquiv {s : Bool} (t : CanonicalRoot s) :
    ChildFiber t ≃ Fin (orderedChildren t).length :=
  Equiv.ofBijective (childFiberIndex t) ⟨childFiberIndex_injective t, childFiberIndex_surjective t⟩

private theorem childFiber_eq_getElem {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) :
    p.1.2.1 = (orderedChildren t)[childFiberEquiv t p] := by
  have hdrop : (orderedChildren t).drop (childFiberEquiv t p) = p.1.2.1 :: p.1.1.after := by
    change (orderedChildren t).drop p.1.1.before.length = _
    rw [children_of_childFiber t p, List.drop_left]
  rw [List.drop_eq_getElem_cons (childFiberEquiv t p).isLt] at hdrop
  exact (List.cons.inj hdrop).1.symm

private theorem childFiber_before {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) :
    p.1.1.before = (orderedChildren t).take (childFiberEquiv t p) := by
  change p.1.1.before = (orderedChildren t).take p.1.1.before.length
  rw [children_of_childFiber t p, List.take_left]

private theorem childFiber_after {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) :
    p.1.1.after = (orderedChildren t).drop ((childFiberEquiv t p).1 + 1) := by
  change p.1.1.after = (orderedChildren t).drop (p.1.1.before.length + 1)
  rw [List.drop_add_one_eq_tail_drop, children_of_childFiber t p, List.drop_left]
  rfl

/-- The target tested in the child at position `i` of the actual node. -/
def nodeChildTarget {s : Bool} (t : CanonicalRoot s) (i : Fin (orderedChildren t).length) (x : ℤ) : ℤ :=
  if s then x else x - (listSize ((orderedChildren t).drop (i.1 + 1)) : ℤ) + listSize ((orderedChildren t).take i)

private theorem childFiber_target {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) (x : ℤ) :
    p.1.1.childTarget x = nodeChildTarget t (childFiberEquiv t p) x := by
  change (if s then x else x - (listSize p.1.1.after : ℤ) + listSize p.1.1.before) = _
  rw [childFiber_before t p, childFiber_after t p, nodeChildTarget]

/-- The (r)-th raw point power at a concrete fitting tree. -/
def pointPowerToll (r : ℕ) : PointToll := fun _ t x =>
  (diagonalPointCount t.1.2.toPerm x : ℝ≥0∞) ^ r

/-- The child toll for actual point powers is the finite ordered sum of
the child point powers at their induced targets. -/
theorem childToll_pointPower_eq_sum (r : ℕ) {s : Bool} (t : CanonicalRoot s) (x : ℤ) :
    childToll (pointPowerToll r) s (asFitting t) x = ∑ i : Fin (orderedChildren t).length,
      (diagonalPointCount ((orderedChildren t)[i]).2.toPerm (nodeChildTarget t i x) : ℝ≥0∞) ^ r := by
  unfold childToll pointPowerToll
  rw [← (childFiberEquiv t).symm.tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  let p := (childFiberEquiv t).symm i
  have ha : p.1.2.1 = (orderedChildren t)[i] := by simpa [p] using childFiber_eq_getElem t p
  have hx : p.1.1.childTarget x = nodeChildTarget t i x := by simpa [p] using childFiber_target t p x
  change (diagonalPointCount p.1.2.1.2.toPerm (p.1.1.childTarget x) : ℝ≥0∞) ^ r = _
  rw [ha, hx]

/-- Sum the point powers of a list of children, with their actual skew
shifts when the root is skew. -/
def orderedPointPowerSum (r : ℕ) (s : Bool) : ℕ → List PackedTree → ℤ → ℝ≥0∞
  | _, [], _ => 0
  | left, t :: ts, x =>
    (diagonalPointCount t.2.toPerm (if s then x else x - (listSize ts : ℤ) + left) : ℝ≥0∞) ^ r +
      orderedPointPowerSum r s (left + t.1) ts x

private def listChildTarget (s : Bool) (left : ℕ) (ts : List PackedTree)
    (i : Fin ts.length) (x : ℤ) : ℤ :=
  if s then x else x - (listSize (ts.drop (i.1 + 1)) : ℤ) + (left + listSize (ts.take i) : ℕ)

private theorem orderedPointPowerSum_index (r : ℕ) (s : Bool) (left : ℕ)
    (ts : List PackedTree) (x : ℤ) :
    orderedPointPowerSum r s left ts x =
      ∑ i : Fin ts.length, (diagonalPointCount ts[i].2.toPerm (listChildTarget s left ts i x) : ℝ≥0∞) ^ r := by
  induction ts generalizing left with
  | nil => simp [orderedPointPowerSum]
  | cons t ts ih =>
    rw [orderedPointPowerSum, ih]
    change _ = ∑ i : Fin (ts.length + 1),
      (diagonalPointCount (t :: ts)[i].2.toPerm (listChildTarget s left (t :: ts) i x) : ℝ≥0∞) ^ r
    rw [Fin.sum_univ_succ]
    simp [listChildTarget, listSize, Nat.add_assoc]
    rfl

theorem childToll_pointPower_eq_list (r : ℕ) {s : Bool} (t : CanonicalRoot s) (x : ℤ) :
    childToll (pointPowerToll r) s (asFitting t) x =
      orderedPointPowerSum r s 0 (orderedChildren t) x := by
  rw [childToll_pointPower_eq_sum, orderedPointPowerSum_index]
  simp [nodeChildTarget, listChildTarget]

private theorem fuseRight_none_iff (s : Bool) (ts : List PackedTree) :
    fuseRight s ts = none ↔ ts = [] := by cases ts <;> simp [fuseRight]

private theorem fuseRight_pointPower_eq_ordered (s : Bool) (r : ℕ) (hr : 0 < r)
    (hDirect : s = true → r = 1) (left : ℕ) (ts : List PackedTree) (x : ℤ)
    (hAlt : ∀ t ∈ ts, t.2.leftIndecomposable ∧ rootKind t.2 ≠ some s)
    {t : PackedTree} (hFuse : fuseRight s ts = some t) :
    (diagonalPointCount t.2.toPerm (if s then x else x + left) : ℝ≥0∞) ^ r =
      orderedPointPowerSum r s left ts x := by
  induction ts generalizing t left with
  | nil => simp [fuseRight] at hFuse
  | cons a ts ih =>
    cases h : fuseRight s ts with
    | none =>
      have he := (fuseRight_none_iff s ts).1 h
      subst ts
      simp only [fuseRight, Option.elim_none, Option.some.injEq] at hFuse
      subst t
      simp [orderedPointPowerSum, listSize]
    | some b =>
      have hAlt' (u : PackedTree) (hu : u ∈ ts) :
          u.2.leftIndecomposable ∧ rootKind u.2 ≠ some s :=
        hAlt u (List.mem_cons_of_mem _ hu)
      have hb : b.1 = listSize ts := (fuseRight_properties s ts hAlt' h).2.1
      change some ((fuseRight s ts).elim a (glue s a)) = some t at hFuse
      rw [h, Option.elim_some, Option.some.injEq] at hFuse
      subst t
      have htail := ih (left + a.1) hAlt' h
      rw [orderedPointPowerSum, ← htail]
      cases s with
      | false =>
        change (diagonalPointCount (skewSum a.2.toPerm b.2.toPerm) (x + left) : ℝ≥0∞) ^ r =
          (diagonalPointCount a.2.toPerm (x - (listSize ts : ℤ) + left) : ℝ≥0∞) ^ r +
          (diagonalPointCount b.2.toPerm (x + (left + a.1 : ℕ)) : ℝ≥0∞) ^ r
        rw [← Nat.cast_pow, diagonalPointPower_skewSum _ _ _ hr.ne', Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
        have he₁ : x + (left : ℤ) - b.1 = x - (listSize ts : ℤ) + left := by rw [hb]; ring
        have he₂ : x + (left : ℤ) + a.1 = x + (↑(left + a.1) : ℤ) := by push_cast; ring
        rw [he₁, he₂]
      | true =>
        have hr' := hDirect rfl
        subst r
        change (diagonalPointCount (directSum a.2.toPerm b.2.toPerm) x : ℝ≥0∞) ^ 1 =
          (diagonalPointCount a.2.toPerm x : ℝ≥0∞) ^ 1 + (diagonalPointCount b.2.toPerm x : ℝ≥0∞) ^ 1
        rw [diagonalPointCount_directSum, Nat.cast_add]
        simp

private theorem pointPower_eq_childToll (r : ℕ) (hr : 0 < r) {s : Bool}
    (hDirect : s = true → r = 1) (t : CanonicalRoot s) (x : ℤ) :
    pointPowerToll r s (asFitting t) x = childToll (pointPowerToll r) s (asFitting t) x := by
  rw [childToll_pointPower_eq_list]
  have hAlt := childrenFor_alternate s t.1.2 t.2.1
  have hFuse := fuse_childrenFor s t.1.2
  simpa only [pointPowerToll, asFitting, orderedChildren, Nat.cast_zero, add_zero, ite_self] using
    fuseRight_pointPower_eq_ordered s r hr hDirect 0 (orderedChildren t) x hAlt hFuse

/-- At any skew root the nonzero child contribution is unique, so the
point moment is exactly its child sum, including all orders up to four. -/
theorem pointPowerToll_skew_eq_childToll (r : ℕ) (hr : 0 < r)
    (t : CanonicalRoot false) (x : ℤ) :
    pointPowerToll r false (asFitting t) x = childToll (pointPowerToll r) false (asFitting t) x :=
  pointPower_eq_childToll r hr (by intro h; cases h) t x

/-- At a direct actual root the first moment is the sum of the child counts. -/
theorem pointPowerToll_one_eq_childToll {s : Bool} (t : CanonicalRoot s) (x : ℤ) :
    pointPowerToll 1 s (asFitting t) x = childToll (pointPowerToll 1) s (asFitting t) x :=
  pointPower_eq_childToll 1 (by norm_num) (fun _ => rfl) t x

private theorem orderedPointPowerSum_le_plainPower (r : ℕ) (hr : 0 < r) (s : Bool)
    (left : ℕ) (ts : List PackedTree) (x : ℤ) :
    orderedPointPowerSum r s left ts x ≤ (orderedPointPowerSum 1 s left ts x) ^ r := by
  induction ts generalizing left with
  | nil => simp [orderedPointPowerSum, zero_pow hr.ne']
  | cons a ts ih =>
    rw [orderedPointPowerSum, orderedPointPowerSum, pow_one]
    exact (add_le_add_right (ih (left + a.1)) _).trans (pow_add_pow_le zero_le zero_le hr.ne')

/-- The sole leaf in either fitting sign. -/
def pointLeafTree (s : Bool) : FittingTree s := ⟨⟨1, .leaf⟩, trivial, Or.inr rfl⟩

private theorem leaf_eq_pointLeafTree {s : Bool} (t : FittingTree s) (h : rootKind t.1.2 = none) :
    t = pointLeafTree s := by
  obtain ⟨⟨n, t⟩, ht⟩ := t
  cases t with
  | leaf => rfl
  | direct _ _ => cases h
  | skew _ _ => cases h

private theorem childToll_pointLeafTree (T : PointToll) (s : Bool) (x : ℤ) :
    childToll T s (pointLeafTree s) x = 0 := by
  let _ : IsEmpty {p : RootRecord s × FittingTree (!s) // fillMarkedChild p = pointLeafTree s} :=
    ⟨fun p => by
      have hf := fillMarkedChild_size_lt p.1
      have hc := p.1.2.1.2.size_pos
      have he := congrArg (fun t : FittingTree s => t.1.1) p.2
      change (fillMarkedChild p.1).1.1 = 1 at he
      omega⟩
  rw [childToll, tsum_empty]

theorem pointPowerToll_pointLeafTree (r : ℕ) (hr : 0 < r) (s : Bool) (x : ℤ) :
    pointPowerToll r s (pointLeafTree s) x = offsetWeight 0 x := by
  unfold pointPowerToll pointLeafTree diagonalPointCount offsetWeight
  simp only [SignedBinaryTree.toPerm]
  by_cases h : x = 0
  · subst x
    simp
  · simp [h, Ne.symm h, zero_pow hr.ne']

theorem childToll_pointPower_le (r : ℕ) (hr : 0 < r) (s : Bool) (t : FittingTree s) (x : ℤ) :
    childToll (pointPowerToll r) s t x ≤ pointPowerToll r s t x := by
  by_cases h : rootKind t.1.2 = none
  · rw [leaf_eq_pointLeafTree t h, childToll_pointLeafTree]
    exact zero_le
  · let a : CanonicalRoot s := ⟨t.1, t.2.1, t.2.2.resolve_right h⟩
    have ha : asFitting a = t := Subtype.ext rfl
    have hineq := orderedPointPowerSum_le_plainPower r hr s 0 (orderedChildren a) x
    rw [← childToll_pointPower_eq_list r a, ← childToll_pointPower_eq_list 1 a,
      ← pointPowerToll_one_eq_childToll a, ha] at hineq
    simpa only [pointPowerToll, pow_one] using hineq

/-- The local toll is the leaf contribution or the tuples that genuinely
split at this root, counted by subtracting the all-in-one-child powers. -/
def localPointSplitToll (r : ℕ) : PointToll :=
  fun s t x => pointPowerToll r s t x - childToll (pointPowerToll r) s t x

theorem pointPowerToll_local_identity (r : ℕ) (hr : 0 < r) (s : Bool) (t : FittingTree s) (x : ℤ) :
    pointPowerToll r s t x = localPointSplitToll r s t x + childToll (pointPowerToll r) s t x :=
  (tsub_add_cancel_of_le (childToll_pointPower_le r hr s t x)).symm

theorem localPointSplitToll_pointLeafTree (r : ℕ) (hr : 0 < r) (s : Bool) (x : ℤ) :
    localPointSplitToll r s (pointLeafTree s) x = offsetWeight 0 x := by
  rw [localPointSplitToll, childToll_pointLeafTree, tsub_zero, pointPowerToll_pointLeafTree r hr]

theorem localPointSplitToll_skew_root (r : ℕ) (hr : 0 < r) (t : CanonicalRoot false) (x : ℤ) :
    localPointSplitToll r false (asFitting t) x = 0 := by
  rw [localPointSplitToll, ← pointPowerToll_skew_eq_childToll r hr, tsub_self]

theorem localPointSplitToll_direct_root (r : ℕ) (t : CanonicalRoot true) (x : ℤ) :
    localPointSplitToll r true (asFitting t) x =
      (diagonalPointCount t.1.2.toPerm x : ℝ≥0∞) ^ r -
      ∑ i : Fin (orderedChildren t).length,
        (diagonalPointCount ((orderedChildren t)[i]).2.toPerm x : ℝ≥0∞) ^ r := by
  rw [localPointSplitToll, childToll_pointPower_eq_sum]
  simp [nodeChildTarget, pointPowerToll, asFitting]

/-- A fitting tree consists of the unique leaf or a genuine root of its
prescribed sign. -/
def fittingTreeRootEquiv (s : Bool) : Unit ⊕ CanonicalRoot s ≃ FittingTree s :=
  Equiv.ofBijective (Sum.elim (fun _ => pointLeafTree s) asFitting) (by
    constructor
    · intro a b h
      rcases a with a | a <;> rcases b with b | b
      · cases a; cases b; rfl
      · have he := congrArg (fun t : FittingTree s => rootKind t.1.2) h
        change none = rootKind b.1.2 at he
        rw [b.2.2] at he
        cases he
      · have he := congrArg (fun t : FittingTree s => rootKind t.1.2) h
        change rootKind a.1.2 = none at he
        rw [a.2.2] at he
        cases he
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : FittingTree s => t.1) h))
    · intro t
      by_cases ht : rootKind t.1.2 = none
      · exact ⟨Sum.inl (), (leaf_eq_pointLeafTree t ht).symm⟩
      · exact ⟨Sum.inr ⟨t.1, t.2.1, t.2.2.resolve_right ht⟩, Subtype.ext rfl⟩)

theorem meanToll_eq_leaf_add_roots (T : PointToll) (s : Bool) (x : ℤ) :
    meanToll T s x =
      ENNReal.ofReal pointLeafProbability * T s (pointLeafTree s) x +
        ∑' t : CanonicalRoot s, ENNReal.ofReal (boltzmannTreeWeight (asFitting t)) * T s (asFitting t) x := by
  let e := fittingTreeRootEquiv s
  let f := fun v : Unit ⊕ CanonicalRoot s =>
    ENNReal.ofReal (boltzmannTreeWeight (e v)) * T s (e v) x
  have hf : (∑' v, f v) = (∑' u : Unit, f (.inl u)) + ∑' t : CanonicalRoot s, f (.inr t) :=
    Summable.tsum_sum (f := f) ENNReal.summable ENNReal.summable
  rw [meanToll, ← e.tsum_eq]
  change (∑' v, f v) = _
  rw [hf]
  have h : boltzmannTreeWeight (pointLeafTree s) = pointLeafProbability := by
    simp [boltzmannTreeWeight, pointLeafTree, pointLeafProbability]
  have hEval (u : Unit) : f (.inl u) =
      ENNReal.ofReal pointLeafProbability * T s (pointLeafTree s) x := by
    change ENNReal.ofReal (boltzmannTreeWeight (pointLeafTree s)) * T s (pointLeafTree s) x = _
    rw [h]
  have hUnit : (∑' u : Unit, f (.inl u)) =
      ENNReal.ofReal pointLeafProbability * T s (pointLeafTree s) x := by
    rw [tsum_fintype]
    simp [hEval]
  rw [hUnit]
  rfl

theorem meanLocalPointSplitToll_eq_leaf_add_roots (r : ℕ) (hr : 0 < r) (s : Bool) (x : ℤ) :
    meanToll (localPointSplitToll r) s x =
      ENNReal.ofReal pointLeafProbability * offsetWeight 0 x +
        ∑' t : CanonicalRoot s, ENNReal.ofReal (boltzmannTreeWeight (asFitting t)) *
          localPointSplitToll r s (asFitting t) x := by
  rw [meanToll_eq_leaf_add_roots, localPointSplitToll_pointLeafTree r hr]

theorem meanLocalPointSplitToll_skew (r : ℕ) (hr : 0 < r) (x : ℤ) :
    meanToll (localPointSplitToll r) false x = ENNReal.ofReal pointLeafProbability * offsetWeight 0 x := by
  rw [meanLocalPointSplitToll_eq_leaf_add_roots r hr]
  simp [localPointSplitToll_skew_root r hr]

private theorem pointPowerToll_finite (r : ℕ) (s : Bool) (t : FittingTree s) (x : ℤ) :
    ENNReal.ofReal (boltzmannTreeWeight t) * pointPowerToll r s t x ≠ ∞ := by
  unfold pointPowerToll
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by simp))

theorem meanPointPower_toReal (r : ℕ) (s : Bool) (x : ℤ) :
    (meanToll (pointPowerToll r) s x).toReal = boltzmannPointMoment s x 1 r := by
  unfold meanToll boltzmannPointMoment
  rw [ENNReal.tsum_toReal_eq (fun t => pointPowerToll_finite r s t x)]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (boltzmannTreeWeight_nonneg _),
    pointPowerToll, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    weightedPointPower, normalizedPointCount, div_one]

theorem summable_weightedPointPower_of_mean_ne_top (r : ℕ) (s : Bool) (x : ℤ)
    (h : meanToll (pointPowerToll r) s x ≠ ∞) :
    Summable (weightedPointPower (s := s) x 1 r) := by
  have h := ENNReal.summable_toReal h
  apply h.congr
  intro t
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (boltzmannTreeWeight_nonneg _),
    pointPowerToll, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    weightedPointPower, normalizedPointCount, div_one]

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.childFiberEquiv
#print axioms SeparableSource.SchroederChildren.childToll_pointPower_eq_sum
#print axioms SeparableSource.SchroederChildren.pointPowerToll_skew_eq_childToll
#print axioms SeparableSource.SchroederChildren.pointPowerToll_local_identity
#print axioms SeparableSource.SchroederChildren.meanLocalPointSplitToll_eq_leaf_add_roots
