import SchroederOccupationMoments
import SchroederDisplacementLaw

/-!
# A marked point determines a finite Schröder spine

The point position selects the unique child whose interval contains it.
After removing the side children the same selection recurses in a strictly
smaller tree. The last tree is a leaf.
-/

noncomputable section

namespace SeparableSource.SchroederChildren

private def listLeaves (ts : List PackedTree) : ℕ := (ts.map Sigma.fst).sum

private theorem listLeaves_append (a b : List PackedTree) :
    listLeaves (a ++ b) = listLeaves a + listLeaves b := by
  simp [listLeaves]

private theorem listLeaves_cons (t : PackedTree) (ts : List PackedTree) :
    listLeaves (t :: ts) = t.1 + listLeaves ts := by
  simp [listLeaves]

private theorem listLeaves_nil : listLeaves [] = 0 := rfl

private theorem pointed_split_exists (ts : List PackedTree) (i : ℕ) (hi : i < listLeaves ts) :
    ∃ before child after, ts = before ++ child :: after ∧
      listLeaves before ≤ i ∧ i < listLeaves before + child.1 := by
  induction ts generalizing i with
  | nil => simp [listLeaves] at hi
  | cons t ts ih =>
    by_cases h : i < t.1
    · exact ⟨[], t, ts, rfl, by simp [listLeaves], by simpa [listLeaves] using h⟩
    · have ht : i - t.1 < listLeaves ts := by rw [listLeaves_cons] at hi; omega
      obtain ⟨before, child, after, hts, hlo, hhi⟩ := ih (i - t.1) ht
      refine ⟨t :: before, child, after, by rw [hts]; rfl, ?_, ?_⟩
      · rw [listLeaves_cons]; omega
      · rw [listLeaves_cons]; omega

private theorem pointed_split_unique (a b : List PackedTree) (p q : PackedTree)
    (A B : List PackedTree) (i : ℕ)
    (he : a ++ p :: A = b ++ q :: B)
    (ha : listLeaves a ≤ i) (ha' : i < listLeaves a + p.1)
    (hb : listLeaves b ≤ i) (hb' : i < listLeaves b + q.1) :
    a = b ∧ p = q ∧ A = B := by
  induction a generalizing b i with
  | nil =>
    cases b with
    | nil =>
      have h := List.cons.inj he
      exact ⟨rfl, h.1, h.2⟩
    | cons t b =>
      have ht : p = t := (List.cons.inj he).1
      rw [listLeaves_nil, zero_add, ht] at ha'
      rw [listLeaves_cons] at hb
      omega
  | cons t a ih =>
    cases b with
    | nil =>
      have ht : t = q := (List.cons.inj he).1
      rw [listLeaves_nil, zero_add, ← ht] at hb'
      rw [listLeaves_cons] at ha
      omega
    | cons u b =>
      obtain ⟨he₁, he₂⟩ := List.cons.inj he
      subst u
      simp only [listLeaves_cons] at ha ha' hb hb'
      obtain ⟨e₁, e₂, e₃⟩ := ih b (i - t.1) he₂
        (by omega) (by omega) (by omega) (by omega)
      exact ⟨congrArg (t :: ·) e₁, e₂, e₃⟩

/-- A fitting tree together with the position of a marked permutation point. -/
abbrev PointedFittingTree (s : Bool) :=
  {p : FittingTree s × ℕ // p.2 < p.1.1.1}

private def fittingLeaf (s : Bool) : FittingTree s :=
  ⟨⟨1, .leaf⟩, trivial, Or.inr rfl⟩

private theorem fittingTree_eq_leaf_of_none {s : Bool} (t : FittingTree s)
    (h : rootKind t.1.2 = none) : t = fittingLeaf s := by
  obtain ⟨⟨n, t⟩, ht⟩ := t
  cases t with
  | leaf => rfl
  | direct _ _ => cases h
  | skew _ _ => cases h

private theorem fittingTree_child_iff (s : Bool) (t : PackedTree) :
    Fits (!s) t ↔ t.2.leftIndecomposable ∧ rootKind t.2 ≠ some s := by
  cases s <;> cases h : rootKind t.2 <;> simp [Fits, h]

private theorem rootRecord_ext_sides {s : Bool} {a b : RootRecord s}
    (h : a.before = b.before) (h' : a.after = b.after) : a = b := by
  cases a
  cases b
  simp_all

private theorem rootRecord_sideSize_pos {s : Bool} (r : RootRecord s) :
    0 < r.sideSize := by
  have hp (xs : List PackedTree) (h : xs ≠ []) : 0 < listLeaves xs := by
    cases xs with
    | nil => contradiction
    | cons t ts =>
      rw [listLeaves_cons]
      exact (t.2.size_pos).trans_le (Nat.le_add_right _ _)
  change 0 < listLeaves r.before + listLeaves r.after
  rcases r.hasSide with h | h
  · have := hp _ h
    omega
  · have := hp _ h
    omega

private def SpineRecord.markIndex : {s : Bool} → SpineRecord s → ℕ
  | _, .stop _ => 0
  | _, .step r tail => listLeaves r.before + tail.markIndex

private theorem SpineRecord.markIndex_le_sideSize {s : Bool} (r : SpineRecord s) :
    r.markIndex ≤ r.sideSize := by
  induction r with
  | stop => exact le_rfl
  | step root tail ih =>
    change listLeaves root.before + tail.markIndex ≤
      listLeaves root.before + listLeaves root.after + tail.sideSize
    omega

private def SpineRecord.markedTree {s : Bool} (r : SpineRecord s) : FittingTree s :=
  r.fill (fittingLeaf r.bottomSign)

private theorem SpineRecord.markedTree_size {s : Bool} (r : SpineRecord s) :
    r.markedTree.1.1 = 1 + r.sideSize :=
  r.fill_size (fittingLeaf r.bottomSign)

private theorem SpineRecord.markIndex_lt_markedTree {s : Bool} (r : SpineRecord s) :
    r.markIndex < r.markedTree.1.1 := by
  rw [r.markedTree_size]
  have := r.markIndex_le_sideSize
  omega

private def SpineRecord.pointed {s : Bool} (r : SpineRecord s) : PointedFittingTree s :=
  ⟨(r.markedTree, r.markIndex), r.markIndex_lt_markedTree⟩

private theorem SpineRecord.pointed_injective (s : Bool) :
    Function.Injective (SpineRecord.pointed (s := s)) := by
  intro a
  induction a with
  | stop s =>
    intro b h
    cases b with
    | stop => rfl
    | step root tail =>
      have he := congrArg (fun p : PointedFittingTree s => p.1.1.1.1) h
      have hp := rootRecord_sideSize_pos root
      change (SpineRecord.stop s).markedTree.1.1 = (SpineRecord.step root tail).markedTree.1.1 at he
      rw [SpineRecord.markedTree_size, SpineRecord.markedTree_size] at he
      change 1 = 1 + (root.sideSize + tail.sideSize) at he
      omega
  | @step s root tail ih =>
    intro b h
    cases b with
    | stop =>
      have he := congrArg (fun p : PointedFittingTree s => p.1.1.1.1) h
      have hp := rootRecord_sideSize_pos root
      change (SpineRecord.step root tail).markedTree.1.1 = (SpineRecord.stop s).markedTree.1.1 at he
      rw [SpineRecord.markedTree_size, SpineRecord.markedTree_size] at he
      change 1 + (root.sideSize + tail.sideSize) = 1 at he
      omega
    | step root' tail' =>
      have ht := congrArg (fun p : PointedFittingTree s => p.1.1.1) h
      have hi := congrArg (fun p : PointedFittingTree s => p.1.2) h
      change listLeaves root.before + tail.markIndex = listLeaves root'.before + tail'.markIndex at hi
      have ht' :
          root.fill tail.markedTree.1 ((fittingTree_child_iff s _).1 tail.markedTree.2) =
            root'.fill tail'.markedTree.1 ((fittingTree_child_iff s _).1 tail'.markedTree.2) :=
        Subtype.ext ht
      have he := congrArg (fun t : CanonicalRoot s => childrenFor s t.1.2) ht'
      simp only [RootRecord.fill_children] at he
      have h₀ := tail.markIndex_lt_markedTree
      have h₁ := tail'.markIndex_lt_markedTree
      obtain ⟨hb, hc, ha⟩ := pointed_split_unique root.before root'.before
        tail.markedTree.1 tail'.markedTree.1 root.after root'.after
        (listLeaves root.before + tail.markIndex) he (by omega) (by omega) (by omega) (by omega)
      have hr := rootRecord_ext_sides hb ha
      subst root'
      have hmark : tail.markIndex = tail'.markIndex := by omega
      have hd : tail = tail' := ih (Subtype.ext (Prod.ext (Subtype.ext hc) hmark))
      subst tail'
      rfl

private theorem SpineRecord.pointed_surjective (s : Bool) :
    Function.Surjective (SpineRecord.pointed (s := s)) := by
  suffices hs : ∀ n, ∀ s : Bool, ∀ t : FittingTree s, t.1.1 = n → ∀ i, i < n →
      ∃ r : SpineRecord s, r.markedTree = t ∧ r.markIndex = i by
    rintro ⟨⟨t, i⟩, hi⟩
    obtain ⟨r, ht, hi'⟩ := hs t.1.1 s t rfl i hi
    exact ⟨r, Subtype.ext (Prod.ext ht hi')⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t ht i hi
    by_cases hz : rootKind t.1.2 = none
    · have he := fittingTree_eq_leaf_of_none t hz
      subst t
      change 1 = n at ht
      subst n
      exact ⟨.stop s, rfl, by change 0 = i; omega⟩
    · let tRoot : CanonicalRoot s := ⟨t.1, t.2.1, t.2.2.resolve_right hz⟩
      let node := nodeEquiv s tRoot
      have hsize : listLeaves node.children = n := (nodeEquiv_size s tRoot).trans ht
      obtain ⟨before, child, after, hsplit, hi₀, hi₁⟩ :=
        pointed_split_exists node.children i (hsize ▸ hi)
      have hc : child ∈ node.children := by rw [hsplit]; simp
      have hcfit : Fits (!s) child := (fittingTree_child_iff s child).2 (node.alternating child hc)
      have hcsize : child.1 < n := (node.child_size_lt child hc).trans_le (le_of_eq hsize)
      let u : FittingTree (!s) := ⟨child, hcfit⟩
      have hSide : before ≠ [] ∨ after ≠ [] := by
        by_contra! hzero
        have harity := node.arity
        rw [hsplit, hzero.1, hzero.2] at harity
        simp at harity
      let r : RootRecord s :=
        ⟨before, after, hSide, fun a ha => node.alternating a (by
          rw [hsplit, List.mem_append, List.mem_cons]
          rcases List.mem_append.mp ha with hb | ht
          · exact Or.inl hb
          · exact Or.inr (Or.inr ht))⟩
      obtain ⟨v, hv, hi'⟩ := ih child.1 hcsize (!s) u rfl (i - listLeaves before) (by omega)
      refine ⟨.step r v, ?_, ?_⟩
      · have he : r.fillNode child (node.alternating child hc) = node := NodeData.ext hsplit.symm
        apply Subtype.ext
        change (r.fill v.markedTree.1 ((fittingTree_child_iff s _).1 v.markedTree.2)).1 = t.1
        rw [hv]
        change ((nodeEquiv s).symm (r.fillNode child (node.alternating child hc))).1 = t.1
        rw [he, Equiv.symm_apply_apply]
      · change listLeaves before + v.markIndex = i
        rw [hi']
        omega

/-- Every marked point corresponds to a unique finite alternating spine. -/
def pointedFittingTreeEquiv (s : Bool) : SpineRecord s ≃ PointedFittingTree s :=
  Equiv.ofBijective _ ⟨SpineRecord.pointed_injective s, SpineRecord.pointed_surjective s⟩

private def pointOffset (t : PackedTree) (i : ℕ) (hi : i < t.1) : ℤ :=
  (t.2.toPerm ⟨i, hi⟩ : ℤ) - i

/-- Displacement of the marked point in its actual permutation. -/
def PointedFittingTree.displacement {s : Bool} (p : PointedFittingTree s) : ℤ :=
  pointOffset p.1.1.1 p.1.2 p.2

private theorem pointOffset_glue_left (s : Bool) (a b : PackedTree) (i : ℕ)
    (hi : i < a.1) (h : i < (glue s a b).1) :
    pointOffset (glue s a b) i h =
      pointOffset a i hi + (if s then 0 else (b.1 : ℤ)) := by
  cases s with
  | false =>
    change ((skewSum a.2.toPerm b.2.toPerm) ((⟨i, hi⟩ : Fin a.1).castAdd b.1) : ℤ) - i =
      ((a.2.toPerm ⟨i, hi⟩ : Fin a.1) : ℤ) - i + b.1
    rw [skewSum_left_val, Nat.cast_add]
    ring
  | true =>
    change ((directSum a.2.toPerm b.2.toPerm) ((⟨i, hi⟩ : Fin a.1).castAdd b.1) : ℤ) - i =
      ((a.2.toPerm ⟨i, hi⟩ : Fin a.1) : ℤ) - i + 0
    rw [directSum_left, Fin.val_castAdd, add_zero]

private theorem pointOffset_glue_right (s : Bool) (a b : PackedTree) (i : ℕ)
    (hi : i < b.1) (h : a.1 + i < (glue s a b).1) :
    pointOffset (glue s a b) (a.1 + i) h =
      pointOffset b i hi - (if s then 0 else (a.1 : ℤ)) := by
  cases s with
  | false =>
    change ((skewSum a.2.toPerm b.2.toPerm) ((⟨i, hi⟩ : Fin b.1).natAdd a.1) : ℤ) -
      ((a.1 + i : ℕ) : ℤ) = ((b.2.toPerm ⟨i, hi⟩ : Fin b.1) : ℤ) - i - a.1
    rw [skewSum_right_val, Nat.cast_add]
    ring
  | true =>
    change ((directSum a.2.toPerm b.2.toPerm) ((⟨i, hi⟩ : Fin b.1).natAdd a.1) : ℤ) -
      ((a.1 + i : ℕ) : ℤ) = ((b.2.toPerm ⟨i, hi⟩ : Fin b.1) : ℤ) - i - 0
    rw [directSum_right, Fin.val_natAdd, Nat.cast_add, Nat.cast_add]
    ring

private theorem fuseRight_pointOffset (s : Bool) (before : List PackedTree)
    (child : PackedTree) (after : List PackedTree) {t : PackedTree}
    (hAlt : ∀ a ∈ before ++ child :: after, a.2.leftIndecomposable ∧ rootKind a.2 ≠ some s)
    (hf : fuseRight s (before ++ child :: after) = some t) (i : ℕ)
    (hi : i < child.1) (hj : listLeaves before + i < t.1) :
    pointOffset t (listLeaves before + i) hj =
      pointOffset child i hi +
        (if s then 0 else (listLeaves after : ℤ) - listLeaves before) := by
  induction before generalizing t with
  | nil =>
    cases after with
    | nil =>
      simp only [List.nil_append, fuseRight, Option.elim_none, Option.some.injEq] at hf
      subst t
      simp [listLeaves]
    | cons a after =>
      obtain ⟨u, hu⟩ : ∃ u, fuseRight s (a :: after) = some u := by
        simp [fuseRight]
      have huSize : u.1 = listLeaves (a :: after) := (fuseRight_properties s _
        (fun b hb => hAlt b (List.mem_cons_of_mem _ hb)) hu).2.1
      change some ((fuseRight s (a :: after)).elim child (glue s child)) = some t at hf
      rw [hu, Option.elim_some, Option.some.injEq] at hf
      subst t
      simp only [listLeaves_nil, zero_add, Nat.cast_zero, sub_zero] at hj ⊢
      rw [pointOffset_glue_left s child u i hi hj, huSize]
  | cons a before ih =>
    obtain ⟨u, hu⟩ : ∃ u, fuseRight s (before ++ child :: after) = some u := by
      cases before <;> simp [fuseRight]
    have hAlt' (b : PackedTree) (hb : b ∈ before ++ child :: after) :
        b.2.leftIndecomposable ∧ rootKind b.2 ≠ some s :=
      hAlt b (List.mem_cons_of_mem _ hb)
    have huSize : u.1 = listLeaves (before ++ child :: after) :=
      (fuseRight_properties s _ hAlt' hu).2.1
    have huPos : listLeaves before + i < u.1 := by
      rw [huSize, listLeaves_append, listLeaves_cons]
      omega
    simp only [List.cons_append, fuseRight, hu, Option.elim_some, Option.some.injEq] at hf
    subst t
    simp only [listLeaves_cons, Nat.add_assoc] at hj ⊢
    rw [pointOffset_glue_right s a u (listLeaves before + i) huPos hj, ih hAlt' hu huPos]
    cases s <;> simp only [Bool.false_eq_true, if_true, if_false, Nat.cast_add] <;> ring

private theorem rootRecord_pointOffset {s : Bool} (r : RootRecord s) (child : PackedTree)
    (hfit : child.2.leftIndecomposable ∧ rootKind child.2 ≠ some s)
    (i : ℕ) (hi : i < child.1) (hj : listLeaves r.before + i < (r.fill child hfit).1.1) :
    pointOffset (r.fill child hfit).1 (listLeaves r.before + i) hj =
      pointOffset child i hi + (if s then 0 else (listLeaves r.after : ℤ) - listLeaves r.before) :=
  fuseRight_pointOffset s r.before child r.after (r.fillNode child hfit).alternating
    (fuse_ofNodeData s (r.fillNode child hfit)) i hi hj

private theorem childTarget_eq_sub_sideOffset {s : Bool} (r : RootRecord s) (x : ℤ) :
    r.childTarget x = x - (if s then 0 else (listLeaves r.after : ℤ) - listLeaves r.before) := by
  cases s with
  | false =>
    rw [r.skew_childTarget_eq_add_displacement]
    change x + ((listLeaves r.before : ℤ) - listLeaves r.after) =
      x - ((listLeaves r.after : ℤ) - listLeaves r.before)
    ring
  | true => simp [RootRecord.childTarget]

private theorem pointed_bottomTarget {s : Bool} (r : SpineRecord s) (x : ℤ) :
    r.bottomTarget x = x - r.pointed.displacement := by
  induction r generalizing x with
  | stop s =>
    change x = x - pointOffset (fittingLeaf s).1 0 (by change 0 < 1; decide)
    simp [fittingLeaf, pointOffset, SignedBinaryTree.toPerm]
  | @step s root tail ih =>
    have hfit := (fittingTree_child_iff s _).1 tail.markedTree.2
    have hIndex :
        listLeaves root.before + tail.markIndex < (root.fill tail.markedTree.1 hfit).1.1 :=
      SpineRecord.markIndex_lt_markedTree (.step root tail)
    change tail.bottomTarget (root.childTarget x) =
      x - pointOffset (root.fill tail.markedTree.1 hfit).1
        (listLeaves root.before + tail.markIndex) hIndex
    have he := rootRecord_pointOffset root _ hfit _ tail.markIndex_lt_markedTree hIndex
    rw [ih, childTarget_eq_sub_sideOffset, he]
    change _ - pointOffset tail.markedTree.1 tail.markIndex _ = _
    ring

theorem pointedFittingTreeEquiv_bottomTarget {s : Bool} (r : SpineRecord s) (x : ℤ) :
    r.bottomTarget x = x - (pointedFittingTreeEquiv s r).displacement :=
  pointed_bottomTarget r x

theorem pointedFittingTreeEquiv_size {s : Bool} (r : SpineRecord s) :
    (pointedFittingTreeEquiv s r).1.1.1.1 = 1 + r.sideSize := r.markedTree_size

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.pointedFittingTreeEquiv
#print axioms SeparableSource.SchroederChildren.pointedFittingTreeEquiv_bottomTarget
