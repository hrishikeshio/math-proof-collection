import SeparableSource

/-!
# Ordered children at a Schröder root

Author: Hrishikesh Huilgolkar.

The unique least-cut expression associates sums to the right. Its maximal
same-sign right branch is the ordered list of children of one alternating
Schröder node. This module makes that grouping and reconstruction explicit.
-/

namespace SeparableSource.SchroederChildren

abbrev PackedTree := Sigma SignedBinaryTree

def rootKind : {n : ℕ} → SignedBinaryTree n → Option Bool
  | _, .leaf => none
  | _, .direct _ _ => some true
  | _, .skew _ _ => some false

def glue (positive : Bool) (left right : PackedTree) : PackedTree :=
  if positive then ⟨_, .direct left.2 right.2⟩ else ⟨_, .skew left.2 right.2⟩

def childrenFor : Bool → {n : ℕ} → SignedBinaryTree n → List PackedTree
  | true, _, .direct a b => ⟨_, a⟩ :: childrenFor true b
  | false, _, .skew a b => ⟨_, a⟩ :: childrenFor false b
  | _, n, t => [⟨n, t⟩]

def fuseRight (positive : Bool) : List PackedTree → Option PackedTree
  | [] => none
  | a :: as => some ((fuseRight positive as).elim a (glue positive a))

theorem fuse_childrenFor {n : ℕ} (positive : Bool) (t : SignedBinaryTree n) :
    fuseRight positive (childrenFor positive t) = some ⟨n, t⟩ := by
  induction t <;> cases positive <;> simp [childrenFor, fuseRight, glue, *]

theorem childrenFor_size {n : ℕ} (positive : Bool) (t : SignedBinaryTree n) :
    ((childrenFor positive t).map Sigma.fst).sum = n := by
  induction t <;> cases positive <;> simp [childrenFor, *]

theorem childrenFor_length_pos {n : ℕ} (positive : Bool) (t : SignedBinaryTree n) :
    0 < (childrenFor positive t).length := by
  cases t <;> cases positive <;> simp [childrenFor]

theorem childrenFor_root_arity {n : ℕ} (positive : Bool) (t : SignedBinaryTree n)
    (h : rootKind t = some positive) : 2 ≤ (childrenFor positive t).length := by
  cases t with
  | leaf => cases h
  | direct a b =>
    cases positive with
    | false => cases h
    | true =>
      have hb := childrenFor_length_pos true b
      change 2 ≤ (childrenFor true b).length + 1
      omega
  | skew a b =>
    cases positive with
    | false =>
      have hb := childrenFor_length_pos false b
      change 2 ≤ (childrenFor false b).length + 1
      omega
    | true => cases h

private theorem direct_node_cut {m n : ℕ} (a : SignedBinaryTree m) (b : SignedBinaryTree n) :
    DirectCut (SignedBinaryTree.direct a b).toPerm := by
  have hm := a.size_pos
  have hn := b.size_pos
  have hv : ascendingAt a.toPerm m := fun _ j _ hj => False.elim ((not_le_of_gt j.isLt) hj)
  exact ⟨m, hm, by omega, (directSum_cut_in_left le_rfl a.toPerm b.toPerm).2 hv⟩

private theorem skew_node_cut {m n : ℕ} (a : SignedBinaryTree m) (b : SignedBinaryTree n) :
    SkewCut (SignedBinaryTree.skew a b).toPerm := by
  have hm := a.size_pos
  have hn := b.size_pos
  have hv : ascendingAt (complement a.toPerm) m := fun _ j _ hj =>
    False.elim ((not_le_of_gt j.isLt) hj)
  apply (directCut_complement _).1
  have hc := (directSum_cut_in_left le_rfl (complement a.toPerm) (complement b.toPerm)).2 hv
  change DirectCut (complement (skewSum a.toPerm b.toPerm))
  simpa only [skewSum, complement_complement] using
    (show DirectCut (directSum (complement a.toPerm) (complement b.toPerm)) from ⟨m, hm, by omega, hc⟩)

theorem directCut_iff_rootKind {n : ℕ} (t : SignedBinaryTree n) :
    DirectCut t.toPerm ↔ rootKind t = some true := by
  cases t with
  | leaf =>
    constructor
    · rintro ⟨k, hk₀, hk₁, _⟩
      omega
    · intro h
      cases h
  | direct a b => exact ⟨fun _ => rfl, fun _ => direct_node_cut a b⟩
  | skew a b => exact ⟨fun h => False.elim (cuts_disjoint _ h (skew_node_cut a b)), fun h => by cases h⟩

theorem skewCut_iff_rootKind {n : ℕ} (t : SignedBinaryTree n) :
    SkewCut t.toPerm ↔ rootKind t = some false := by
  cases t with
  | leaf =>
    constructor
    · rintro ⟨k, hk₀, hk₁, _⟩
      omega
    · intro h
      cases h
  | direct a b => exact ⟨fun h => False.elim (cuts_disjoint _ (direct_node_cut a b) h), fun h => by cases h⟩
  | skew a b => exact ⟨fun _ => rfl, fun _ => skew_node_cut a b⟩

theorem childrenFor_alternate {n : ℕ} (positive : Bool) (t : SignedBinaryTree n)
    (ht : t.leftIndecomposable) (a : PackedTree) (ha : a ∈ childrenFor positive t) :
    a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive := by
  induction t generalizing positive with
  | leaf =>
    cases positive <;> simp only [childrenFor, List.mem_singleton] at ha <;>
      subst a <;> exact ⟨ht, by decide⟩
  | direct l r _ ihr =>
    cases positive with
    | false =>
      simp only [childrenFor, List.mem_singleton] at ha
      subst a
      exact ⟨ht, fun e => by cases e⟩
    | true =>
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨ht.2.1, fun e => ht.1 ((directCut_iff_rootKind _).2 e)⟩
      · exact ihr true ht.2.2 h
  | skew l r _ ihr =>
    cases positive with
    | false =>
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨ht.2.1, fun e => ht.1 ((skewCut_iff_rootKind _).2 e)⟩
      · exact ihr false ht.2.2 h
    | true =>
      simp only [childrenFor, List.mem_singleton] at ha
      subst a
      exact ⟨ht, fun e => by cases e⟩

private theorem childrenFor_singleton {n : ℕ} (positive : Bool) (t : SignedBinaryTree n)
    (ht : rootKind t ≠ some positive) : childrenFor positive t = [⟨n, t⟩] := by
  cases t <;> cases positive <;> simp [childrenFor, rootKind] at ht ⊢

private theorem none_iff_empty (positive : Bool) (ts : List PackedTree) :
    fuseRight positive ts = none ↔ ts = [] := by
  cases ts <;> simp [fuseRight]

private theorem glue_alternating (positive : Bool) (a b : PackedTree)
    (ha : a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive)
    (hb : b.2.leftIndecomposable) : (glue positive a b).2.leftIndecomposable := by
  cases positive
  · exact ⟨fun h => ha.2 ((skewCut_iff_rootKind _).1 h), ha.1, hb⟩
  · exact ⟨fun h => ha.2 ((directCut_iff_rootKind _).1 h), ha.1, hb⟩

private theorem glue_size (positive : Bool) (a b : PackedTree) :
    (glue positive a b).1 = a.1 + b.1 := by
  cases positive <;> rfl

private theorem childrenFor_glue (positive : Bool) (a b : PackedTree) :
    childrenFor positive (glue positive a b).2 = a :: childrenFor positive b.2 := by
  cases positive <;> rfl

theorem fuseRight_properties (positive : Bool) (ts : List PackedTree)
    (h : ∀ a ∈ ts, a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive)
    {t : PackedTree} (hf : fuseRight positive ts = some t) :
    t.2.leftIndecomposable ∧ t.1 = (ts.map Sigma.fst).sum ∧ childrenFor positive t.2 = ts := by
  induction ts generalizing t with
  | nil => simp [fuseRight] at hf
  | cons a as ih =>
    have ha := h a (by simp)
    have hs (b : PackedTree) (hb : b ∈ as) := h b (List.mem_cons_of_mem _ hb)
    cases he : fuseRight positive as with
    | none =>
      have empty := (none_iff_empty positive as).1 he
      subst as
      simp [fuseRight] at hf
      subst t
      exact ⟨ha.1, by simp, childrenFor_singleton positive a.2 ha.2⟩
    | some b =>
      obtain ⟨hb, hsize, hlist⟩ := ih hs he
      simp [fuseRight, he] at hf
      subst t
      refine ⟨glue_alternating positive a b ha hb, ?_, ?_⟩
      · rw [glue_size, hsize, List.map_cons, List.sum_cons]
      · rw [childrenFor_glue, hlist]

theorem fuseRight_root (positive : Bool) (ts : List PackedTree) (hlen : 2 ≤ ts.length)
    {t : PackedTree} (hf : fuseRight positive ts = some t) : rootKind t.2 = some positive := by
  cases ts with
  | nil => simp at hlen
  | cons a as =>
    cases he : fuseRight positive as with
    | none =>
      have empty := (none_iff_empty positive as).1 he
      subst as
      simp at hlen
    | some b =>
      simp [fuseRight, he] at hf
      subst t
      cases positive <;> rfl

@[ext] structure NodeData (positive : Bool) where
  children : List PackedTree
  arity : 2 ≤ children.length
  alternating : ∀ a ∈ children, a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive

abbrev CanonicalRoot (positive : Bool) :=
  {t : PackedTree // t.2.leftIndecomposable ∧ rootKind t.2 = some positive}

def toNodeData (positive : Bool) (t : CanonicalRoot positive) : NodeData positive where
  children := childrenFor positive t.1.2
  arity := childrenFor_root_arity positive t.1.2 t.2.2
  alternating := childrenFor_alternate positive t.1.2 t.2.1

private theorem fuseNode_exists (positive : Bool) (node : NodeData positive) :
    ∃ t, fuseRight positive node.children = some t := by
  cases hs : fuseRight positive node.children with
  | none =>
    have e := (none_iff_empty positive node.children).1 hs
    have ha := node.arity
    simp [e] at ha
  | some t => exact ⟨t, rfl⟩

noncomputable def ofNodeData (positive : Bool) (node : NodeData positive) : CanonicalRoot positive :=
  let t := Classical.choose (fuseNode_exists positive node)
  let h := Classical.choose_spec (fuseNode_exists positive node)
  ⟨t, (fuseRight_properties positive node.children node.alternating h).1,
    fuseRight_root positive node.children node.arity h⟩

theorem fuse_ofNodeData (positive : Bool) (node : NodeData positive) :
    fuseRight positive node.children = some (ofNodeData positive node).1 :=
  Classical.choose_spec (fuseNode_exists positive node)

/-- A canonical node of a given sign corresponds to an ordered list of
at least two canonical children with opposite signs at internal roots. -/
noncomputable def nodeEquiv (positive : Bool) : CanonicalRoot positive ≃ NodeData positive where
  toFun := toNodeData positive
  invFun := ofNodeData positive
  left_inv t := by
    apply Subtype.ext
    have h := fuse_ofNodeData positive (toNodeData positive t)
    change fuseRight positive (childrenFor positive t.1.2) = some _ at h
    rw [fuse_childrenFor] at h
    exact (Option.some.inj h).symm
  right_inv node := by
    apply NodeData.ext
    exact (fuseRight_properties positive node.children node.alternating
      (fuse_ofNodeData positive node)).2.2

theorem nodeEquiv_size (positive : Bool) (t : CanonicalRoot positive) :
    (((nodeEquiv positive t).children).map Sigma.fst).sum = t.1.1 :=
  childrenFor_size positive t.1.2

private theorem member_size_le (ts : List PackedTree) (a : PackedTree) (ha : a ∈ ts) :
    a.1 ≤ (ts.map Sigma.fst).sum := by
  induction ts with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h
      omega

theorem NodeData.child_size_lt {positive : Bool} (node : NodeData positive)
    (a : PackedTree) (ha : a ∈ node.children) : a.1 < (node.children.map Sigma.fst).sum := by
  have ha2 := node.arity
  cases h : node.children with
  | nil => simp [h] at ha2
  | cons b bs =>
    cases bs with
    | nil => simp [h] at ha2
    | cons c cs =>
      rw [List.map_cons, List.sum_cons]
      rw [h] at ha
      rcases List.mem_cons.mp ha with rfl | hr
      · rw [List.map_cons, List.sum_cons]
        have := c.2.size_pos
        omega
      · have := b.2.size_pos
        have := member_size_le (c :: cs) a hr
        omega

/-- The ordered side children and the position of the distinguished child
at one alternating Schröder node. -/
structure RootRecord (positive : Bool) where
  before : List PackedTree
  after : List PackedTree
  hasSide : before ≠ [] ∨ after ≠ []
  alternating : ∀ a ∈ before ++ after, a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive

def RootRecord.sideSize {positive : Bool} (record : RootRecord positive) : ℕ :=
  (record.before.map Sigma.fst).sum + (record.after.map Sigma.fst).sum

def RootRecord.fillNode {positive : Bool} (record : RootRecord positive) (t : PackedTree)
    (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) : NodeData positive where
  children := record.before ++ t :: record.after
  arity := by
    rw [List.length_append, List.length_cons]
    obtain h | h := record.hasSide
    · have hn := List.length_pos_iff.mpr h
      omega
    · have hn := List.length_pos_iff.mpr h
      omega
  alternating := by
    intro a ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with h | rfl | h
    · exact record.alternating a (List.mem_append_left _ h)
    · exact ht
    · exact record.alternating a (List.mem_append_right _ h)

noncomputable def RootRecord.fill {positive : Bool} (record : RootRecord positive) (t : PackedTree)
    (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) : CanonicalRoot positive :=
  (nodeEquiv positive).symm (record.fillNode t ht)

theorem RootRecord.fill_children {positive : Bool} (record : RootRecord positive) (t : PackedTree)
    (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) :
    childrenFor positive (record.fill t ht).1.2 = record.before ++ t :: record.after := by
  exact congrArg NodeData.children ((nodeEquiv positive).apply_symm_apply (record.fillNode t ht))

theorem RootRecord.fill_size {positive : Bool} (record : RootRecord positive) (t : PackedTree)
    (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) :
    (record.fill t ht).1.1 = t.1 + record.sideSize := by
  rw [← childrenFor_size positive (record.fill t ht).1.2, record.fill_children t ht, RootRecord.sideSize,
    List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

/-- If the remaining tree is larger than the total side size, it is
larger than each individual side child at the recorded root. -/
theorem RootRecord.side_child_smaller {positive : Bool} (record : RootRecord positive)
    {t : PackedTree} (hbig : record.sideSize < t.1) {a : PackedTree}
    (ha : a ∈ record.before ++ record.after) : a.1 < t.1 := by
  have hle := member_size_le (record.before ++ record.after) a ha
  rw [List.map_append, List.sum_append] at hle
  exact (show a.1 ≤ record.sideSize from hle).trans_lt hbig

theorem RootRecord.fill_injective {positive : Bool} (record : RootRecord positive)
    {a b : PackedTree} {ha : a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive}
    {hb : b.2.leftIndecomposable ∧ rootKind b.2 ≠ some positive}
    (h : record.fill a ha = record.fill b hb) : a = b := by
  have he := congrArg (fun t : CanonicalRoot positive => childrenFor positive t.1.2) h
  rw [record.fill_children a ha, record.fill_children b hb] at he
  exact (List.cons.inj (List.append_cancel_left he)).1

def Fits (positive : Bool) (t : PackedTree) : Prop :=
  t.2.leftIndecomposable ∧ (rootKind t.2 = some positive ∨ rootKind t.2 = none)

abbrev FittingTree (positive : Bool) := {t : PackedTree // Fits positive t}

private theorem Fits.as_child {positive : Bool} {t : PackedTree} (h : Fits (!positive) t) :
    t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive := by
  refine ⟨h.1, ?_⟩
  obtain e | e := h.2 <;> rw [e] <;> cases positive <;> decide

/-- A finite list of marked levels whose root signs alternate. -/
inductive SpineRecord : Bool → Type where
  | stop (positive : Bool) : SpineRecord positive
  | step {positive : Bool} : RootRecord positive → SpineRecord (!positive) → SpineRecord positive

def SpineRecord.bottomSign : {positive : Bool} → SpineRecord positive → Bool
  | _, .stop positive => positive
  | _, .step _ tail => tail.bottomSign

def SpineRecord.sideSize : {positive : Bool} → SpineRecord positive → ℕ
  | _, .stop _ => 0
  | _, .step root tail => root.sideSize + tail.sideSize

noncomputable def SpineRecord.fill : {positive : Bool} → (record : SpineRecord positive) →
    FittingTree record.bottomSign → FittingTree positive
  | _, .stop _, t => t
  | _, .step root tail, t =>
    let next := tail.fill t
    let filled := root.fill next.1 next.2.as_child
    ⟨filled.1, filled.2.1, Or.inl filled.2.2⟩

theorem SpineRecord.fill_size {positive : Bool} (record : SpineRecord positive)
    (t : FittingTree record.bottomSign) : (record.fill t).1.1 = t.1.1 + record.sideSize := by
  induction record with
  | stop p => simp [SpineRecord.fill, SpineRecord.sideSize]
  | step root tail ih =>
    change FittingTree tail.bottomSign at t
    change (root.fill (tail.fill t).1 (tail.fill t).2.as_child).1.1 = _
    rw [root.fill_size, ih t, SpineRecord.sideSize]
    omega

theorem SpineRecord.fill_injective {positive : Bool} (record : SpineRecord positive) :
    Function.Injective record.fill := by
  induction record with
  | stop p => exact fun _ _ h => h
  | step root tail ih =>
    intro a b h
    apply ih
    apply Subtype.ext
    apply root.fill_injective
    exact Subtype.ext (congrArg (fun t : FittingTree _ => t.val) h)

def SpineRecord.followsLargest : {positive : Bool} → (record : SpineRecord positive) →
    FittingTree record.bottomSign → Prop
  | _, .stop _, _ => True
  | _, .step root tail, t =>
    (∀ a ∈ root.before ++ root.after, a.1 < (tail.fill t).1.1) ∧ tail.followsLargest t

theorem SpineRecord.followsLargest_of_sideSize_lt {positive : Bool} (record : SpineRecord positive)
    (t : FittingTree record.bottomSign) (h : record.sideSize < t.1.1) : record.followsLargest t := by
  induction record with
  | stop p => trivial
  | step root tail ih =>
    change FittingTree tail.bottomSign at t
    change root.sideSize + tail.sideSize < t.1.1 at h
    change (∀ a ∈ root.before ++ root.after, a.1 < (tail.fill t).1.1) ∧ tail.followsLargest t
    refine ⟨fun a ha => root.side_child_smaller ?_ ha, ih t (by omega)⟩
    rw [tail.fill_size]
    omega

noncomputable def SpineRecord.fillAt {positive : Bool} (record : SpineRecord positive) (n : ℕ)
    (t : {u : FittingTree record.bottomSign // u.1.1 = n}) : FittingTree positive :=
  record.fill t.1

/-- A fixed marked record has precisely as many completions as its
terminal sign class at the prescribed remaining size. -/
theorem SpineRecord.completion_count {positive : Bool} (record : SpineRecord positive) (n : ℕ) :
    Nat.card (Set.range (record.fillAt n)) =
      Nat.card {u : FittingTree record.bottomSign // u.1.1 = n} := by
  have h : Function.Injective (record.fillAt n) := fun _ _ he =>
    Subtype.ext (record.fill_injective he)
  exact Nat.card_congr (Equiv.ofInjective (record.fillAt n) h).symm

private def fixedSizeEquiv (positive : Bool) (n : ℕ) :
    {u : FittingTree positive // u.1.1 = n} ≃
      {t : SignedBinaryTree n // Fits positive ⟨n, t⟩} where
  toFun u := by
    obtain ⟨⟨⟨k, t⟩, ht⟩, e⟩ := u
    change k = n at e
    subst k
    exact ⟨t, ht⟩
  invFun t := ⟨⟨⟨n, t.1⟩, t.2⟩, rfl⟩
  left_inv u := by
    obtain ⟨⟨⟨k, t⟩, ht⟩, e⟩ := u
    change k = n at e
    subst k
    rfl
  right_inv _ := rfl

def signCut {n : ℕ} (positive : Bool) (p : Equiv.Perm (Fin n)) : Prop :=
  if positive then DirectCut p else SkewCut p

private theorem fits_iff_signCut {n : ℕ} (hn : 2 ≤ n) (positive : Bool) (t : SignedBinaryTree n) :
    Fits positive ⟨n, t⟩ ↔ t.leftIndecomposable ∧ signCut positive t.toPerm := by
  have hnone : rootKind t ≠ none := by
    cases t with
    | leaf => omega
    | direct a b => exact fun h => by cases h
    | skew a b => exact fun h => by cases h
  cases positive <;> simp [Fits, signCut, hnone, directCut_iff_rootKind, skewCut_iff_rootKind]

noncomputable def fittingPermEquiv {n : ℕ} (hn : 2 ≤ n) (positive : Bool) :
    {u : FittingTree positive // u.1.1 = n} ≃
      {p : Equiv.Perm (Fin n) // Separable p ∧ signCut positive p} :=
  (fixedSizeEquiv positive n).trans (Equiv.ofBijective
    (fun t => ⟨t.1.toPerm, t.1.separable, ((fits_iff_signCut hn positive t.1).1 t.2).2⟩) (by
      constructor
      · intro t u hu
        apply Subtype.ext
        obtain ⟨p, hp, huq⟩ := (separable_iff_unique_least_cut_expression t.1.toPerm (by omega)).1 t.1.separable
        have he := congrArg (fun x : {p : Equiv.Perm (Fin n) // Separable p ∧ signCut positive p} => x.val) hu
        exact (huq t.1 ⟨rfl, t.2.1⟩).trans (huq u.1 ⟨he.symm, u.2.1⟩).symm
      · intro p
        obtain ⟨t, he, hI⟩ := (separable_iff_least_cut_expression p.1 (by omega)).1 p.2.1
        refine ⟨⟨t, (fits_iff_signCut hn positive t).2 ⟨hI, he.symm ▸ p.2.2⟩⟩, ?_⟩
        exact Subtype.ext he))

/-- The completions of a fixed marked spine record are counted by actual
permutations in the terminal sign class at the remaining size. -/
theorem SpineRecord.completion_count_perm {positive : Bool} (record : SpineRecord positive)
    {n : ℕ} (hn : 2 ≤ n) : Nat.card (Set.range (record.fillAt n)) =
      Nat.card {p : Equiv.Perm (Fin n) // Separable p ∧ signCut record.bottomSign p} :=
  (record.completion_count n).trans (Nat.card_congr (fittingPermEquiv hn record.bottomSign))

noncomputable def SpineRecord.completeSized {positive : Bool} (record : SpineRecord positive) (n : ℕ)
    (t : {u : FittingTree record.bottomSign // u.1.1 = n}) :
    {u : FittingTree positive // u.1.1 = n + record.sideSize} :=
  ⟨record.fillAt n t, (record.fill_size t.1).trans (congrArg (· + record.sideSize) t.2)⟩

noncomputable def SpineRecord.completePerm {positive : Bool} (record : SpineRecord positive)
    {n : ℕ} (hn : 2 ≤ n) (t : {u : FittingTree record.bottomSign // u.1.1 = n}) :
    {p : Equiv.Perm (Fin (n + record.sideSize)) // Separable p ∧ signCut positive p} :=
  fittingPermEquiv (by omega) positive (record.completeSized n t)

/-- For an actual uniform signed class, the set of permutations with a
given eligible record has the terminal class's cardinality. The condition
that the record traces unique largest children is proved separately by
`followsLargest_of_sideSize_lt`. -/
theorem SpineRecord.completed_permutation_count {positive : Bool} (record : SpineRecord positive)
    {n : ℕ} (hn : 2 ≤ n) : Nat.card (Set.range (record.completePerm hn)) =
      Nat.card {p : Equiv.Perm (Fin n) // Separable p ∧ signCut record.bottomSign p} := by
  have hinj : Function.Injective (record.completePerm hn) := by
    intro x y h
    have hc : record.completeSized n x = record.completeSized n y :=
      (fittingPermEquiv (by omega) positive).injective h
    exact Subtype.ext (record.fill_injective (congrArg Subtype.val hc))
  exact (Nat.card_congr (Equiv.ofInjective (record.completePerm hn) hinj).symm).trans
    (Nat.card_congr (fittingPermEquiv hn record.bottomSign))

/-- At an ascending node all children use the same target. At a descending
node a child uses the target less the right size plus the left size. -/
def missesChildren (positive : Bool) : ℕ → List PackedTree → ℤ → Prop
  | _, [], _ => True
  | left, a :: after, d =>
    miss a.2.toPerm (if positive then d else d - ((after.map Sigma.fst).sum : ℤ) + left) ∧
      missesChildren positive (left + a.1) after d

theorem fuseRight_miss_iff (positive : Bool) (ts : List PackedTree)
    (h : ∀ a ∈ ts, a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive)
    {t : PackedTree} (hf : fuseRight positive ts = some t) (left : ℕ) (d : ℤ) :
    miss t.2.toPerm (if positive then d else d + left) ↔ missesChildren positive left ts d := by
  induction ts generalizing t left with
  | nil => simp [fuseRight] at hf
  | cons a as ih =>
    have hs (b : PackedTree) (hb : b ∈ as) := h b (List.mem_cons_of_mem _ hb)
    cases he : fuseRight positive as with
    | none =>
      have empty := (none_iff_empty positive as).1 he
      subst as
      simp [fuseRight] at hf
      subst t
      simp [missesChildren]
    | some b =>
      have hsize := (fuseRight_properties positive as hs he).2.1
      simp [fuseRight, he] at hf
      subst t
      cases positive with
      | false =>
        change miss (skewSum a.2.toPerm b.2.toPerm) (d + left) ↔
          miss a.2.toPerm (d - ((as.map Sigma.fst).sum : ℤ) + left) ∧
            missesChildren false (left + a.1) as d
        rw [miss_skewSum_iff]
        have hhead : d + (left : ℤ) - b.1 = d - ((as.map Sigma.fst).sum : ℤ) + left := by
          rw [hsize]
          ring
        have htail : d + (left : ℤ) + a.1 = d + (↑(left + a.1) : ℤ) := by
          rw [Nat.cast_add, add_assoc]
        rw [hhead, htail]
        exact and_congr_right (fun _ => ih hs he (left + a.1))
      | true =>
        change miss (directSum a.2.toPerm b.2.toPerm) d ↔
          miss a.2.toPerm d ∧ missesChildren true (left + a.1) as d
        rw [miss_directSum_iff]
        exact and_congr_right (fun _ => ih hs he (left + a.1))

theorem RootRecord.fill_miss_iff {positive : Bool} (record : RootRecord positive) (t : PackedTree)
    (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) (d : ℤ) :
    miss (record.fill t ht).1.2.toPerm d ↔
      missesChildren positive 0 (record.before ++ t :: record.after) d := by
  have hf := fuse_ofNodeData positive (record.fillNode t ht)
  have ha := (record.fillNode t ht).alternating
  change miss (ofNodeData positive (record.fillNode t ht)).1.2.toPerm d ↔
    missesChildren positive 0 (record.fillNode t ht).children d
  simpa only [Nat.cast_zero, add_zero, ite_self] using fuseRight_miss_iff positive _ ha hf 0 d

theorem missesChildren_direct_iff (left : ℕ) (ts : List PackedTree) (d : ℤ) :
    missesChildren true left ts d ↔ ∀ a ∈ ts, miss a.2.toPerm d := by
  induction ts generalizing left with
  | nil => simp [missesChildren]
  | cons a as ih =>
    simp only [missesChildren, if_true, ih, List.mem_cons]
    constructor
    · rintro ⟨ha, hs⟩ b (rfl | hb)
      · exact ha
      · exact hs b hb
    · intro h
      exact ⟨h a (Or.inl rfl), fun b hb => h b (Or.inr hb)⟩

theorem missesChildren_at_mark (positive : Bool) (before after : List PackedTree) (t : PackedTree)
    (left : ℕ) (d : ℤ) (hs : missesChildren positive left (before ++ t :: after) d) :
    miss t.2.toPerm (if positive then d else
      d - ((after.map Sigma.fst).sum : ℤ) + (left + (before.map Sigma.fst).sum : ℕ)) := by
  induction before generalizing left with
  | nil => simpa only [List.nil_append, List.map_nil, List.sum_nil, add_zero] using hs.1
  | cons a as ih =>
    simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using ih (left + a.1) hs.2

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.fuse_childrenFor
#print axioms SeparableSource.SchroederChildren.childrenFor_size
#print axioms SeparableSource.SchroederChildren.childrenFor_root_arity
#print axioms SeparableSource.SchroederChildren.childrenFor_alternate
#print axioms SeparableSource.SchroederChildren.fuseRight_properties
#print axioms SeparableSource.SchroederChildren.nodeEquiv
#print axioms SeparableSource.SchroederChildren.nodeEquiv_size
#print axioms SeparableSource.SchroederChildren.NodeData.child_size_lt
#print axioms SeparableSource.SchroederChildren.RootRecord.fill_children
#print axioms SeparableSource.SchroederChildren.RootRecord.fill_size
#print axioms SeparableSource.SchroederChildren.RootRecord.side_child_smaller
#print axioms SeparableSource.SchroederChildren.SpineRecord.fill_size
#print axioms SeparableSource.SchroederChildren.SpineRecord.fill_injective
#print axioms SeparableSource.SchroederChildren.SpineRecord.followsLargest_of_sideSize_lt
#print axioms SeparableSource.SchroederChildren.SpineRecord.completion_count
#print axioms SeparableSource.SchroederChildren.SpineRecord.completion_count_perm
#print axioms SeparableSource.SchroederChildren.SpineRecord.completed_permutation_count
#print axioms SeparableSource.SchroederChildren.RootRecord.fill_miss_iff
#print axioms SeparableSource.SchroederChildren.missesChildren_direct_iff
#print axioms SeparableSource.SchroederChildren.missesChildren_at_mark
