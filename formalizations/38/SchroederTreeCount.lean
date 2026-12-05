import SchroederChildren

/-!
# Cardinalities of the concrete Schröder classes

The least-cut expression splits at its first child, leaving an arbitrary
canonical tail. The opposite root class supplies the first child. At positive
sizes, this identifies the unrestricted and one-sign counts with Mathlib's
large and small Schröder numbers, respectively.

The [Davis–Astra unsigned enumeration](https://itsdavis.com/solved-conjectures/results/separable-derangements-limit/formalization/)
proves the small Schröder count for ordered trees. The [CKZ upstream cardinality theorem](https://github.com/1337isnot1337/solved-conjectures/blob/f80374b50ee926c3324ab5b2e51ea6b87f142292/lean/Conjectures/CKZUpstream/D5/S1/Words/Patterns/Separable/ActualCardinality.lean)
checks the corresponding avoider counts by minimum cuts. Here the types are
the least-cut expressions and root classes of `SchroederChildren`.
-/

noncomputable section

namespace SeparableSource.SchroederChildren

open Finset

private abbrev AllTree := {t : PackedTree // t.2.leftIndecomposable}
private abbrev AllSize (n : ℕ) := {t : AllTree // t.1.1 = n}
private abbrev FitSize (s : Bool) (n : ℕ) := {t : FittingTree s // t.1.1 = n}

private theorem none_size {t : PackedTree} (h : rootKind t.2 = none) : t.1 = 1 := by
  obtain ⟨n, t⟩ := t
  cases t <;> simp_all [rootKind]

private theorem fit_root {s : Bool} {n : ℕ} (hn : 2 ≤ n) (t : FitSize s n) :
    rootKind t.1.1.2 = some s :=
  t.1.2.2.resolve_right fun h => by have := none_size h; have := t.2; omega

private theorem child_fits_iff (s : Bool) (t : PackedTree) :
    Fits (!s) t ↔ t.2.leftIndecomposable ∧ rootKind t.2 ≠ some s := by
  cases s <;> cases h : rootKind t.2 with
  | none => simp [Fits, h]
  | some b => cases b <;> simp [Fits, h]

private def rootParts (s : Bool) (t : CanonicalRoot s) : FittingTree (!s) × AllTree := by
  obtain ⟨⟨n, t⟩, h⟩ := t
  have ht := h.1
  have hs := h.2
  cases s with
  | false =>
    cases t with
    | leaf => cases hs
    | direct _ _ => cases hs
    | @skew m n a b =>
      exact ⟨⟨⟨m, a⟩, (child_fits_iff false _).2
        ⟨ht.2.1, fun h => ht.1 ((skewCut_iff_rootKind a).2 h)⟩⟩, ⟨⟨n, b⟩, ht.2.2⟩⟩
  | true =>
    cases t with
    | leaf => cases hs
    | @direct m n a b =>
      exact ⟨⟨⟨m, a⟩, (child_fits_iff true _).2
        ⟨ht.2.1, fun h => ht.1 ((directCut_iff_rootKind a).2 h)⟩⟩, ⟨⟨n, b⟩, ht.2.2⟩⟩
    | skew _ _ => cases hs

private def joinRoot (s : Bool) (p : FittingTree (!s) × AllTree) : CanonicalRoot s := by
  have h := (child_fits_iff s p.1.1).1 p.1.2
  refine ⟨glue s p.1.1 p.2.1, ?_, ?_⟩
  · cases s
    · exact ⟨fun hc => h.2 ((skewCut_iff_rootKind _).1 hc), h.1, p.2.2⟩
    · exact ⟨fun hc => h.2 ((directCut_iff_rootKind _).1 hc), h.1, p.2.2⟩
  · cases s <;> rfl

private def rootPartsEquiv (s : Bool) : CanonicalRoot s ≃ FittingTree (!s) × AllTree where
  toFun := rootParts s
  invFun := joinRoot s
  left_inv := by
    rintro ⟨⟨n, t⟩, ht, hs⟩
    cases s <;> cases t <;> first | rfl | cases hs
  right_inv := by
    rintro ⟨⟨⟨m, a⟩, ha⟩, ⟨⟨n, b⟩, hb⟩⟩
    cases s <;> rfl

private theorem joinRoot_size (s : Bool) (p : FittingTree (!s) × AllTree) :
    (joinRoot s p).1.1 = p.1.1.1 + p.2.1.1 := by
  cases s <;> rfl

private def fittingRootEquiv (s : Bool) {n : ℕ} (hn : 2 ≤ n) :
    FitSize s n ≃ {t : CanonicalRoot s // t.1.1 = n} where
  toFun t := ⟨⟨t.1.1, t.1.2.1, fit_root hn t⟩, t.2⟩
  invFun t := ⟨⟨t.1.1, t.1.2.1, Or.inl t.1.2.2⟩, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pairSizesEquiv (s : Bool) (n : ℕ) :
    {p : FittingTree (!s) × AllTree // p.1.1.1 + p.2.1.1 = n + 2} ≃
      Σ k : Fin (n + 1), FitSize (!s) (k.val + 1) × AllSize (n + 1 - k.val) := by
  let e : {p : FittingTree (!s) × AllTree // p.1.1.1 + p.2.1.1 = n + 2} ≃
      Σ k : Fin (n + 1), {p : FittingTree (!s) × AllTree //
        p.1.1.1 = k.val + 1 ∧ p.2.1.1 = n + 1 - k.val} :=
    { toFun := fun p => by
        have ha := p.1.1.1.2.size_pos
        have hb := p.1.2.1.2.size_pos
        have h := p.2
        refine ⟨⟨p.1.1.1.1 - 1, by omega⟩, ⟨p.1, ?_, ?_⟩⟩ <;> dsimp <;> omega
      invFun := fun ⟨k, p⟩ => by
        have hk := k.isLt
        have ha := p.2.1
        have hb := p.2.2
        exact ⟨p.1, by omega⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := by
        rintro ⟨k, p⟩
        apply Sigma.subtype_ext
        · apply Fin.ext
          change p.1.1.1.1 - 1 = k.val
          have := p.2.1
          omega
        · rfl }
  exact e.trans (Equiv.sigmaCongrRight fun k =>
    Equiv.subtypeProdEquivProd
      (p := fun t : FittingTree (!s) => t.1.1 = k.val + 1)
      (q := fun t : AllTree => t.1.1 = n + 1 - k.val))

private def fitSplitEquiv (s : Bool) (n : ℕ) : FitSize s (n + 2) ≃
    Σ k : Fin (n + 1), FitSize (!s) (k.val + 1) × AllSize (n + 1 - k.val) :=
  (fittingRootEquiv s (by omega)).trans
    ((Equiv.subtypeEquiv (rootPartsEquiv s) (fun t => by
      have h := congrArg (fun u : CanonicalRoot s => u.1.1)
        ((rootPartsEquiv s).symm_apply_apply t)
      change (joinRoot s (rootParts s t)).1.1 = t.1.1 at h
      rw [joinRoot_size] at h
      change t.1.1 = n + 2 ↔ (rootParts s t).1.1.1 + (rootParts s t).2.1.1 = n + 2
      rw [h])).trans (pairSizesEquiv s n))

private def allSizedEquiv (n : ℕ) : AllSize n ≃
    {t : SignedBinaryTree n // t.leftIndecomposable} where
  toFun t := by
    obtain ⟨⟨⟨m, t⟩, ht⟩, h⟩ := t
    change m = n at h
    subst m
    exact ⟨t, ht⟩
  invFun t := ⟨⟨⟨n, t.1⟩, t.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨m, t⟩, ht⟩, h⟩
    change m = n at h
    subst m
    rfl
  right_inv _ := rfl

private instance (n : ℕ) : Finite (AllSize n) := by
  by_cases hn : 0 < n
  · exact Finite.of_injective _ ((allSizedEquiv n).trans (leastCutEquiv hn)).injective
  · let _ : IsEmpty (AllSize n) := ⟨fun t => hn (t.2 ▸ t.1.1.2.size_pos)⟩
    infer_instance

private instance (s : Bool) (n : ℕ) : Finite (FitSize s n) :=
  Finite.of_injective (fun t : FitSize s n => (⟨⟨t.1.1, t.1.2.1⟩, t.2⟩ : AllSize n))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : AllSize n => t.1.1) h)))

private def allSplitEquiv (n : ℕ) (hn : 2 ≤ n) : AllSize n ≃ FitSize true n ⊕ FitSize false n := by
  classical
  have opposite (t : AllSize n) (h : rootKind t.1.1.2 ≠ some true) :
      rootKind t.1.1.2 = some false := by
    cases e : rootKind t.1.1.2 with
    | none => have := none_size e; have := t.2; omega
    | some b => cases b <;> simp_all
  refine ⟨fun t => if h : rootKind t.1.1.2 = some true then
      .inl ⟨⟨t.1.1, t.1.2, Or.inl h⟩, t.2⟩ else
      .inr ⟨⟨t.1.1, t.1.2, Or.inl (opposite t h)⟩, t.2⟩,
    (fun | .inl t => ⟨⟨t.1.1, t.1.2.1⟩, t.2⟩ | .inr t => ⟨⟨t.1.1, t.1.2.1⟩, t.2⟩), ?_, ?_⟩
  · intro t
    dsimp
    by_cases h : rootKind t.1.1.2 = some true <;> simp only [h, dite_true, dite_false]
  · rintro (t | t)
    · have h := fit_root hn t
      simp only [h, dite_true]
    · have h := fit_root hn t
      have h' : rootKind t.1.1.2 ≠ some true := by rw [h]; decide
      simp only [h', dite_false]

private theorem all_card_eq (n : ℕ) (hn : 0 < n) : Nat.card (AllSize n) = sepCount n :=
  (Nat.card_congr (allSizedEquiv n)).trans (card_least_cut_expressions hn)

private theorem fit_sign_card (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (FitSize true n) = Nat.card (FitSize false n) := by
  rw [Nat.card_congr (fittingPermEquiv hn true), Nat.card_congr (fittingPermEquiv hn false)]
  exact card_root_sign_eq n

private theorem all_card_twice (s : Bool) (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (AllSize n) = 2 * Nat.card (FitSize s n) := by
  rw [Nat.card_congr (allSplitEquiv n hn), Nat.card_sum]
  have h := fit_sign_card n hn
  cases s <;> omega

private theorem fit_card_succ (s : Bool) (n : ℕ) :
    Nat.card (FitSize s (n + 2)) = ∑ k : Fin (n + 1),
      Nat.card (FitSize (!s) (k.val + 1)) * Nat.card (AllSize (n + 1 - k.val)) := by
  rw [Nat.card_congr (fitSplitEquiv s n), Nat.card_sigma]
  simp only [Nat.card_prod]

private theorem all_one (t : AllSize 1) : t = ⟨⟨⟨1, .leaf⟩, trivial⟩, rfl⟩ := by
  obtain ⟨⟨⟨n, t⟩, ht⟩, h⟩ := t
  change n = 1 at h
  cases t with
  | leaf => rfl
  | direct a b => have := a.size_pos; have := b.size_pos; omega
  | skew a b => have := a.size_pos; have := b.size_pos; omega

private theorem all_card_one : Nat.card (AllSize 1) = 1 := by
  let _ : Subsingleton (AllSize 1) := ⟨fun a b => (all_one a).trans (all_one b).symm⟩
  exact Nat.card_of_subsingleton ⟨⟨⟨1, .leaf⟩, trivial⟩, rfl⟩

private theorem fit_card_one (s : Bool) : Nat.card (FitSize s 1) = 1 := by
  have h₀ (t : FitSize s 1) : t = ⟨⟨⟨1, .leaf⟩, trivial, Or.inr rfl⟩, rfl⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun u : AllSize 1 => u.1.1) (all_one ⟨⟨t.1.1, t.1.2.1⟩, t.2⟩)
  let _ : Subsingleton (FitSize s 1) := ⟨fun a b => (h₀ a).trans (h₀ b).symm⟩
  exact Nat.card_of_subsingleton ⟨⟨⟨1, .leaf⟩, trivial, Or.inr rfl⟩, rfl⟩

private theorem all_card_succ (n : ℕ) : Nat.card (AllSize (n + 2)) =
    Nat.card (AllSize (n + 1)) + ∑ k : Fin (n + 1),
      Nat.card (AllSize (k.val + 1)) * Nat.card (AllSize (n + 1 - k.val)) := by
  rw [all_card_twice false (n + 2) (by omega), fit_card_succ, Finset.mul_sum]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, Nat.sub_zero, fit_card_one, all_card_one, one_mul]
  rw [show (∑ k : Fin n, 2 * (Nat.card (FitSize (!false) (k.succ.val + 1)) *
      Nat.card (AllSize (n + 1 - k.succ.val)))) =
      ∑ k : Fin n, Nat.card (AllSize (k.succ.val + 1)) *
        Nat.card (AllSize (n + 1 - k.succ.val)) from by
    apply Finset.sum_congr rfl
    intro k _
    rw [← Nat.mul_assoc, ← all_card_twice (!false) _ (by simp)]]
  omega

private theorem all_card_large (n : ℕ) : Nat.card (AllSize (n + 1)) = Nat.largeSchroder n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using all_card_one
    | succ n =>
      rw [all_card_succ, Nat.largeSchroder, ih n (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have hk := k.isLt
      have h : n + 1 - k.val = (n - k.val) + 1 := by omega
      rw [h, ih k.val (by omega), ih (n - k.val) (by omega)]

/-- Every nonempty separable permutation class has the large Schröder count. -/
theorem sepCount_eq_largeSchroder {n : ℕ} (hn : 0 < n) :
    sepCount n = Nat.largeSchroder (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← all_card_eq _ hn]
  simpa only [Nat.succ_sub_one] using all_card_large k

/-- The allowed-root class, with the single leaf included, has the small
Schröder count at every positive size. -/
theorem card_fittingTrees_eq_smallSchroder (s : Bool) {n : ℕ} (hn : 0 < n) :
    Nat.card {t : FittingTree s // t.1.1 = n} = Nat.smallSchroder n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_cases hk : k = 0
  · subst k
    simpa only [Nat.zero_add, Nat.smallSchroder_one] using fit_card_one s
  have h := all_card_twice s (k + 1) (by omega)
  rw [all_card_large, ← Nat.two_mul_smallSchroder_succ hk] at h
  exact Nat.mul_left_cancel (by decide : 0 < 2) h.symm

/-- Each fixed root sign gives the small Schröder count for the actual
permutations at sizes at least two. -/
theorem card_signed_permutations_eq_smallSchroder (s : Bool) {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {p : Equiv.Perm (Fin n) // Separable p ∧ signCut s p} = Nat.smallSchroder n :=
  (Nat.card_congr (fittingPermEquiv hn s)).symm.trans
    (card_fittingTrees_eq_smallSchroder s (by omega))

theorem card_canonicalRoots_eq_smallSchroder (s : Bool) {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {t : CanonicalRoot s // t.1.1 = n} = Nat.smallSchroder n :=
  (Nat.card_congr (fittingRootEquiv s hn)).symm.trans
    (card_fittingTrees_eq_smallSchroder s (by omega))

theorem sepCount_eq_twice_smallSchroder {n : ℕ} (hn : 2 ≤ n) :
    sepCount n = 2 * Nat.smallSchroder n := by
  rw [← all_card_eq _ (by omega), all_card_twice true _ hn]
  rw [card_fittingTrees_eq_smallSchroder true (by omega)]

theorem card_canonicalTrees_eq_twice_smallSchroder {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {t : SignedBinaryTree n // t.leftIndecomposable} = 2 * Nat.smallSchroder n :=
  (card_least_cut_expressions (by omega)).trans (sepCount_eq_twice_smallSchroder hn)

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.card_fittingTrees_eq_smallSchroder
#print axioms SeparableSource.SchroederChildren.card_signed_permutations_eq_smallSchroder
#print axioms SeparableSource.SchroederChildren.card_canonicalRoots_eq_smallSchroder
#print axioms SeparableSource.SchroederChildren.sepCount_eq_largeSchroder
#print axioms SeparableSource.SchroederChildren.sepCount_eq_twice_smallSchroder
#print axioms SeparableSource.SchroederChildren.card_canonicalTrees_eq_twice_smallSchroder
