import SchroederCowanBarrier

/-! A direct root has a positive probability of a side hit at every integer
target. This supplies the strict gap needed to pad the finite exceptional
part of an exterior superharmonic inequality. -/

noncomputable section
open scoped Classical ENNReal Topology BigOperators
open Filter

namespace SeparableSource.SchroederChildren

private theorem leaf_hits_zero : ¬ miss SignedBinaryTree.leaf.toPerm 0 := by
  intro hm
  exact hm (0 : Fin 1) (by simp [SignedBinaryTree.toPerm])

private theorem true_fittingTree_exists {n : ℕ} (hn : 0 < n) :
    Nonempty {t : FittingTree true // t.1.1 = n} := by
  by_cases hn2 : 2 ≤ n
  · apply (Nat.card_pos_iff.mp ?_).1
    rw [card_fittingTrees_eq_smallSchroder true hn]
    have hp := SeparableSize.sizeWeight_pos hn2
    unfold SeparableSize.sizeWeight at hp
    have hc : (0 : ℝ) < Nat.smallSchroder n :=
      pos_of_mul_pos_left hp (pow_nonneg SeparableSize.radius_bounds.1.le _)
    exact_mod_cast hc
  · have e : n = 1 := by omega
    subst n
    exact ⟨⟨⟨⟨1, .leaf⟩, by simp [Fits, SignedBinaryTree.leftIndecomposable, rootKind]⟩, rfl⟩⟩

private theorem side_tree_hit (d : ℤ) : ∃ t : PackedTree,
    t.2.leftIndecomposable ∧ rootKind t.2 ≠ some true ∧ ¬ miss t.2.toPerm d := by
  by_cases hz : d = 0
  · subst d
    exact ⟨⟨1, .leaf⟩, trivial, by simp [rootKind], leaf_hits_zero⟩
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hz
  obtain ⟨⟨⟨⟨n, tree⟩, hf⟩, he⟩⟩ := true_fittingTree_exists hpos
  change n = d.natAbs at he
  subst n
  have ht := ((show Fits true ⟨d.natAbs, tree⟩ from hf).1)
  have hl : ¬ SkewCut SignedBinaryTree.leaf.toPerm := by
    simp [skewCut_iff_rootKind, rootKind]
  have htree : ¬ SkewCut tree.toPerm := by
    rw [skewCut_iff_rootKind]
    rcases (show Fits true ⟨d.natAbs, tree⟩ from hf).2 with h | h <;> simp [h]
  by_cases hd : 0 ≤ d
  · refine ⟨⟨_, .skew .leaf tree⟩, ⟨hl, trivial, ht⟩, by simp [rootKind], ?_⟩
    intro hm
    have hm' := (miss_skewSum_iff SignedBinaryTree.leaf.toPerm tree.toPerm d).1 hm
    have hzero : d - (d.natAbs : ℤ) = 0 := by rw [Int.natCast_natAbs, abs_of_nonneg hd, sub_self]
    exact leaf_hits_zero (hzero ▸ hm'.1)
  · refine ⟨⟨_, .skew tree .leaf⟩, ⟨htree, ht, trivial⟩, by simp [rootKind], ?_⟩
    intro hm
    have hm' := (miss_skewSum_iff tree.toPerm SignedBinaryTree.leaf.toPerm d).1 hm
    have hzero : d + (d.natAbs : ℤ) = 0 := by
      rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hd), add_neg_cancel]
    exact leaf_hits_zero (hzero ▸ hm'.2)

theorem directFactor_lt_one (x : ℤ) : directFactor true x < 1 := by
  obtain ⟨t, ht, hsign, hhit⟩ := side_tree_hit x
  let r : RootRecord true :=
    { before := [t]
      after := []
      hasSide := Or.inl (by simp)
      alternating := by
        intro v hv
        have e : v = t := by simpa using hv
        subst v
        exact ⟨ht, hsign⟩ }
  let f (v : RootRecord true) := if true = true → v.directSideMiss x then
    criticalWeight v.sideSize else 0
  let g (v : RootRecord true) := criticalWeight v.sideSize
  have hg : HasSum g 1 := by
    have he : (∑' v, g v) = 1 := rootRecord_weight_normalized true
    rw [← he]
    exact ENNReal.summable.hasSum
  have hfg : ∀ v, f v ≤ g v := fun v => by unfold f g; split_ifs <;> simp
  have hfr : f r < g r := by
    have hr : ¬ r.directSideMiss x := by
      intro hm
      exact hhit (hm t (by simp [r]))
    have hR : 0 < ENNReal.ofReal criticalRadius := ENNReal.ofReal_pos.mpr SeparableSize.radius_bounds.1
    have hp : 0 < (ENNReal.ofReal criticalRadius) ^ r.sideSize :=
      pos_iff_ne_zero.mpr (pow_ne_zero _ hR.ne')
    simpa [f, g, hr, criticalWeight] using hp
  have hfinite := ne_top_of_le_ne_top ENNReal.one_ne_top (directFactor_le_one
    (rootRecord_weight_normalized true) true x)
  exact ENNReal.hasSum_lt hfg hfr hfinite ENNReal.summable.hasSum hg

private theorem skewAverage_add_const (w : ℤ → ℝ≥0∞) (c : ℝ≥0∞) (x : ℤ) :
    skewAverage (fun y => w y + c) x = skewAverage w x + c := by
  have hroot : (∑' r : RootRecord false, criticalWeight r.sideSize) = 1 :=
    rootRecord_weight_normalized false
  simp_rw [skewAverage, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, hroot, one_mul]

private theorem logWeight_zero_nonneg (β : ℝ) (x : ℤ) : 0 ≤ logWeight β 0 x := by
  unfold logWeight
  rw [add_zero]
  exact Real.rpow_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x.natAbs])) _

/-- A single nonnegative constant repairs the logarithmic barrier at every
point in a finite exceptional set. Outside the set the added constant is
superharmonic because the killed kernel has row mass at most one. -/
theorem pad_logBarrier_on_finite_core {β : ℝ} (hβ : 0 ≤ β) (core : Finset ℤ)
    (hExterior : ∀ x ∉ core,
      directFactor true x * skewAverage (logBarrier β 0) x ≤ logBarrier β 0 x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      directFactor true x * skewAverage (logBarrier β C) x ≤ logBarrier β C x := by
  let a (x : ℤ) := (directFactor true x).toReal
  let P (x : ℤ) := (skewAverage (logBarrier β 0) x).toReal
  let φ (x : ℤ) := logWeight β 0 x
  have haFin (x : ℤ) : directFactor true x ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (directFactor_lt_one x).le
  have ha (x : ℤ) : a x < 1 := by
    change (directFactor true x).toReal < 1
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (haFin x) ENNReal.one_ne_top).2 (directFactor_lt_one x)
  let cost (x : ℤ) := max 0 ((a x * P x - φ x) / (1 - a x))
  let C := ∑ x ∈ core, cost x
  have hCost (x : ℤ) : 0 ≤ cost x := le_max_left _ _
  have hC : 0 ≤ C := Finset.sum_nonneg fun x _ => hCost x
  have hShift : logBarrier β C = fun y => logBarrier β 0 y + ENNReal.ofReal C := by
    funext y
    change ENNReal.ofReal (logWeight β C y) = ENNReal.ofReal (logWeight β 0 y) + ENNReal.ofReal C
    rw [← ENNReal.ofReal_add (logWeight_zero_nonneg β y) hC]
    simp [logWeight]
  refine ⟨C, hC, fun x => ?_⟩
  have hgap : a x * P x - φ x ≤ C * (1 - a x) := by
    by_cases hx : x ∈ core
    · have hs : cost x ≤ C := Finset.single_le_sum (fun y _ => hCost y) hx
      exact (div_le_iff₀ (sub_pos.mpr (ha x))).1 ((le_max_right _ _).trans hs)
    · have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hExterior x hx)
      change (directFactor true x * skewAverage (logBarrier β 0) x).toReal ≤
        (ENNReal.ofReal (logWeight β 0 x)).toReal at he
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (logWeight_zero_nonneg β x)] at he
      exact (sub_nonpos.mpr he).trans (mul_nonneg hC (sub_nonneg.mpr (ha x).le))
  have hP := skew_logBarrier_moment_ne_top_at hβ (by norm_num : (0 : ℝ) ≤ 0) x
  have hPC := skew_logBarrier_moment_ne_top_at hβ hC x
  have hLeft : (skewAverage (logBarrier β C) x).toReal = P x + C := by
    rw [hShift, skewAverage_add_const, ENNReal.toReal_add hP ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hC]
  have hRight : (ENNReal.ofReal (logWeight β C x)).toReal = φ x + C := by
    change (logBarrier β C x).toReal = φ x + C
    rw [congrFun hShift x]
    change (ENNReal.ofReal (logWeight β 0 x) + ENNReal.ofReal C).toReal = φ x + C
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal (logWeight_zero_nonneg β x)]
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (haFin x) hPC) ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_mul, hLeft, hRight]
  change a x * (P x + C) ≤ φ x + C
  nlinarith only [hgap]

/-- Outside any finite core, a verified log-power superharmonic inequality
with exponent above one suffices to refute Cowan's two limits. -/
theorem excludes_cowan_of_exterior_logBarrier {β : ℝ} (hβ : 1 < β) (core : Finset ℤ)
    (hExterior : ∀ x ∉ core,
      directFactor true x * skewAverage (logBarrier β 0) x ≤ logBarrier β 0 x) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  obtain ⟨C, hC, hGlobal⟩ := pad_logBarrier_on_finite_core (by linarith) core hExterior
  exact excludes_cowan_of_actual_logBarrier hβ hC hGlobal

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.directFactor_lt_one
#print axioms SeparableSource.SchroederChildren.pad_logBarrier_on_finite_core
#print axioms SeparableSource.SchroederChildren.excludes_cowan_of_exterior_logBarrier
