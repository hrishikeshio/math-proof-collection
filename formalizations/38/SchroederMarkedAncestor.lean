import SchroederFirstMoment

/-!
# Summing local contributions at marked Schröder ancestors

The marked-child fibers enumerate an actual root together with a
distinguished child. Reindexing these fibers gives a weight-preserving
recursion for local tree contributions. Strict descent of the selected
child size justifies summing the recursion through every finite depth.
-/

noncomputable section
open scoped Classical ENNReal

namespace SeparableSource.SchroederChildren

/-- A local nonnegative contribution to a marked fitting tree. -/
abbrev PointToll := ∀ s : Bool, FittingTree s → ℤ → ℝ≥0∞

private theorem markedChild_fits (s : Bool) (t : FittingTree (!s)) :
    t.1.2.leftIndecomposable ∧ rootKind t.1.2 ≠ some s := by
  refine ⟨t.2.1, ?_⟩
  obtain e | e := t.2.2 <;> rw [e] <;> cases s <;> decide

/-- Graft a marked child into its actual root record. -/
def fillMarkedChild {s : Bool} (p : RootRecord s × FittingTree (!s)) : FittingTree s :=
  let u := p.1.fill p.2.1 (markedChild_fits s p.2)
  ⟨u.1, u.2.1, Or.inl u.2.2⟩

theorem fillMarkedChild_size {s : Bool} (p : RootRecord s × FittingTree (!s)) :
    (fillMarkedChild p).1.1 = p.2.1.1 + p.1.sideSize :=
  p.1.fill_size p.2.1 (markedChild_fits s p.2)

theorem fillMarkedChild_size_lt {s : Bool} (p : RootRecord s × FittingTree (!s)) :
    p.2.1.1 < (fillMarkedChild p).1.1 := by
  have h (ts : List PackedTree) (ht : ts ≠ []) : 0 < (ts.map Sigma.fst).sum := by
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [List.map_cons, List.sum_cons]
      exact t.2.size_pos.trans_le (Nat.le_add_right _ _)
  rw [fillMarkedChild_size]
  have hp := p.1.hasSide
  unfold RootRecord.sideSize
  rcases hp with hp | hp
  · have := h _ hp
    omega
  · have := h _ hp
    omega

/-- Sum over the ordered children of a fitting tree by the marked-root
grafts that reconstruct it. The leaf has no such graft. -/
def childToll (T : PointToll) : PointToll :=
  fun s t x => ∑' p : {p : RootRecord s × FittingTree (!s) // fillMarkedChild p = t},
    T (!s) p.1.2 (p.1.1.childTarget x)

/-- The total toll at the specified depth below the root. -/
def layerToll (T : PointToll) : ℕ → PointToll
  | 0 => T
  | h + 1 => childToll (layerToll T h)

/-- Expectation against the concrete finite-tree Boltzmann weights. -/
def meanToll (T : PointToll) (s : Bool) (x : ℤ) : ℝ≥0∞ :=
  ∑' t : FittingTree s, ENNReal.ofReal (boltzmannTreeWeight t) * T s t x

private theorem fillMarkedChild_weight {s : Bool} (p : RootRecord s × FittingTree (!s)) :
    ENNReal.ofReal (boltzmannTreeWeight (fillMarkedChild p)) =
      criticalWeight p.1.sideSize * ENNReal.ofReal (boltzmannTreeWeight p.2) := by
  let R := SchroederAtoms.radius
  have hR : 0 ≤ R := SeparableSize.radius_bounds.1.le
  have hw :
      boltzmannTreeWeight (fillMarkedChild p) = R ^ p.1.sideSize * boltzmannTreeWeight p.2 := by
    unfold boltzmannTreeWeight
    rw [fillMarkedChild_size, Nat.add_comm, pow_add, mul_div_assoc]
  rw [hw, ENNReal.ofReal_mul (pow_nonneg hR _), ENNReal.ofReal_pow hR]
  rfl

/-- The marked-child Boltzmann weight factors into the actual root-record
weight and the continuing child's Boltzmann weight. -/
theorem mean_childToll (T : PointToll) (s : Bool) (x : ℤ) :
    meanToll (childToll T) s x =
      ∑' r : RootRecord s, criticalWeight r.sideSize * meanToll T (!s) (r.childTarget x) := by
  let e := Equiv.sigmaFiberEquiv (fillMarkedChild (s := s))
  let g := fun p : RootRecord s × FittingTree (!s) =>
    ENNReal.ofReal (boltzmannTreeWeight (fillMarkedChild p)) * T (!s) p.2 (p.1.childTarget x)
  have he : meanToll (childToll T) s x = ∑' p, g p := by
    rw [← e.tsum_eq, ENNReal.tsum_sigma']
    unfold meanToll childToll
    simp_rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro t
    apply tsum_congr
    intro p
    change ENNReal.ofReal (boltzmannTreeWeight t) * T (!s) p.1.2 (p.1.1.childTarget x) =
      ENNReal.ofReal (boltzmannTreeWeight (fillMarkedChild p.1)) * T (!s) p.1.2 (p.1.1.childTarget x)
    rw [p.2]
  rw [he, ENNReal.tsum_prod']
  simp_rw [g, fillMarkedChild_weight, mul_assoc, ENNReal.tsum_mul_left, meanToll]

/-- The depth-layer contribution is the expected local contribution
evaluated at the end of an actual marked spine of that depth. -/
theorem mean_layerToll (T : PointToll) (h : ℕ) (s : Bool) (x : ℤ) :
    meanToll (layerToll T h) s x =
      ∑' r : Layer s h, criticalWeight r.1.sideSize * meanToll T r.1.bottomSign (r.1.bottomTarget x) := by
  induction h generalizing s x with
  | zero =>
    rw [tsum_eq_single (⟨.stop s, rfl⟩ : Layer s 0)]
    · simp [layerToll, criticalWeight, SpineRecord.sideSize, SpineRecord.bottomSign, SpineRecord.bottomTarget]
    · rintro ⟨r, hr⟩ hn
      cases r with
      | stop _ => exact False.elim (hn rfl)
      | step _ _ => simp [SpineRecord.depth] at hr
  | succ h ih =>
    rw [layerToll, mean_childToll, ← (nextLayer s h).tsum_eq, ENNReal.tsum_prod']
    simp_rw [ih]
    apply tsum_congr
    intro root
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro tail
    change criticalWeight root.sideSize *
        (criticalWeight tail.1.sideSize * meanToll T tail.1.bottomSign (tail.1.bottomTarget (root.childTarget x))) =
      criticalWeight (root.sideSize + tail.1.sideSize) *
        meanToll T tail.1.bottomSign (tail.1.bottomTarget (root.childTarget x))
    rw [criticalWeight_add, mul_assoc]

/-- If a nonnegative tree quantity is a local toll plus the sum over its
children, its value is the sum of the local toll over all finite depths.
Strict descent of the child sizes leaves no homogeneous term. -/
theorem tsum_layerToll_eq_of_local (Q T : PointToll)
    (hlocal : ∀ s t x, Q s t x = T s t x + childToll Q s t x)
    (s : Bool) (t : FittingTree s) (x : ℤ) :
    (∑' h : ℕ, layerToll T h s t x) = Q s t x := by
  suffices h : ∀ n, ∀ s : Bool, ∀ t : FittingTree s, t.1.1 = n →
      ∀ x : ℤ, (∑' h : ℕ, layerToll T h s t x) = Q s t x from h _ s t rfl x
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t hn x
    rw [tsum_eq_zero_add' (f := fun h => layerToll T h s t x) ENNReal.summable, hlocal]
    change T s t x + (∑' h : ℕ, childToll (layerToll T h) s t x) =
      T s t x + childToll Q s t x
    congr 1
    simp only [childToll]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro p
    have hs := congrArg (fun u : FittingTree s => u.1.1) p.2
    have hp : p.1.2.1.1 < n := (fillMarkedChild_size_lt p.1).trans_le (le_of_eq (hs.trans hn))
    exact ih p.1.2.1.1 hp (!s) p.1.2 rfl (p.1.1.childTarget x)

/-- Expected local tolls sum over all actual finite marked ancestor paths. -/
theorem meanToll_eq_marked_ancestor (Q T : PointToll)
    (hlocal : ∀ s t x, Q s t x = T s t x + childToll Q s t x)
    (s : Bool) (x : ℤ) :
    meanToll Q s x = ∑' h : ℕ, ∑' r : Layer s h,
      criticalWeight r.1.sideSize * meanToll T r.1.bottomSign (r.1.bottomTarget x) := by
  calc
    _ = ∑' t : FittingTree s, ∑' h : ℕ, ENNReal.ofReal (boltzmannTreeWeight t) * layerToll T h s t x := by
      unfold meanToll
      simp_rw [ENNReal.tsum_mul_left, tsum_layerToll_eq_of_local Q T hlocal]
    _ = ∑' h : ℕ, meanToll (layerToll T h) s x := ENNReal.tsum_comm
    _ = _ := tsum_congr (fun h => mean_layerToll T h s x)

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.mean_childToll
#print axioms SeparableSource.SchroederChildren.meanToll_eq_marked_ancestor
