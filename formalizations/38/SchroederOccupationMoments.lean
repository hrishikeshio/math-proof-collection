import SchroederRootLaw

/-!
# Four-moment lower bound for actual Schröder occupation

For a tree of prescribed root sign, the occupation event is that its actual
permutation has a point on the chosen diagonal. The polynomial
`1 - (1 - y + y^2/6)^2` minorizes the hit indicator. In the exponential
moment normalization it gives a fraction `2/3`, while Cauchy–Schwarz applied
to the first two moments gives a fraction `1/2`.
-/

noncomputable section
open Filter
open scoped BigOperators Classical ENNReal Topology

namespace SeparableSource.SchroederChildren

/-- The number of actual permutation points on displacement `x`. -/
def diagonalPointCount {n : ℕ} (p : Equiv.Perm (Fin n)) (x : ℤ) : ℕ :=
  Nat.card {i : Fin n // (p i : ℤ) - (i : ℤ) = x}

theorem diagonalPointCount_pos_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (x : ℤ) :
    0 < diagonalPointCount p x ↔ ¬miss p x := by
  rw [diagonalPointCount, Nat.card_pos_iff, miss, not_forall]
  have hf : Finite {i : Fin n // (p i : ℤ) - (i : ℤ) = x} := inferInstance
  simp [hf]

private theorem card_split_fibers {m n : ℕ} (P : Fin (m + n) → Prop)
    (A : Fin m → Prop) (B : Fin n → Prop)
    (hA : ∀ i, P (i.castAdd n) ↔ A i) (hB : ∀ j, P (j.natAdd m) ↔ B j) :
    Nat.card {i // P i} = Nat.card {i // A i} + Nat.card {j // B j} := by
  let e : {i : Fin m ⊕ Fin n // P (finSumFinEquiv i)} ≃ {i // P i} :=
    Equiv.subtypeEquiv finSumFinEquiv (fun _ => Iff.rfl)
  rw [← Nat.card_congr e, Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hA), Nat.card_congr (Equiv.subtypeEquivRight hB)]

theorem diagonalPointCount_directSum {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (x : ℤ) :
    diagonalPointCount (directSum p q) x = diagonalPointCount p x + diagonalPointCount q x := by
  unfold diagonalPointCount
  apply card_split_fibers
  · intro i
    simp
  · intro j
    simp

theorem diagonalPointCount_skewSum {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (x : ℤ) :
    diagonalPointCount (skewSum p q) x =
      diagonalPointCount p (x - n) + diagonalPointCount q (x + m) := by
  unfold diagonalPointCount
  apply card_split_fibers
  · intro i
    simp only [skewSum_left_val, Fin.val_castAdd, Nat.cast_add]
    omega
  · intro j
    simp only [skewSum_right_val, Fin.val_natAdd, Nat.cast_add]
    omega

/-- The two displacements tested in the two children of a skew node cannot
both occur. This is the reason the skew-branch power moments are linear. -/
theorem skew_children_one_count_zero {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (x : ℤ) :
    diagonalPointCount p (x - n) = 0 ∨ diagonalPointCount q (x + m) = 0 := by
  by_contra! h
  have hp := (diagonalPointCount_pos_iff p (x - n)).1 (Nat.pos_of_ne_zero h.1)
  have hq := (diagonalPointCount_pos_iff q (x + m)).1 (Nat.pos_of_ne_zero h.2)
  unfold miss at hp hq
  push Not at hp hq
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  have hi₀ := i.isLt
  have hj₀ := (q j).isLt
  omega

theorem diagonalPointPower_skewSum {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (x : ℤ) {r : ℕ} (hr : r ≠ 0) :
    diagonalPointCount (skewSum p q) x ^ r =
      diagonalPointCount p (x - n) ^ r + diagonalPointCount q (x + m) ^ r := by
  rw [diagonalPointCount_skewSum]
  rcases skew_children_one_count_zero p q x with h | h <;> simp [h, hr]

private theorem criticalMass_pos' : 0 < SchroederAtoms.criticalMass := by
  unfold SchroederAtoms.criticalMass
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- The normalized critical Boltzmann probability of one fitting tree. -/
def boltzmannTreeWeight {s : Bool} (t : FittingTree s) : ℝ :=
  SchroederAtoms.radius ^ t.1.1 / SchroederAtoms.criticalMass

theorem boltzmannTreeWeight_nonneg {s : Bool} (t : FittingTree s) : 0 ≤ boltzmannTreeWeight t :=
  div_nonneg (pow_nonneg SeparableSize.radius_bounds.1.le _) criticalMass_pos'.le

theorem summable_boltzmannTreeWeight (s : Bool) : Summable (fun t : FittingTree s => boltzmannTreeWeight t) := by
  have h := ENNReal.summable_toReal (f := fun t : FittingTree s =>
    (ENNReal.ofReal SchroederAtoms.radius) ^ t.1.1) (by rw [tsum_fittingTree_weight]; simp)
  have hr : 0 ≤ SchroederAtoms.radius := SeparableSize.radius_bounds.1.le
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    boltzmannTreeWeight] using h.div_const SchroederAtoms.criticalMass

def boltzmannOccupation (s : Bool) (x : ℤ) : ℝ :=
  ∑' t : FittingTree s, if miss t.1.2.toPerm x then 0 else boltzmannTreeWeight t

def normalizedPointCount {s : Bool} (x : ℤ) (scale : ℝ) (t : FittingTree s) : ℝ :=
  (diagonalPointCount t.1.2.toPerm x : ℝ) / scale

def weightedPointPower {s : Bool} (x : ℤ) (scale : ℝ) (r : ℕ) (t : FittingTree s) : ℝ :=
  boltzmannTreeWeight t * normalizedPointCount x scale t ^ r

def boltzmannPointMoment (s : Bool) (x : ℤ) (scale : ℝ) (r : ℕ) : ℝ :=
  ∑' t : FittingTree s, weightedPointPower x scale r t

/-- The polynomial minorant applies to the actual finite-permutation point
count of each Boltzmann tree, for any positive or nonpositive normalization. -/
theorem boltzmannOccupation_ge_four_moments (s : Bool) (x : ℤ) (scale : ℝ)
    (h₁ : Summable (weightedPointPower (s := s) x scale 1))
    (h₂ : Summable (weightedPointPower (s := s) x scale 2))
    (h₃ : Summable (weightedPointPower (s := s) x scale 3))
    (h₄ : Summable (weightedPointPower (s := s) x scale 4)) :
    2 * boltzmannPointMoment s x scale 1 - (4 / 3) * boltzmannPointMoment s x scale 2 +
      (1 / 3) * boltzmannPointMoment s x scale 3 - (1 / 36) * boltzmannPointMoment s x scale 4 ≤
        boltzmannOccupation s x := by
  have ho : Summable (fun t : FittingTree s => if miss t.1.2.toPerm x then 0 else boltzmannTreeWeight t) :=
    (summable_boltzmannTreeWeight s).of_nonneg_of_le
      (fun t => by split_ifs <;> [exact le_rfl; exact boltzmannTreeWeight_nonneg t])
      (fun t => by split_ifs <;> [exact boltzmannTreeWeight_nonneg t; exact le_rfl])
  have hsum := (((h₁.hasSum.mul_left 2).sub (h₂.hasSum.mul_left (4 / 3))).add
    (h₃.hasSum.mul_left (1 / 3))).sub (h₄.hasSum.mul_left (1 / 36))
  have hbound := hsum.summable.tsum_le_tsum (fun t => ?_) ho
  · rw [hsum.tsum_eq] at hbound
    exact hbound
  · change 2 * weightedPointPower x scale 1 t - (4 / 3) * weightedPointPower x scale 2 t +
        (1 / 3) * weightedPointPower x scale 3 t - (1 / 36) * weightedPointPower x scale 4 t ≤
          if miss t.1.2.toPerm x then 0 else boltzmannTreeWeight t
    by_cases hx : miss t.1.2.toPerm x
    · have hz : diagonalPointCount t.1.2.toPerm x = 0 := by
        by_contra! hn
        exact ((diagonalPointCount_pos_iff _ _).1 (Nat.pos_of_ne_zero hn)) hx
      simp [hx, weightedPointPower, normalizedPointCount, hz]
    · rw [if_neg hx]
      let y := normalizedPointCount x scale t
      have hw := boltzmannTreeWeight_nonneg t
      calc
        _ = boltzmannTreeWeight t * (1 - (1 - y + y ^ 2 / 6) ^ 2) := by
          simp only [weightedPointPower, y]
          ring
        _ ≤ boltzmannTreeWeight t * 1 := by
          apply mul_le_mul_of_nonneg_left _ hw
          nlinarith [sq_nonneg (1 - y + y ^ 2 / 6)]
        _ = _ := mul_one _

/-- If four normalized point moments have respective leading constants
`C, 2C, 6C, 24C`, the normalized occupation is eventually above any
constant strictly below `2C/3`. -/
theorem boltzmannOccupation_eventually_ge_two_thirds (s : Bool) (x : ℕ → ℤ)
    (scale normalization : ℕ → ℝ) (hnorm : ∀ n, 0 ≤ normalization n)
    (hsum : ∀ n r : ℕ, 1 ≤ r → r ≤ 4 → Summable (weightedPointPower (s := s) (x n) (scale n) r))
    {C K : ℝ} (hK : K < (2 / 3) * C)
    (hlimit : ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      Tendsto (fun n => normalization n * boltzmannPointMoment s (x n) (scale n) r) atTop
        (𝓝 ((r.factorial : ℝ) * C))) :
    ∀ᶠ n : ℕ in atTop, K ≤ normalization n * boltzmannOccupation s (x n) := by
  let M := fun n r => boltzmannPointMoment s (x n) (scale n) r
  let f := fun n => normalization n * (2 * M n 1 - (4 / 3) * M n 2 +
    (1 / 3) * M n 3 - (1 / 36) * M n 4)
  have h : Tendsto f atTop (𝓝 ((2 / 3) * C)) := by
    have h₁ := (hlimit 1 (by decide) (by decide)).const_mul 2
    have h₂ := (hlimit 2 (by decide) (by decide)).const_mul (4 / 3)
    have h₃ := (hlimit 3 (by decide) (by decide)).const_mul (1 / 3)
    have h₄ := (hlimit 4 (by decide) (by decide)).const_mul (1 / 36)
    convert ((h₁.sub h₂).add h₃).sub h₄ using 1
    · funext n
      dsimp [f, M]
      ring
    · norm_num [Nat.factorial]
      ring
  filter_upwards [h.eventually_const_le hK] with n hn
  refine hn.trans (mul_le_mul_of_nonneg_left ?_ (hnorm n))
  exact boltzmannOccupation_ge_four_moments s (x n) (scale n)
    (hsum n 1 (by decide) (by decide)) (hsum n 2 (by decide) (by decide))
    (hsum n 3 (by decide) (by decide)) (hsum n 4 (by decide) (by decide))

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.diagonalPointPower_skewSum
#print axioms SeparableSource.SchroederChildren.boltzmannOccupation_eventually_ge_two_thirds
