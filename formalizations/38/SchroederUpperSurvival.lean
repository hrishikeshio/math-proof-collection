import SeparableUpper
import SchroederWalk

/-!
The survival split for the logarithmic-barrier proof. A finite retained record
survives precisely when its actual direct side children all miss the target.
A forward killed walk controls the terminal weight once one supplies its
superharmonic inequality for the concrete step law.
-/

noncomputable section
open scoped BigOperators Classical ENNReal

namespace SeparableSource.SchroederChildren

def logWeight (β constant : ℝ) (x : ℤ) : ℝ :=
  (Real.log (2 + (x.natAbs : ℝ))) ^ β + constant

def killedOffsetMass (kill step initial : ℤ → ℝ≥0∞) : ℕ → ℤ → ℝ≥0∞
  | 0, y => initial y
  | H + 1, y => ∑' x, killedOffsetMass kill step initial H x * (kill x * step (y - x))

/-- The killed convolution is pointwise bounded by the unkilled convolution. -/
theorem killedOffsetMass_le_raw (kill step initial : ℤ → ℝ≥0∞)
    (hkill : ∀ x, kill x ≤ 1) (H : ℕ) (y : ℤ) :
    killedOffsetMass kill step initial H y ≤ killedOffsetMass (fun _ => 1) step initial H y := by
  induction H generalizing y with
  | zero => rfl
  | succ H ih =>
    simp only [killedOffsetMass, one_mul]
    refine ENNReal.tsum_le_tsum fun x => mul_le_mul' (ih x) ?_
    calc
      _ ≤ 1 * step (y - x) := by
        gcongr
        exact hkill x
      _ = _ := one_mul _

/-- The weighted terminal mass stays below its initial value for any
nonnegative superharmonic weight. No moment approximation is used here. -/
theorem killedOffsetMass_moment (kill step initial weight : ℤ → ℝ≥0∞)
    (hsuper : ∀ x, kill x * (∑' y : ℤ, step (y - x) * weight y) ≤ weight x)
    (H : ℕ) : (∑' y, killedOffsetMass kill step initial H y * weight y) ≤
      ∑' y, initial y * weight y := by
  induction H with
  | zero => rfl
  | succ H ih =>
    simp only [killedOffsetMass, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    exact (ENNReal.tsum_le_tsum fun x => by
      gcongr
      exact hsuper x).trans ih

def prefixOffsetMass {positive : Bool} (records : Finset (SpineRecord positive))
    (start endpoint : ℤ) : ℝ :=
  ∑ r ∈ (records.filter (fun r => r.directSidesMiss start)).filter
      (fun r => r.bottomTarget start = endpoint), criticalRadius ^ r.sideSize

/-- The terminal split uses the actual finite record offsets. The domination
by the unkilled characteristic law bounds the part with `|offset| ≤ H`.
The weighted mass bounds the remaining records. -/
theorem prefix_survival_le_of_fourier_and_moment {positive : Bool}
    (records : Finset (SpineRecord positive)) (start : ℤ) (H : ℕ) (hH : 0 < H)
    (p : ℤ → ℂ) (hp : Summable (fun y => ‖p y‖))
    (hchar : ∀ t : ℝ, HasSum (fun y => p y * SchroederAtoms.mode y t)
      (SchroederWalk.stepCharacteristic t ^ H))
    (hdom : ∀ y, prefixOffsetMass records start y ≤ ‖p y‖)
    {β constant M : ℝ} (hβ : 0 ≤ β) (hconstant : 0 ≤ constant)
    (hmoment : (∑ r ∈ records.filter (fun r => r.directSidesMiss start),
      criticalRadius ^ r.sideSize * logWeight β constant (r.bottomTarget start)) ≤ M) :
    (∑ r ∈ records.filter (fun r => r.directSidesMiss start), criticalRadius ^ r.sideSize) ≤
      786432 / (H : ℝ) + M / (Real.log (2 + (H : ℝ))) ^ β := by
  classical
  let safe := records.filter (fun r => r.directSidesMiss start)
  let endpoint (r : SpineRecord positive) := r.bottomTarget start
  let w (r : SpineRecord positive) := criticalRadius ^ r.sideSize
  let interval := Finset.Icc (-(H : ℤ)) (H : ℤ)
  let near := safe.filter (fun r => endpoint r ∈ interval)
  let far := safe.filter (fun r => endpoint r ∉ interval)
  have hr : 0 < criticalRadius := by
    unfold criticalRadius
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hcard : interval.card = 2 * H + 1 := by
    dsimp [interval]
    rw [Int.card_Icc]
    omega
  have hmaps : ∀ r ∈ near, endpoint r ∈ interval := fun _ h => (Finset.mem_filter.mp h).2
  have hfilters (y : ℤ) (hy : y ∈ interval) :
      near.filter (fun r => endpoint r = y) = safe.filter (fun r => endpoint r = y) := by
    ext r
    simp only [near, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hs, he⟩
      exact ⟨⟨hs, he ▸ hy⟩, he⟩
  have hnear : (∑ r ∈ near, w r) ≤ 786432 / (H : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps w]
    calc
      _ ≤ ∑ _ ∈ interval, (262144 : ℝ) / (H : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro y hy
        rw [hfilters y hy]
        exact (hdom y).trans (SchroederWalk.step_atom_le H hH y p hp hchar)
      _ = (2 * (H : ℝ) + 1) * (262144 / (H : ℝ) ^ 2) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ (3 * (H : ℝ)) * (262144 / (H : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hp' : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
        linarith
      _ = 786432 / (H : ℝ) := by
        have hp' : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
        field_simp
        ring
  let threshold := (Real.log (2 + (H : ℝ))) ^ β
  have hone (m : ℕ) : (1 : ℝ) < 2 + (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hthreshold : 0 < threshold := by
    exact Real.rpow_pos_of_pos (Real.log_pos (hone H)) _
  have hweight_nonneg (r : SpineRecord positive) : 0 ≤ logWeight β constant (endpoint r) :=
    add_nonneg (Real.rpow_nonneg (Real.log_nonneg (hone (endpoint r).natAbs).le) _) hconstant
  have hfar : (∑ r ∈ far, w r) ≤ M / threshold := by
    apply (le_div_iff₀ hthreshold).2
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (f := fun r => w r * threshold)
      (g := fun r => w r * logWeight β constant (endpoint r)) fun r hr' => ?_).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun r _ _ => mul_nonneg (pow_nonneg hr.le _) (hweight_nonneg r)).trans hmoment)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
    have hn : endpoint r ∉ interval := (Finset.mem_filter.mp hr').2
    have ha : H ≤ (endpoint r).natAbs := by
      simp only [interval, Finset.mem_Icc, not_and_or, not_le] at hn
      have habs := Int.natCast_natAbs (endpoint r)
      have ha₁ := le_abs_self (endpoint r)
      have ha₂ := neg_abs_le (endpoint r)
      omega
    have hlog : Real.log (2 + (H : ℝ)) ≤ Real.log (2 + ((endpoint r).natAbs : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (Nat.add_le_add_left ha 2))
    exact (Real.rpow_le_rpow (Real.log_nonneg (hone H).le) hlog hβ).trans
      (le_add_of_nonneg_right hconstant)
  have hsplit := Finset.sum_filter_add_sum_filter_not safe (fun r => endpoint r ∈ interval) w
  change (∑ r ∈ near, w r) + (∑ r ∈ far, w r) = ∑ r ∈ safe, w r at hsplit
  rw [← hsplit]
  exact add_le_add hnear hfar

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.killedOffsetMass_moment
#print axioms SeparableSource.SchroederChildren.prefix_survival_le_of_fourier_and_moment
