import SchroederAtoms
import SchroederSizeBounds
import SchroederTreeCount

/-!
# The critical law of Schröder side sizes

The absolutely summable critical size weights are identified with the
explicit generating function on its entire closed disk of convergence.
-/

noncomputable section

namespace SchroederLaw

open Finset
open SchroederAtoms (radius criticalMass sideSeries)

private theorem radius_pos : 0 < radius := SeparableSize.radius_bounds.1

private theorem mass_pos : 0 < criticalMass := by
  unfold criticalMass
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private theorem mass_lt_one : criticalMass < 1 := by
  unfold criticalMass
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  linarith

private theorem root_factor (q : ℂ) :
    (radius : ℂ) * (1 - q) - q * (1 - 2 * q) = 2 * ((criticalMass : ℂ) - q) ^ 2 := by
  have hl : 4 * (criticalMass : ℂ) = 1 + (radius : ℂ) := by
    unfold criticalMass radius
    push_cast
    ring
  have hq : (radius : ℂ) = 2 * (criticalMass : ℂ) ^ 2 := by
    have h : radius = 2 * criticalMass ^ 2 := by
      unfold radius criticalMass
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact_mod_cast h
  linear_combination q * hl + hq

private theorem bounded_root_unique {z q w : ℂ}
    (hq : z * (1 - q) = q * (1 - 2 * q))
    (hw : z * (1 - w) = w * (1 - 2 * w))
    (hnq : ‖q‖ ≤ criticalMass) (hnw : ‖w‖ ≤ criticalMass) : q = w := by
  by_contra hne
  have hsum : 2 * (q + w) = 1 + z := by
    have hdiff : (q - w) * (2 * (q + w) - (1 + z)) = 0 := by
      linear_combination hq - hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
  have hprod : (1 - q) * (1 - w) = 1 / 2 := by
    linear_combination (q - 1) * hsum / 2 - hq / 2
  have hnorm := congrArg (fun x : ℂ => ‖x‖) hprod
  norm_num [norm_mul, norm_div] at hnorm
  have hs : 0 < 1 - criticalMass := sub_pos.mpr mass_lt_one
  have hs₂ : (1 - criticalMass) * (1 - criticalMass) = 1 / 2 := by
    unfold criticalMass
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hlo (u : ℂ) (hu : ‖u‖ ≤ criticalMass) : 1 - criticalMass ≤ ‖1 - u‖ := by
    have h := Complex.re_le_norm (1 - u)
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith [Complex.re_le_norm u]
  have hq' : ‖1 - q‖ = 1 - criticalMass := by
    apply le_antisymm _ (hlo q hnq)
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h hs
    have hle := mul_le_mul_of_nonneg_left (hlo w hnw) (norm_nonneg (1 - q))
    rw [hs₂] at hlt
    rw [hnorm] at hle
    exact (hlt.trans_le hle).false
  have hw' : ‖1 - w‖ = 1 - criticalMass := by
    rw [hq', ← hs₂] at hnorm
    exact mul_left_cancel₀ hs.ne' hnorm
  have he (u : ℂ) (hn : ‖u‖ ≤ criticalMass) (h₁ : ‖1 - u‖ = 1 - criticalMass) :
      u = (criticalMass : ℂ) := by
    have hre := Complex.re_le_norm (1 - u)
    simp only [Complex.sub_re, Complex.one_re, h₁] at hre
    have hre' : u.re = criticalMass := le_antisymm ((Complex.re_le_norm u).trans hn) (by linarith)
    have hsq : ‖u‖ ^ 2 ≤ criticalMass ^ 2 := (sq_le_sq₀ (norm_nonneg _) mass_pos.le).mpr hn
    rw [Complex.sq_norm, Complex.normSq_apply, hre'] at hsq
    have hi : u.im = 0 := by nlinarith [sq_nonneg u.im]
    apply Complex.ext
    · simpa using hre'
    · simpa using hi
  exact hne ((he q hnq hq').trans (he w hnw hw').symm)

/-- There is no empty side tree. Positive leaf sizes use Mathlib's small Schröder count. -/
def leafCount (n : ℕ) : ℕ := if n = 0 then 0 else Nat.smallSchroder n

private def scaled (n : ℕ) : ℝ := (leafCount n : ℝ) * radius ^ n

private theorem scaled_nonneg (n : ℕ) : 0 ≤ scaled n := by
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg radius_pos.le _)

private theorem summable_scaled : Summable scaled := by
  rw [← summable_nat_add_iff 2]
  have hs : Summable (fun n : ℕ => (1 / 4 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left _
  apply ((summable_nat_add_iff 2).mpr hs).of_nonneg_of_le (fun n => scaled_nonneg (n + 2))
  intro j
  let n := j + 2
  have hn : (0 : ℝ) < n := by positivity
  have hm : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    calc
      _ = (n : ℝ) ^ (1 + 1 / 2 : ℝ) := by norm_num
      _ = _ := by rw [Real.rpow_add hn, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have he : (n : ℝ) ^ (-3 / 2 : ℝ) = 1 / ((n : ℝ) * Real.sqrt n) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.rpow_neg hn.le, hm, one_div]
  have hB := (SeparableSize.smallSchroder_size_bounds (n := n) (by dsimp [n]; omega)).2
  change (n : ℝ) * Real.sqrt n * ((Nat.smallSchroder n : ℝ) * radius ^ n) ≤ 1 / 4 at hB
  change scaled n ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ)
  rw [he, ← div_eq_mul_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  unfold scaled leafCount
  rw [if_neg (by dsimp [n]; omega)]
  change ((Nat.smallSchroder n : ℝ) * radius ^ n) * ((n : ℝ) * Real.sqrt n) ≤ 1 / 4
  simpa only [mul_comm ((Nat.smallSchroder n : ℝ) * radius ^ n)] using hB

private def largeCoeff (z : ℂ) (n : ℕ) : ℂ := (Nat.largeSchroder n : ℂ) * z ^ n

private theorem scaled_large_summable :
    Summable (fun n : ℕ => (Nat.largeSchroder n : ℝ) * radius ^ n) := by
  rw [← summable_nat_add_iff 1]
  have hs := ((summable_nat_add_iff 2).mpr summable_scaled).mul_left (2 / radius)
  refine hs.congr (fun n => ?_)
  have h : (Nat.largeSchroder (n + 1) : ℝ) = 2 * (Nat.smallSchroder (n + 2) : ℝ) := by
    exact_mod_cast (Nat.two_mul_smallSchroder_succ (n := n + 1) (by omega)).symm
  rw [h]
  unfold scaled leafCount
  rw [if_neg (by omega : n + 2 ≠ 0), show n + 2 = (n + 1) + 1 by omega, pow_succ]
  field_simp [radius_pos.ne']

private theorem large_abs_summable {z : ℂ} (hz : ‖z‖ ≤ radius) :
    Summable (fun n => ‖largeCoeff z n‖) := by
  refine scaled_large_summable.of_nonneg_of_le (fun n => norm_nonneg (largeCoeff z n)) (fun n => ?_)
  rw [largeCoeff, norm_mul, norm_pow, Complex.norm_natCast]
  gcongr

private def largeValue (z : ℂ) : ℂ := ∑' n, largeCoeff z n

private theorem large_second_order {z : ℂ} (hz : ‖z‖ ≤ radius) :
    1 + z * largeValue z + z * largeValue z ^ 2 = largeValue z := by
  have hs := (large_abs_summable hz).of_norm.hasSum
  have hp := hasSum_sum_range_mul_of_summable_norm (large_abs_summable hz) (large_abs_summable hz)
  have hshift := (hs.mul_left z).add (hp.mul_left z)
  have he (n : ℕ) :
      z * largeCoeff z n + z * (∑ k ∈ range (n + 1), largeCoeff z k * largeCoeff z (n - k)) =
        largeCoeff z (n + 1) := by
    have hNat := Nat.largeSchroder_succ n
    rw [← Finset.Iio_add_one_eq_Iic, Nat.Iio_eq_range] at hNat
    have hc : (Nat.largeSchroder (n + 1) : ℂ) =
        (Nat.largeSchroder n : ℂ) +
          ∑ k ∈ range (n + 1), (Nat.largeSchroder k : ℂ) * (Nat.largeSchroder (n - k) : ℂ) := by
      exact_mod_cast hNat
    have hm : (∑ k ∈ range (n + 1), largeCoeff z k * largeCoeff z (n - k)) =
        (∑ k ∈ range (n + 1), (Nat.largeSchroder k : ℂ) * (Nat.largeSchroder (n - k) : ℂ)) *
          z ^ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      unfold largeCoeff
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by simpa using hk)]
    rw [hm]
    simp only [largeCoeff, hc, pow_succ]
    ring
  simp_rw [he] at hshift
  have hsum := (hasSum_nat_add_iff 1).mp hshift
  simp only [sum_range_one, largeCoeff, Nat.largeSchroder_zero, Nat.cast_one, pow_zero, mul_one] at hsum
  change HasSum (largeCoeff z) (z * largeValue z + z * (largeValue z * largeValue z) + 1) at hsum
  have h : z * largeValue z + z * (largeValue z * largeValue z) + 1 = largeValue z :=
    hsum.unique hs
  linear_combination h

private def smallValue (z : ℂ) : ℂ := z * (largeValue z + 1) / 2

private theorem smallValue_eq {z : ℂ} (hz : ‖z‖ ≤ radius) :
    z * (1 - smallValue z) = smallValue z * (1 - 2 * smallValue z) := by
  unfold smallValue
  linear_combination z / 2 * large_second_order hz

private def smallCoeff (z : ℂ) (n : ℕ) : ℂ := (leafCount n : ℂ) * z ^ n

private theorem small_abs_summable {z : ℂ} (hz : ‖z‖ ≤ radius) :
    Summable (fun n => ‖smallCoeff z n‖) := by
  refine summable_scaled.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  rw [smallCoeff, norm_mul, norm_pow, Complex.norm_natCast, scaled]
  gcongr

private theorem smallCoeff_tail (z : ℂ) (n : ℕ) :
    smallCoeff z (n + 2) = (z / 2) * largeCoeff z (n + 1) := by
  have h : (Nat.largeSchroder (n + 1) : ℂ) = 2 * (Nat.smallSchroder (n + 2) : ℂ) := by
    exact_mod_cast (Nat.two_mul_smallSchroder_succ (n := n + 1) (by omega)).symm
  unfold smallCoeff largeCoeff leafCount
  rw [if_neg (by omega : n + 2 ≠ 0), h, show n + 2 = (n + 1) + 1 by omega, pow_succ z (n + 1)]
  ring

private theorem smallValue_hasSum {z : ℂ} (hz : ‖z‖ ≤ radius) :
    HasSum (fun n : ℕ => (leafCount n : ℂ) * z ^ n) (smallValue z) := by
  have hL : Summable (largeCoeff z) := (large_abs_summable hz).of_norm
  have hS : Summable (smallCoeff z) := (small_abs_summable hz).of_norm
  have htail : (∑' n : ℕ, largeCoeff z (n + 1)) = largeValue z - 1 := by
    apply eq_sub_of_add_eq
    have h := hL.sum_add_tsum_nat_add 1
    rw [sum_range_one, show largeCoeff z 0 = 1 by simp [largeCoeff]] at h
    rwa [add_comm] at h
  have hprefix : (∑ i ∈ range 2, smallCoeff z i) = z := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, sum_range_succ, sum_range_one]
    simp [smallCoeff, leafCount]
  have hsum : (∑' n, smallCoeff z n) = smallValue z := calc
    _ = (∑ i ∈ range 2, smallCoeff z i) + ∑' i, smallCoeff z (i + 2) :=
      (hS.sum_add_tsum_nat_add 2).symm
    _ = z + (z / 2) * (largeValue z - 1) := by
      simp_rw [hprefix, smallCoeff_tail, tsum_mul_left, htail]
    _ = _ := by unfold smallValue; ring
  rw [← hsum]
  exact hS.hasSum

private theorem norm_radius : ‖(radius : ℂ)‖ = radius :=
  by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos radius_pos]

private theorem smallValue_at_radius : smallValue (radius : ℂ) = (criticalMass : ℂ) := by
  have h := smallValue_eq norm_radius.le
  have hsq : 2 * ((criticalMass : ℂ) - smallValue (radius : ℂ)) ^ 2 = 0 := by
    rw [← root_factor, h, sub_self]
  exact (sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
    ((mul_eq_zero.mp hsq).resolve_left (by norm_num)))).symm

theorem size_hasSum {z : ℂ} (hz : ‖z‖ ≤ radius) :
    HasSum (fun n : ℕ => (leafCount n : ℂ) * z ^ n) (sideSeries z) := by
  have hs := smallValue_hasSum hz
  have hsn : Summable (fun n => ‖(leafCount n : ℂ) * z ^ n‖) := small_abs_summable hz
  have hnorm : ‖smallValue z‖ ≤ criticalMass := by
    rw [← hs.tsum_eq]
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    have hle : ∀ n : ℕ, ‖(leafCount n : ℂ) * z ^ n‖ ≤ scaled n := by
      intro n
      rw [norm_mul, norm_pow, Complex.norm_natCast, scaled]
      gcongr
    refine (hsn.tsum_le_tsum hle summable_scaled).trans_eq ?_
    have hr := (smallValue_hasSum norm_radius.le).tsum_eq
    rw [smallValue_at_radius] at hr
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    simpa [scaled] using hr
  have he : z * (1 - sideSeries z) = sideSeries z * (1 - 2 * sideSeries z) := by
    have hD : (SchroederAtoms.discriminant z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) =
        SchroederAtoms.discriminant z := by rw [← Complex.cpow_nat_mul]; norm_num
    unfold sideSeries SchroederAtoms.discriminant
    unfold SchroederAtoms.discriminant at hD
    linear_combination hD / 8
  rw [← bounded_root_unique (smallValue_eq hz) he hnorm (SchroederAtoms.sideSeries_norm_le hz)]
  exact hs

/-- The positive side-size weights at the critical radius. -/
def singleMass (n : ℕ) : ℝ := scaled n / criticalMass

theorem singleMass_nonneg (n : ℕ) : 0 ≤ singleMass n :=
  div_nonneg (scaled_nonneg n) mass_pos.le

/-- Both admissible root signs have the same Boltzmann size law on actual
side trees. -/
theorem singleMass_eq_fittingTrees (s : Bool) {n : ℕ} (hn : 0 < n) :
    singleMass n =
      (Nat.card {t : SeparableSource.SchroederChildren.FittingTree s // t.1.1 = n} : ℝ) *
        radius ^ n / criticalMass := by
  rw [SeparableSource.SchroederChildren.card_fittingTrees_eq_smallSchroder s hn]
  simp [singleMass, scaled, leafCount, hn.ne']

theorem singleMass_summable : Summable singleMass :=
  summable_scaled.div_const criticalMass

theorem singleMass_characteristic (t : ℝ) :
    HasSum (fun n : ℕ => (singleMass n : ℂ) * SchroederAtoms.mode (n : ℤ) t)
      (SchroederAtoms.characteristic t) := by
  let z := (radius : ℂ) * Complex.exp (Complex.I * t)
  have hnorm : ‖z‖ ≤ radius := by
    dsimp [z]
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_radius]
  have hs := (size_hasSum hnorm).mul_right (criticalMass : ℂ)⁻¹
  change HasSum _ (sideSeries z / (criticalMass : ℂ))
  rw [div_eq_mul_inv]
  refine hs.congr_fun (fun n => ?_)
  have he : SchroederAtoms.mode (n : ℤ) t = Complex.exp (Complex.I * t) ^ n := by
    unfold SchroederAtoms.mode
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [singleMass, scaled, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, he, z, mul_pow]
  ring

theorem singleMass_normalized : HasSum singleMass 1 := by
  have hs : (∑' n, scaled n) = criticalMass := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    simpa [scaled, smallValue_at_radius] using (smallValue_hasSum norm_radius.le).tsum_eq
  have hsum : (∑' n, singleMass n) = 1 := by
    simp_rw [singleMass, div_eq_mul_inv]
    rw [tsum_mul_right, hs, mul_inv_cancel₀ mass_pos.ne']
  rw [← hsum]
  exact singleMass_summable.hasSum

/-- The mass function for the total of independent Schröder side sizes. -/
def totalMass : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then 1 else 0
  | H + 1, n => ∑ j ∈ range (n + 1), singleMass j * totalMass H (n - j)

theorem totalMass_nonneg (H n : ℕ) : 0 ≤ totalMass H n := by
  induction H generalizing n with
  | zero => simp only [totalMass]; split <;> norm_num
  | succ H ih =>
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (singleMass_nonneg j) (ih (n - j)))

theorem totalMass_summable (H : ℕ) : Summable (totalMass H) := by
  induction H with
  | zero => exact (hasSum_ite_eq 0 1).summable
  | succ H ih =>
    have hf : Summable (fun n => ‖singleMass n‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (singleMass_nonneg _)] using singleMass_summable
    have hg : Summable (fun n => ‖totalMass H n‖) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (totalMass_nonneg H _)] using ih
    exact (summable_norm_sum_mul_range_of_summable_norm hf hg).of_norm

private theorem mode_cast_add (a b : ℕ) (t : ℝ) :
    SchroederAtoms.mode (a : ℤ) t * SchroederAtoms.mode (b : ℤ) t =
      SchroederAtoms.mode ((a + b : ℕ) : ℤ) t := by
  unfold SchroederAtoms.mode
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem totalMass_characteristic (H : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ => (totalMass H n : ℂ) * SchroederAtoms.mode (n : ℤ) t)
      (SchroederAtoms.characteristic t ^ H) := by
  induction H with
  | zero =>
    simp only [pow_zero, totalMass]
    convert (hasSum_ite_eq (0 : ℕ) (1 : ℂ)) using 1
    funext n
    by_cases h : n = 0
    · subst n
      simp [SchroederAtoms.mode]
    · simp [h]
  | succ H ih =>
    let f := fun n : ℕ => (singleMass n : ℂ) * SchroederAtoms.mode (n : ℤ) t
    let g := fun n : ℕ => (totalMass H n : ℂ) * SchroederAtoms.mode (n : ℤ) t
    have hf : Summable (fun n => ‖f n‖) := by
      simpa only [f, norm_mul, SchroederAtoms.norm_mode, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (singleMass_nonneg _)] using singleMass_summable
    have hg : Summable (fun n => ‖g n‖) := by
      simpa only [g, norm_mul, SchroederAtoms.norm_mode, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (totalMass_nonneg H _)] using totalMass_summable H
    have hs := hasSum_sum_range_mul_of_summable_norm hf hg
    have hf_sum : (∑' n, f n) = SchroederAtoms.characteristic t := (singleMass_characteristic t).tsum_eq
    have hg_sum : (∑' n, g n) = SchroederAtoms.characteristic t ^ H := ih.tsum_eq
    rw [hf_sum, hg_sum, ← pow_succ'] at hs
    refine hs.congr_fun (fun n => ?_)
    simp only [totalMass, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, f, g]
    apply Finset.sum_congr rfl
    intro j hj
    have hle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [mul_mul_mul_comm, mode_cast_add, Nat.add_sub_of_le hle]

/-- Every atom of the actual critical Schröder size convolution is bounded
by the explicit Fourier estimate. -/
theorem totalMass_atom_le (H : ℕ) (hH : 0 < H) (n : ℕ) :
    totalMass H n ≤ 16384 / (H : ℝ) ^ 2 := by
  let p := fun j : ℤ => if 0 ≤ j then (totalMass H j.toNat : ℂ) else 0
  let e := fun j : ℕ => (j : ℤ)
  have hinj : Function.Injective e := Nat.cast_injective
  have he (j : ℤ) (hj : j ∉ Set.range e) : ¬(0 ≤ j) :=
    fun h => hj ⟨j.toNat, Int.toNat_of_nonneg h⟩
  have hp : Summable (fun j => ‖p j‖) := by
    have h := (totalMass_summable H).hasSum
    exact ((hinj.hasSum_iff (f := fun j => ‖p j‖)
      (fun j hj => by simp [p, he j hj])).mp (by
        simpa only [Function.comp_def, e, p, Int.natCast_nonneg, if_true, Int.toNat_natCast,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (totalMass_nonneg H _)] using h)).summable
  have hc (t : ℝ) : HasSum (fun j => p j * SchroederAtoms.mode j t)
      (SchroederAtoms.characteristic t ^ H) := by
    refine (hinj.hasSum_iff (fun j hj => ?_)).mp ?_
    · simp [p, he j hj]
    · simpa only [Function.comp_def, e, p, Int.natCast_nonneg, if_true, Int.toNat_natCast] using
        totalMass_characteristic H t
  have h := SchroederAtoms.law_atom_norm_le H hH (n : ℤ) p hp hc
  simpa [p, Real.norm_eq_abs, abs_of_nonneg (totalMass_nonneg H n)] using h

end SchroederLaw

#print axioms SchroederLaw.size_hasSum
#print axioms SchroederLaw.singleMass_characteristic
#print axioms SchroederLaw.singleMass_normalized
#print axioms SchroederLaw.singleMass_eq_fittingTrees
#print axioms SchroederLaw.totalMass_atom_le
