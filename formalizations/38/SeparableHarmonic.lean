import Mathlib

/-!
# A boundary problem for the separable-derangement constant

Author: Hrishikesh Huilgolkar.

The positive harmonic function in equation (2) of
`derangement-proportions/separable-derangement-constant.md` is characterized
on the integer displacement space. This file proves the discrete analytic
existence, comparison and uniqueness steps. The kernel estimates and the
transfer from finite separable permutations are separate hypotheses.
-/

open Filter Set
open scoped Topology

namespace SeparableHarmonic

noncomputable def applyKernel (K : ℤ → ℤ → ℝ) (f : ℤ → ℝ) (x : ℤ) : ℝ :=
  ∑' y, K x y * f y

noncomputable def iterateUpper (K : ℤ → ℤ → ℝ) (U : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => U
  | n + 1 => applyKernel K (iterateUpper K U n)

private theorem sum_of_envelope {K : ℤ → ℤ → ℝ} {U f : ℤ → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (hU : ∀ x, Summable (fun y => K x y * U y))
    (hf : ∀ y, 0 ≤ f y) (hbound : f ≤ U) (x : ℤ) :
    Summable (fun y => K x y * f y) :=
  Summable.of_nonneg_of_le (fun y => mul_nonneg (hK x y) (hf y))
    (fun y => mul_le_mul_of_nonneg_left (hbound y) (hK x y)) (hU x)

private theorem kernel_mono {K : ℤ → ℤ → ℝ} {f g : ℤ → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (h : f ≤ g)
    (hf : ∀ x, Summable (fun y => K x y * f y))
    (hg : ∀ x, Summable (fun y => K x y * g y)) :
    applyKernel K f ≤ applyKernel K g := by
  intro x
  exact (hf x).tsum_le_tsum (fun y => mul_le_mul_of_nonneg_left (h y) (hK x y)) (hg x)

/-- A nonnegative subsolution and a summable superharmonic envelope enclose an
actual harmonic function. Pointwise iteration from above avoids selecting any
subsequence of domain exhaustions. -/
theorem harmonic_between {K : ℤ → ℤ → ℝ} {l U : ℤ → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (hl : ∀ x, 0 ≤ l x) (hlu : l ≤ U)
    (hU : ∀ x, Summable (fun y => K x y * U y))
    (hsub : l ≤ applyKernel K l) (hsuper : applyKernel K U ≤ U) :
    ∃ F : ℤ → ℝ, l ≤ F ∧ F ≤ U ∧ applyKernel K F = F := by
  let u := iterateUpper K U
  have hbounds (n : ℕ) : l ≤ u n ∧ u n ≤ U := by
    induction n with
    | zero => exact ⟨hlu, le_rfl⟩
    | succ n ih =>
      have hs := sum_of_envelope hK hU (fun y => (hl y).trans (ih.1 y)) ih.2
      exact ⟨hsub.trans (kernel_mono hK ih.1 (sum_of_envelope hK hU hl hlu) hs),
        (kernel_mono hK ih.2 hs hU).trans hsuper⟩
  have hsum (n : ℕ) := sum_of_envelope hK hU
    (fun y => (hl y).trans ((hbounds n).1 y)) (hbounds n).2
  have hstep (n : ℕ) : u (n+1) ≤ u n := by
    induction n with
    | zero => exact hsuper
    | succ n ih => exact kernel_mono hK ih (hsum (n+1)) (hsum n)
  let F : ℤ → ℝ := fun x => ⨅ n, u n x
  have lower (x : ℤ) : BddBelow (range (fun n => u n x)) :=
    ⟨l x, fun _ ⟨n, hn⟩ => hn ▸ (hbounds n).1 x⟩
  have hlim (x : ℤ) : Tendsto (fun n => u n x) atTop (𝓝 (F x)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le (fun n => hstep n x)) (lower x)
  refine ⟨F, fun x => le_ciInf (fun n => (hbounds n).1 x),
    fun x => (ciInf_le (lower x) 0).trans ((hbounds 0).2 x), ?_⟩
  funext x
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ y, ‖K x y * u n y‖ ≤ K x y * U y := by
    exact Eventually.of_forall (fun n y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK x y) ((hl y).trans ((hbounds n).1 y))) ]
      exact mul_le_mul_of_nonneg_left ((hbounds n).2 y) (hK x y))
  have h1 : Tendsto (fun n => applyKernel K (u n) x) atTop (𝓝 (applyKernel K F x)) :=
    tendsto_tsum_of_dominated_convergence (hU x)
      (fun y => (hlim y).const_mul (K x y)) hdom
  have h2 : Tendsto (fun n => u (n+1) x) atTop (𝓝 (F x)) :=
    (hlim x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-- The maximum principle for a strictly substochastic row kernel. If the
subharmonic comparison function is nonpositive off a finite set, it is
nonpositive everywhere. -/
theorem finite_comparison {K : ℤ → ℤ → ℝ} (hK : ∀ x y, 0 ≤ K x y)
    (hs : ∀ x, Summable (K x)) (hm : ∀ x, ∑' y, K x y < 1)
    {f : ℤ → ℝ} (hf : ∀ x, Summable (fun y => K x y * f y))
    (hsub : f ≤ applyKernel K f) (s : Finset ℤ) (hout : ∀ y ∉ s, f y ≤ 0) :
    ∀ x, f x ≤ 0 := by
  intro x
  by_contra! hx
  have hxs : x ∈ s := by_contra fun h => (not_le_of_gt hx) (hout x h)
  obtain ⟨z, hz, hmax⟩ := s.exists_max_image f ⟨x, hxs⟩
  have hp : 0 < f z := hx.trans_le (hmax x hxs)
  have hall (y : ℤ) : f y ≤ f z := by
    by_cases hy : y ∈ s
    · exact hmax y hy
    · exact (hout y hy).trans hp.le
  have ht := (hf z).tsum_le_tsum
    (fun y => mul_le_mul_of_nonneg_left (hall y) (hK z y)) ((hs z).mul_right (f z))
  rw [tsum_mul_right] at ht
  have hlt := mul_lt_mul_of_pos_right (hm z) hp
  have hle := hsub z
  unfold applyKernel at hle
  linarith

/-- Comparison at infinity relative to one nonnegative superharmonic
function. No uniform gap below one in the row masses is required. -/
theorem boundary_comparison {K : ℤ → ℤ → ℝ} {F G U : ℤ → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, Summable (K x))
    (hm : ∀ x, ∑' y, K x y < 1)
    (hF : ∀ x, Summable (fun y => K x y * F y))
    (hG : ∀ x, Summable (fun y => K x y * G y))
    (hU : ∀ x, Summable (fun y => K x y * U y))
    (hFsub : F ≤ applyKernel K F) (hGsup : applyKernel K G ≤ G)
    (hUsup : applyKernel K U ≤ U) (hUpos : ∀ y, 0 ≤ U y)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℤ, ∀ y ∉ s, F y - G y ≤ ε * U y) :
    F ≤ G := by
  intro x
  by_contra! hx
  let ε := (F x - G x) / (2 * (U x + 1))
  have hxU := hUpos x
  have he : 0 < ε := div_pos (sub_pos.mpr hx) (by positivity)
  obtain ⟨s, hsout⟩ := hfar ε he
  let w : ℤ → ℝ := fun y => F y - G y - U y * ε
  have hwterm (x y : ℤ) : K x y * w y =
      (K x y * F y - K x y * G y) - (K x y * U y) * ε := by dsimp [w]; ring
  have hws (a : ℤ) : Summable (fun y => K a y * w y) := by
    simp only [hwterm]
    exact ((hF a).sub (hG a)).sub ((hU a).mul_right ε)
  have hwb : w ≤ applyKernel K w := by
    intro a
    have ha := hFsub a
    have hb := hGsup a
    have hc := mul_le_mul_of_nonneg_right (hUsup a) he.le
    unfold applyKernel at *
    simp only [hwterm, ((hF a).sub (hG a)).tsum_sub ((hU a).mul_right ε),
      (hF a).tsum_sub (hG a), tsum_mul_right]
    dsimp [w]
    linarith
  have hz := finite_comparison hK hs hm hws hwb s (fun y hy => by
    have h := hsout y hy; dsimp [w]; linarith [mul_comm ε (U y)]) x
  have hden : (2 * (U x + 1)) ≠ 0 := by positivity
  have hid : ε * (2 * (U x + 1)) = F x - G x := div_mul_cancel₀ _ hden
  dsimp [w] at hz
  nlinarith [mul_nonneg he.le hxU]

/-- The harmonic profile is uniquely determined by the two-sided
normalization at infinity. The formulation with finite exceptional sets is
equivalent to relative decay on both ends of the integer lattice. -/
theorem harmonic_unique {K : ℤ → ℤ → ℝ} {F G U : ℤ → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, Summable (K x))
    (hm : ∀ x, ∑' y, K x y < 1)
    (hF : ∀ x, Summable (fun y => K x y * F y))
    (hG : ∀ x, Summable (fun y => K x y * G y))
    (hU : ∀ x, Summable (fun y => K x y * U y))
    (hFfix : applyKernel K F = F) (hGfix : applyKernel K G = G)
    (hUsup : applyKernel K U ≤ U) (hUpos : ∀ y, 0 ≤ U y)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℤ, ∀ y ∉ s, |F y - G y| ≤ ε * U y) :
    F = G := by
  apply le_antisymm
  · apply boundary_comparison hK hs hm hF hG hU hFfix.symm.le hGfix.le hUsup hUpos
    intro ε he
    obtain ⟨s, hh⟩ := hfar ε he
    exact ⟨s, fun y hy => (le_abs_self _).trans (hh y hy)⟩
  · apply boundary_comparison hK hs hm hG hF hU hGfix.symm.le hFfix.le hUsup hUpos
    intro ε he
    obtain ⟨s, hh⟩ := hfar ε he
    refine ⟨s, fun y hy => ?_⟩
    exact (le_abs_self _).trans ((abs_sub_comm (G y) (F y)) ▸ hh y hy)

end SeparableHarmonic

#print axioms SeparableHarmonic.harmonic_between
#print axioms SeparableHarmonic.harmonic_unique
