import Mathlib

/-! Numerical transfer used by the construction of permutation classes for
Vatter's question. The digit lemma gives all real weights, including both
endpoints, for any overlapping geometric alphabet. -/

noncomputable section
namespace VatterWeight

open Filter
open scoped Topology BigOperators

private def digit (M : ℕ) (x : ℝ) : ℕ := min M ⌊x⌋₊

private theorem step {M : ℕ} {z x : ℝ} (hz : 0<z) (hz' : z<1)
    (hover : 1 ≤ z*((M:ℝ)/(1-z))) (hx : 0 ≤ x ∧ x ≤ (M:ℝ)/(1-z)) :
    0 ≤ (x-digit M x)/z ∧ (x-digit M x)/z ≤ (M:ℝ)/(1-z) := by
  have hfloor := Nat.floor_le hx.1
  have hM : (digit M x:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast min_le_right M ⌊x⌋₊
  refine ⟨div_nonneg (by linarith) hz.le,(div_le_iff₀ hz).mpr ?_⟩
  by_cases h : M ≤ ⌊x⌋₊
  · rw [digit,min_eq_left h]
    have he : (M:ℝ)/(1-z) - M = ((M:ℝ)/(1-z))*z := by
      field_simp [sub_ne_zero.mpr hz'.ne']
      ring
    linarith [hx.2]
  · rw [digit,min_eq_right (by omega)]
    have hh := Nat.lt_floor_add_one x
    linarith

/-- All values in the closed digit interval occur as convergent noninteger-base expansions. -/
theorem geometric_digits {M : ℕ} {z x : ℝ} (hz : 0<z) (hz' : z<1)
    (hover : 1 ≤ z*((M:ℝ)/(1-z))) (hx : x ∈ Set.Icc 0 ((M:ℝ)/(1-z))) :
    ∃ d : ℕ → ℕ, (∀ n, d n ≤ M) ∧ HasSum (fun n => (d n:ℝ)*z^n) x := by
  let r : ℕ → ℝ := Nat.rec x (fun _ y => (y-digit M y)/z)
  have hrec (n : ℕ) : r (n+1)=(r n-digit M (r n))/z := rfl
  have hr (n : ℕ) : 0 ≤ r n ∧ r n ≤ (M:ℝ)/(1-z) := by
    induction n with
    | zero => exact hx
    | succ n ih => exact step hz hz' hover ih
  refine ⟨fun n => digit M (r n),fun _ => min_le_left _ _,?_⟩
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, (digit M (r i):ℝ)*z^i) = x-z^n*r n := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ,hrec]
      field_simp
      ring
  have hlim : Tendsto (fun n : ℕ => z^n*r n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => mul_nonneg (pow_nonneg hz.le n) (hr n).1)
      (fun n => mul_le_mul_of_nonneg_left (hr n).2 (pow_nonneg hz.le n))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz').mul_const ((M:ℝ)/(1-z))
  have hs : Summable (fun i => (digit M (r i):ℝ)*z^i) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((summable_geometric_of_lt_one hz.le hz').mul_left (M:ℝ))
    intro i
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz.le i)
    exact_mod_cast (min_le_left M ⌊r i⌋₊)
  have ht := (tendsto_const_nhds (x:=x)).sub hlim
  rw [sub_zero] at ht
  have ht' : Tendsto (fun n => ∑ i ∈ Finset.range n, (digit M (r i):ℝ)*z^i) atTop (𝓝 x) := by
    simpa only [hsum] using ht
  exact hs.hasSum_iff_tendsto_nat.mpr ht'

/-- Summing the limiting contributions of fixed left-component sizes is
justified by a single summable majorant, even when short decompositions
have collisions. The two sequences can be total counts and derangement
counts divided by the same exponential factor. -/
theorem transfer {a good : ℕ → ℝ} {total moving : ℕ → ℕ → ℝ} {bound : ℕ → ℝ}
    (hs : Summable bound)
    (ht : ∀ k, Tendsto (fun n => total n k) atTop (𝓝 (a k)))
    (hm : ∀ k, Tendsto (fun n => moving n k) atTop (𝓝 (good k)))
    (bt : ∀ᶠ n in atTop, ∀ k, ‖total n k‖ ≤ bound k)
    (bm : ∀ᶠ n in atTop, ∀ k, ‖moving n k‖ ≤ bound k)
    (hpos : (∑' k, a k) ≠ 0) :
    Tendsto (fun n => (∑' k, moving n k)/(∑' k, total n k)) atTop
      (𝓝 ((∑' k, good k)/(∑' k, a k))) :=
  (tendsto_tsum_of_dominated_convergence hs hm bm).div
    (tendsto_tsum_of_dominated_convergence hs ht bt) hpos

/-- A tunable set of left components exhausts all weights above the initial
baseline if finitely many arbitrary components fill the gaps between
successive cutoffs, and the remaining geometric digits overlap. -/
theorem tune {M : ℕ} {z : ℝ} (hz : 0<z) (hz' : z<1)
    (hover : 1 ≤ z*((M:ℝ)/(1-z))) (B : ℕ → ℝ) (supply : ℕ → ℕ)
    (next : ∀ n, B (n+1) = B n+(supply n:ℝ)*z^n)
    (unbounded : Tendsto B atTop atTop) {x : ℝ} (hx : B 0 ≤ x) :
    ∃ n k : ℕ, k ≤ supply n ∧ ∃ d : ℕ → ℕ, (∀ i, d i ≤ M) ∧
      x = B n + (k:ℝ)*z^n + ∑' i, (d i:ℝ)*z^(n+1+i) := by
  have hex : ∃ n : ℕ, x<B n := ((unbounded.eventually_gt_atTop x).exists)
  have hn : 0<Nat.find hex := by
    by_contra! he
    have heq : Nat.find hex=0 := by omega
    have h := Nat.find_spec hex
    rw [heq] at h
    linarith
  let n := Nat.find hex-1
  have hn1 : n+1=Nat.find hex := by dsimp [n]; omega
  have hlo : B n ≤ x := le_of_not_gt (Nat.find_min hex (show n<Nat.find hex by omega))
  have hhi : x < B (n+1) := hn1 ▸ Nat.find_spec hex
  let y := (x-B n)/z^n
  have zp : 0<z^n := pow_pos hz _
  have yn : 0 ≤ y := div_nonneg (sub_nonneg.mpr hlo) zp.le
  have yu : y < supply n := by
    rw [next] at hhi
    exact (div_lt_iff₀ zp).mpr (by linarith)
  let k := ⌊y⌋₊
  have hk : (k:ℝ) ≤ y := Nat.floor_le yn
  have hk' : y < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hM : (y-k)/z ∈ Set.Icc 0 ((M:ℝ)/(1-z)) := by
    refine ⟨div_nonneg (by linarith) hz.le, (div_le_iff₀ hz).mpr ?_⟩
    linarith
  obtain ⟨d,hd,hs⟩ := geometric_digits hz hz' hover hM
  refine ⟨n,k,?_,d,hd,?_⟩
  · exact_mod_cast (show (k:ℝ) ≤ supply n by linarith)
  · have hpow : (∑' i, (d i:ℝ)*z^(n+1+i)) = (∑' i, (d i:ℝ)*z^i)*z^(n+1) := by
      rw [← tsum_mul_right]
      congr 1
      funext i
      rw [pow_add]
      ring
    rw [hpow,hs.tsum_eq,pow_succ]
    dsimp [y]
    field_simp
    ring

end VatterWeight

#print axioms VatterWeight.geometric_digits
