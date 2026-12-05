import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Function

/-! The folded phases are a set of ordinary V graphs and their vertical reflections.
We identify their union, including the turning points, with two integer-diagonal grids. -/
namespace Slicing
open Set

def width (N : ℕ) : ℝ := 2*N

def valley (i : ℤ) (t : ℝ) : ℝ := |t-2*i|

def peak (N : ℕ) (i : ℤ) (t : ℝ) : ℝ := width N-valley i t

def rawGraph (N : ℕ) (t y : ℝ) : Prop :=
  ∃ i : ℤ, 1 ≤ i ∧ i ≤ N ∧ (y=valley i t ∨ y=peak N i t)

def diagonals (t y : ℝ) : Prop := ∃ k : ℤ, t+y=2*k ∨ t-y=2*k

theorem raw_bounds {N : ℕ} {i : ℤ} (hi : 1 ≤ i) (hi' : i ≤ N) {t : ℝ}
    (ht : 1/2 ≤ t) (ht' : t ≤ width N+1/2) :
    0 ≤ valley i t ∧ valley i t < width N := by
  have ha : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hb : (i:ℝ) ≤ N := by exact_mod_cast hi'
  unfold valley width at *; exact ⟨abs_nonneg _,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem raw_iff_diagonals {N : ℕ} {t y : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ width N+1/2)
    (hy : 0 ≤ y) (hy' : y ≤ width N) : rawGraph N t y ↔ diagonals t y := by
  unfold width at *
  constructor
  · rintro ⟨i,_,_,(rfl|rfl)⟩
    · unfold valley; rcases le_total 0 (t-2*i) with h|h
      · exact ⟨i,Or.inr (by rw [abs_of_nonneg h]; ring)⟩
      · exact ⟨i,Or.inl (by rw [abs_of_nonpos h]; ring)⟩
    · unfold peak width valley; rcases le_total 0 (t-2*i) with h|h
      · exact ⟨(N:ℤ)+i,Or.inl (by rw [abs_of_nonneg h]; push_cast; ring)⟩
      · exact ⟨i-(N:ℤ),Or.inr (by rw [abs_of_nonpos h]; push_cast; ring)⟩
  · rintro ⟨k,h|h⟩
    · have hpos : 0 < (k:ℝ) := by linarith
      have hk : 1 ≤ k := by
        have : (0:ℤ)<k := by exact_mod_cast hpos
        omega
      have hsmall : k<2*(N:ℤ)+1 := by exact_mod_cast (show (k:ℝ)<2*(N:ℝ)+1 by linarith)
      by_cases hn : k ≤ N
      · refine ⟨k,hk,hn,Or.inl ?_⟩; unfold valley; rw [abs_of_nonpos (by linarith : t-2*k ≤ 0)]; linarith
      · refine ⟨k-N,by omega,by omega,Or.inr ?_⟩; unfold peak width valley
        push_cast; rw [abs_of_nonneg (by linarith : 0 ≤ t-2*((k:ℝ)-N))]; linarith
    · have hn : k<(N:ℤ)+1 := by exact_mod_cast (show (k:ℝ)<(N:ℝ)+1 by linarith)
      have hbig : -(N:ℤ)<k := by exact_mod_cast (show -(N:ℝ)<(k:ℝ) by linarith)
      by_cases hk : 1 ≤ k
      · refine ⟨k,hk,by omega,Or.inl ?_⟩; unfold valley
        rw [abs_of_nonneg (by linarith : 0 ≤ t-2*k)]; linarith
      · refine ⟨k+N,by omega,by omega,Or.inr ?_⟩; unfold peak width valley
        push_cast; rw [abs_of_nonpos (by linarith : t-2*((k:ℝ)+N) ≤ 0)]; linarith

/-! The lower and upper envelopes are continuous even at simultaneous collisions. -/
noncomputable def low (t : ℝ) := ‖(t : AddCircle (2:ℝ))‖
noncomputable def high (N : ℕ) (t : ℝ) := width N-low t

theorem low_cont : Continuous low := continuous_norm.comp (AddCircle.continuous_mk' _)
theorem high_cont (N : ℕ) : Continuous (high N) := continuous_const.sub low_cont
theorem low_range (t : ℝ) : 0 ≤ low t ∧ low t ≤ 1 :=
  ⟨norm_nonneg _,by have h := AddCircle.norm_le_half_period (2:ℝ) (x:=(t:AddCircle (2:ℝ))) (by norm_num); norm_num at h; exact h⟩

private theorem low_formula (t : ℝ) : low t = 2*|t/2-round (t/2)| := by
  rw [low,AddCircle.norm_eq' (2:ℝ) (by norm_num : (0:ℝ)<2)]; congr 2; ring_nf

theorem low_grid (t : ℝ) : diagonals t (low t) := by
  refine ⟨round (t/2),?_⟩
  rw [low_formula]
  rcases le_total 0 (t/2-(round (t/2):ℝ)) with h|h
  · right; rw [abs_of_nonneg h]; ring
  · left; rw [abs_of_nonpos h]; ring

theorem low_of_grid {t y : ℝ} (hy : 0 ≤ y) (h : diagonals t y) : low t ≤ y := by
  obtain ⟨k,h|h⟩ := h
  · rw [low_formula]; have hh := round_le (t/2) k
    rw [abs_of_nonpos (by linarith : t/2-(k:ℝ) ≤ 0)] at hh; linarith
  · rw [low_formula]; have hh := round_le (t/2) k
    rw [abs_of_nonneg (by linarith : 0 ≤ t/2-(k:ℝ))] at hh; linarith

theorem raw_reflect {N : ℕ} {t y : ℝ} (h : rawGraph N t y) : rawGraph N t (width N-y) := by
  rcases h with ⟨i,hi,hi',h|h⟩
  · exact ⟨i,hi,hi',Or.inr (by rw [h,peak])⟩
  · exact ⟨i,hi,hi',Or.inl (by rw [h,peak]; ring)⟩

theorem raw_between {N : ℕ} {t y : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ width N+1/2)
    (h : rawGraph N t y) : low t ≤ y ∧ y ≤ high N t := by
  have aux : ∀ z, rawGraph N t z → low t ≤ z := by
    intro z hz
    obtain ⟨i,hi,hi',hc⟩ := hz
    have hh := raw_bounds hi hi' ht ht'
    have ha' := hh.1; have hb' := hh.2
    obtain ⟨ha,hb⟩ : 0 ≤ z ∧ z ≤ width N := by
      rcases hc with rfl|rfl
      · exact ⟨ha',hb'.le⟩
      · unfold peak; constructor <;> linarith
    exact low_of_grid ha ((raw_iff_diagonals ht ht' ha hb).mp ⟨i,hi,hi',hc⟩)
  exact ⟨aux _ h,by unfold high; linarith [aux _ (raw_reflect h)]⟩

end Slicing

