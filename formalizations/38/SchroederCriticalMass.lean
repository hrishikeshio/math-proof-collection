import Mathlib

/-! Coefficient bounds for the critical Schröder size law in manuscript 38.
The Catalan coefficients are those of one minus the square root of one minus z.
Hrishikesh Huilgolkar, with AI assistance. -/

noncomputable section
namespace SeparableSize
open Finset

def radius : ℝ := 3-2*Real.sqrt 2

def atom : ℕ → ℝ
  | 0 => 0
  | n+1 => (catalan n : ℝ) / (2 * 4^n)

private def central (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n

private theorem central_step (n : ℕ) :
    2 * (n+1:ℝ) * central (n+1) = (2*n+1:ℝ) * central n := by
  have h : (n+1:ℝ) * ((n+1).centralBinom : ℝ) =
      2 * (2*n+1:ℝ) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [central, pow_succ]
  have he : (4:ℝ)^n ≠ 0 := by positivity
  field_simp
  linear_combination 2 * h

private theorem central_sq_bounds (n : ℕ) :
    1 ≤ (4*n+1:ℝ) * (central n)^2 ∧ (n+1:ℝ) * (central n)^2 ≤ 1 := by
  induction n with
  | zero => norm_num [central, Nat.centralBinom]
  | succ n ih =>
    have hs := congrArg (fun x : ℝ => x^2) (central_step n)
    change (2 * (n+1:ℝ) * central (n+1))^2 =
      ((2*n+1:ℝ) * central n)^2 at hs
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hpos : 0 < (2*(n+1:ℝ))^2 := by positivity
    push_cast
    constructor
    · apply le_of_mul_le_mul_left (a := (2*(n+1:ℝ))^2) _ hpos
      calc
        _ ≤ (2*(n+1:ℝ))^2 * ((4*n+1:ℝ) * (central n)^2) :=
          mul_le_mul_of_nonneg_left ih.1 hpos.le
        _ ≤ (4*((n:ℝ)+1)+1) * ((2*n+1:ℝ) * central n)^2 := by nlinarith [sq_nonneg (central n)]
        _ = _ := by rw [← hs]; ring
    · apply le_of_mul_le_mul_left (a := (2*(n+1:ℝ))^2) _ hpos
      calc
        _ = ((n:ℝ)+2) * ((2*n+1:ℝ) * central n)^2 := by rw [← hs]; ring
        _ ≤ (2*(n+1:ℝ))^2 * ((n+1:ℝ)*(central n)^2) := by
          nlinarith [mul_nonneg hn (sq_nonneg (central n)),sq_nonneg (central n)]
        _ ≤ _ := mul_le_mul_of_nonneg_left ih.2 hpos.le

private theorem atom_succ (n : ℕ) : atom (n+1) = central n / (2*(n+1:ℝ)) := by
  have h : (n+1:ℝ) * (catalan n:ℝ) = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  simp only [atom, central]
  field_simp
  linear_combination h

theorem atom_nonneg (n : ℕ) : 0 ≤ atom n := by
  cases n with
  | zero => exact le_rfl
  | succ n => dsimp [atom]; positivity

/-- A two-sided bound that holds at every positive size. -/
theorem atom_size_bounds {n : ℕ} (hn : 0 < n) :
    1/4 ≤ (n:ℝ)*Real.sqrt n*atom n ∧ (n:ℝ)*Real.sqrt n*atom n ≤ 1/2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := central_sq_bounds n
  have hroot := Real.sq_sqrt (show (0:ℝ) ≤ (n+1:ℝ) by positivity)
  have hnon : 0 ≤ Real.sqrt (n+1:ℝ)*central n := by unfold central; positivity
  have hs : (Real.sqrt (n+1:ℝ)*central n)^2 = (n+1:ℝ)*(central n)^2 := by rw [mul_pow,hroot]
  rw [atom_succ]
  push_cast
  have he : ((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1)*(central n / (2*((n:ℝ)+1))) =
      (Real.sqrt ((n:ℝ)+1)*central n)/2 := by field_simp
  rw [he]
  constructor
  · have low : (1/2:ℝ)^2 ≤ (Real.sqrt (n+1:ℝ)*central n)^2 := by
      rw [hs]; nlinarith [h.1,sq_nonneg (central n)]
    nlinarith
  · have high : (Real.sqrt (n+1:ℝ)*central n)^2 ≤ 1 := hs.trans_le h.2
    nlinarith

private theorem catalan_monotone : Monotone catalan := by
  apply monotone_nat_of_le_succ
  intro k
  rw [catalan_succ]
  have h := Finset.single_le_sum
    (f := fun i : Fin (k+1) => catalan i * catalan (k-i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (k+1)))
  simpa using h

private theorem atom_shift_bound (a j : ℕ) : atom a ≤ 4^j * atom (a+j) := by
  cases a with
  | zero => exact (mul_nonneg (by positivity) (atom_nonneg _))
  | succ a =>
    rw [Nat.succ_add]
    simp only [atom, pow_add]
    have he : (4:ℝ)^j ≠ 0 := by positivity
    have h : (catalan a : ℝ) ≤ catalan (a+j) := by
      exact_mod_cast catalan_monotone (Nat.le_add_right a j)
    have e : (4:ℝ)^j * ((catalan (a+j):ℝ) / (2*(4^a * 4^j))) =
        (catalan (a+j):ℝ) / (2*4^a) := by field_simp
    rw [e]
    gcongr

theorem radius_bounds : 0 < radius ∧ radius < 1/5 := by
  unfold radius
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_nonneg 2]

private theorem atom_le_half (j : ℕ) : atom j ≤ 1/2 := by
  by_cases h : j = 0
  · norm_num [h,atom]
  have hj : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hs : 1 ≤ Real.sqrt (j:ℝ) := by
    exact Real.one_le_sqrt.mpr hj
  have hw : (1:ℝ) ≤ (j:ℝ)*Real.sqrt j := one_le_mul_of_one_le_of_one_le hj hs
  exact (le_mul_of_one_le_left (atom_nonneg j) hw).trans (atom_size_bounds (by omega : 0 < j)).2

/-- The second square-root factor contributes a uniformly small convolution. -/
theorem convolution_bounds (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.Ioo 0 n, (radius^2)^j * atom j * atom (n-j) ∧
    ∑ j ∈ Finset.Ioo 0 n, (radius^2)^j * atom j * atom (n-j) ≤ (2/3) * atom n := by
  have ht : 4*radius^2 ≤ 1/4 := by
    nlinarith [radius_bounds.1, radius_bounds.2,
      mul_nonneg radius_bounds.1.le (sub_nonneg.mpr radius_bounds.2.le)]
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by positivity) (atom_nonneg j)) (atom_nonneg _)
  · calc
      _ ≤ ∑ j ∈ Finset.Ioo 0 n, (1/4:ℝ)^j * ((1/2)*atom n) := by
        apply sum_le_sum
        intro j hj
        have hjn := (Finset.mem_Ioo.mp hj).2.le
        have shift := atom_shift_bound (n-j) j
        rw [Nat.sub_add_cancel hjn] at shift
        calc
          _ ≤ (radius^2)^j * (1/2) * (4^j * atom n) := by
            gcongr
            · exact atom_nonneg _
            · exact atom_le_half _
          _ = (4*radius^2)^j * ((1/2)*atom n) := by rw [mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht _)
            (mul_nonneg (by norm_num) (atom_nonneg n))
      _ ≤ ∑ j ∈ Finset.range n, (1/4:ℝ)^j * ((1/2)*atom n) := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun j hj => mem_range.mpr (mem_Ioo.mp hj).2
        · exact fun j _ _ => mul_nonneg (by positivity) (mul_nonneg (by norm_num) (atom_nonneg n))
      _ ≤ _ := by
        rw [← sum_mul, geom_sum_eq (by norm_num : (1/4:ℝ) ≠ 1)]
        have hp : 0 ≤ (1/4:ℝ)^n := by positivity
        have hb : ((1/4:ℝ)^n-1)/(1/4-1) ≤ 4/3 := by
          rw [show ((1/4:ℝ)^n-1)/(1/4-1) = 4/3 - (4/3)*(1/4:ℝ)^n by ring]
          linarith only [hp]
        calc
          _ ≤ (4/3:ℝ)*((1/2)*atom n) := mul_le_mul_of_nonneg_right hb
            (mul_nonneg (by norm_num) (atom_nonneg n))
          _ = _ := by ring

end SeparableSize
