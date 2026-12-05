import SchroederSizeBounds

/-!
# Uniform size ratios for critical Schröder trees

The completion probabilities of a finite spine record require a ratio of
counts at two nearby sizes. The differential equation gives direct bounds
at every pair of sizes without a remainder term from singularity analysis.
-/

noncomputable section
namespace SeparableSize
open PowerSeries

private abbrev PS := PowerSeries ℝ
private def root : PS := 1-X-2*((PowerSeries.mk fun n => (Nat.largeSchroder n : ℝ))*X)
private theorem root_sq : root^2 = (1:PS) - 6*X + X^2 := largeSchroder_discriminant

private theorem root_coeff (n : ℕ) :
    coeff (n+2) root = -4*(Nat.smallSchroder (n+2):ℝ) := by
  have h : 2*(Nat.smallSchroder (n+2):ℝ) = (Nat.largeSchroder (n+1):ℝ) := by
    exact_mod_cast Nat.two_mul_smallSchroder_succ (Nat.succ_ne_zero n)
  unfold root
  rw [show (2:PS) = C (2:ℝ) from (map_ofNat C 2).symm, map_sub, map_sub, coeff_one, coeff_X,
    if_neg (by omega), if_neg (by omega), coeff_C_mul, coeff_succ_mul_X, coeff_mk]
  linarith

private theorem root_diffeq :
    derivative ℝ root - 6*((derivative ℝ root)*X) + ((derivative ℝ root)*X)*X =
      root*X - 3*root := by
  have h := congrArg (derivative ℝ) root_sq
  have h6 : (6:PS) = C (6:ℝ) := (map_ofNat C 6).symm
  simp only [derivative_pow, map_add, map_sub, derivative_one, h6, Derivation.leibniz,
    derivative_C, derivative_X, smul_eq_mul, mul_one, mul_zero, add_zero] at h
  calc
    _ = (derivative ℝ root) * root^2 := by rw [root_sq]; ring
    _ = _ := by
      apply mul_left_cancel₀ (show (2:PS) ≠ 0 by
        intro hz
        have h₀ : C (2:ℝ) = C (0:ℝ) := by simpa only [map_ofNat, map_zero] using hz
        exact (by norm_num : (2:ℝ) ≠ 0) (C_injective h₀))
      rw [← h6] at h
      norm_num at h
      linear_combination root * h

private theorem three_term (n : ℕ) :
    (n+4:ℝ)*(Nat.smallSchroder (n+4):ℝ) =
      (6*n+15:ℝ)*(Nat.smallSchroder (n+3):ℝ) - (n+1:ℝ)*(Nat.smallSchroder (n+2):ℝ) := by
  have h := congrArg (coeff (n+3)) root_diffeq
  simp only [map_add, map_sub, show (6:PS)=C (6:ℝ) from (map_ofNat C 6).symm,
    show (3:PS)=C (3:ℝ) from (map_ofNat C 3).symm, coeff_C_mul, coeff_succ_mul_X, coeff_derivative,
    root_coeff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
  linarith

def sizeWeight (n : ℕ) : ℝ := (Nat.smallSchroder n : ℝ) * radius ^ n

private theorem sizeWeight_nonneg (n : ℕ) : 0 ≤ sizeWeight n :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg radius_bounds.1.le _)

private theorem scaled_three_term (n : ℕ) :
    (n+4:ℝ)*sizeWeight (n+4) =
      (6*n+15:ℝ)*radius*sizeWeight (n+3) - (n+1:ℝ)*radius^2*sizeWeight (n+2) := by
  unfold sizeWeight
  have h := congrArg (· * radius^(n+4)) (three_term n)
  simpa only [pow_add] using (by convert h using 1 <;> simp only [pow_add] <;> ring)

private theorem radius_quadratic : radius^2 = 6*radius-1 := by
  unfold radius
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]

theorem sizeWeight_step (n : ℕ) :
    sizeWeight (n+3) ≤ sizeWeight (n+2) ∧
    (n+1:ℝ)*sizeWeight (n+2) ≤ (n+3:ℝ)*sizeWeight (n+3) := by
  induction n with
  | zero =>
    have s2 : Nat.smallSchroder 2 = 1 := by
      have h := Nat.two_mul_smallSchroder_succ (n := 1) (by decide)
      simp at h
      omega
    have s3 : Nat.smallSchroder 3 = 3 := by
      have h := Nat.two_mul_smallSchroder_succ (n := 2) (by decide)
      simp at h
      omega
    have hr : 1/9 < radius := by
      unfold radius
      nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), Real.sqrt_nonneg 2]
    norm_num [sizeWeight,s2,s3]
    constructor
    · nlinarith [mul_nonneg (sq_nonneg radius) (sub_nonneg.mpr radius_bounds.2.le)]
    · nlinarith [mul_nonneg (sq_nonneg radius) (sub_nonneg.mpr hr.le)]
  | succ n ih =>
    have e := scaled_three_term n
    have h₀ := sizeWeight_nonneg (n+3)
    have he : (6*n+15:ℝ)*radius - (n+1:ℝ)*radius^2 = n+1+9*radius := by
      rw [radius_quadratic]; ring
    have he' : (6*n+15:ℝ)*radius - (n+3:ℝ)*radius^2 = n+1+9*radius-2*radius^2 := by
      rw [radius_quadratic]; ring
    push_cast
    change sizeWeight (n+4) ≤ sizeWeight (n+3) ∧
      ((n:ℝ)+1+1)*sizeWeight (n+3) ≤ ((n:ℝ)+1+3)*sizeWeight (n+4)
    rw [show (n:ℝ)+1+3=n+4 by ring]
    constructor
    · apply le_of_mul_le_mul_left (a := (n+4:ℝ)) _ (by positivity)
      calc
        _ = _ := e
        _ ≤ ((6*n+15:ℝ)*radius - (n+1:ℝ)*radius^2)*sizeWeight (n+3) := by
          nlinarith only [mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ (n+1:ℝ)*radius^2 by positivity)]
        _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_right (by linarith [radius_bounds.2]) h₀
    · have hd := mul_le_mul_of_nonneg_left ih.2 (sq_nonneg radius)
      have hc : 1 ≤ 9*radius-2*radius^2 := by rw [radius_quadratic]; linarith [radius_bounds.2]
      calc
        _ ≤ ((6*n+15:ℝ)*radius - (n+3:ℝ)*radius^2)*sizeWeight (n+3) := by
          rw [he']; exact mul_le_mul_of_nonneg_right (by linarith) h₀
        _ ≤ _ := by rw [e]; nlinarith only [hd]

/-- This controls the likelihood ratio of a finite completion of size m
against the critical infinite record when the original size is n. -/
theorem sizeWeight_compare {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    sizeWeight n ≤ sizeWeight m ∧
    (m:ℝ)*(m-1:ℝ)*sizeWeight m ≤ (n:ℝ)*(n-1:ℝ)*sizeWeight n := by
  have hdown : Antitone (fun k : ℕ => sizeWeight (k+2)) :=
    antitone_nat_of_succ_le (fun k => (sizeWeight_step k).1)
  have hup : Monotone (fun k : ℕ => (k+2:ℝ)*(k+1:ℝ)*sizeWeight (k+2)) := by
    apply monotone_nat_of_le_succ
    intro k
    have hs := mul_le_mul_of_nonneg_left (sizeWeight_step k).2 (by positivity : 0 ≤ (k+2:ℝ))
    push_cast
    nlinarith only [hs]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, m = a+2 := ⟨m-2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, n = b+2 := ⟨n-2, by omega⟩
  subst m; subst n
  have hab : a ≤ b := by omega
  refine ⟨hdown hab, ?_⟩
  have h := hup hab
  dsimp only at h
  push_cast
  linarith only [h]

theorem sizeWeight_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sizeWeight n := by
  have h := (smallSchroder_size_bounds hn).1
  change 1/48 ≤ (n:ℝ)*Real.sqrt n*sizeWeight n at h
  by_contra! neg
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ)*Real.sqrt n by positivity) neg]

theorem sizeWeight_ratio {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    1 ≤ sizeWeight m / sizeWeight n ∧
    sizeWeight m / sizeWeight n ≤ (n:ℝ)*(n-1:ℝ)/((m:ℝ)*(m-1:ℝ)) := by
  have h := sizeWeight_compare hm hmn
  have hpos := sizeWeight_pos (hm.trans hmn)
  have hm' : (1:ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hmp : 0 < (m:ℝ)*(m-1:ℝ) := mul_pos (by linarith) (by linarith)
  refine ⟨(le_div_iff₀ hpos).2 (by simpa using h.1), (div_le_div_iff₀ hpos hmp).2 ?_⟩
  linarith only [h.2]

end SeparableSize

#print axioms SeparableSize.sizeWeight_ratio
