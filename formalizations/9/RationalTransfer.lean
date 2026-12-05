import Mathlib

/-! A two-transition finite automaton has an explicit rational generating
series. Its denominator is a polynomial determinant with constant term one.
Hrishikesh Huilgolkar. -/

namespace PatternChains
namespace RationalTransfer

open Matrix
open scoped Polynomial PowerSeries Matrix
variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def system (u v : S → S) : Matrix S S ℚ[X] := Matrix.of fun i j =>
  (if i = j then 1 else 0) - (if u i = j then Polynomial.X else 0) -
    (if v i = j then Polynomial.X else 0)

omit [Fintype S] in
theorem system_at_zero (u v : S → S) : (system u v).map (Polynomial.eval 0) = 1 := by
  ext i j
  by_cases h : i = j <;> by_cases h₁ : u i = j <;> by_cases h₂ : v i = j <;>
    simp_all [system, Matrix.map_apply, Matrix.one_apply]

theorem denominator_one (u v : S → S) : (system u v).det.eval 0 = 1 := by
  have h := (Polynomial.evalRingHom (0 : ℚ)).map_det (system u v)
  change (system u v).det.eval 0 = ((system u v).map (Polynomial.eval 0)).det at h
  rw [h, system_at_zero, Matrix.det_one]

def series (a : ℕ → S → ℕ) (s : S) : ℚ⟦X⟧ := PowerSeries.mk (fun i => (a i s : ℚ))

omit [Fintype S] [DecidableEq S] in
theorem equations (u v : S → S) (a : ℕ → S → ℕ)
    (rec : ∀ i s, a (i+1) s = a i (u s) + a i (v s)) (s : S) :
    series a s = PowerSeries.C (a 0 s : ℚ) +
      PowerSeries.X * series a (u s) + PowerSeries.X * series a (v s) := by
  ext i
  cases i with
  | zero => simp [series]
  | succ i =>
    simp only [map_add, series, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, zero_add, rec, Nat.cast_add]

abbrev inc : ℚ[X] →+* ℚ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom

noncomputable def initial (a : ℕ → S → ℕ) (s : S) : ℚ[X] := Polynomial.C (a 0 s : ℚ)

private theorem inc_ite (p : Prop) [Decidable p] (x : ℚ[X]) :
    inc (if p then x else 0) = if p then inc x else 0 := by split <;> simp

theorem matrix_equations (u v : S → S) (a : ℕ → S → ℕ)
    (rec : ∀ i s, a (i+1) s = a i (u s) + a i (v s)) :
    ((system u v).map inc) *ᵥ series a = fun i => inc (initial a i) := by
  funext i
  have h := equations u v a rec i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, system, Matrix.of_apply, map_sub, sub_mul,
    Finset.sum_sub_distrib, inc_ite, ite_mul, map_one, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  simp only [initial, inc, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  linear_combination h

/-- Explicit numerator and denominator for the ordinary generating series. -/
theorem determinant_formula (u v : S → S) (a : ℕ → S → ℕ)
    (rec : ∀ i s, a (i+1) s = a i (u s) + a i (v s)) (s : S) :
    inc (system u v).det * series a s =
      inc (((system u v).adjugate *ᵥ initial a) s) := by
  let M := system u v
  have h := matrix_equations u v a rec
  have hh := congrArg (fun z => ((M.map inc).adjugate *ᵥ z) s) h
  change (((M.map inc).adjugate) *ᵥ ((M.map inc) *ᵥ series a)) s =
    ((M.map inc).adjugate *ᵥ (inc ∘ initial a)) s at hh
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
  change (M.map inc).det * series a s = _ at hh
  have hd : inc M.det = (M.map inc).det := inc.map_det M
  have hj : M.adjugate.map inc = (M.map inc).adjugate := inc.map_adjugate M
  rw [← hd, ← hj] at hh
  exact hh.trans (inc.map_mulVec M.adjugate (initial a) s).symm

end RationalTransfer
end PatternChains
