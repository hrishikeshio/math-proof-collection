import SchroederMarkedChildren

/-! Pointwise splitting of the first four powers among distinct ordered children. -/
noncomputable section
open scoped ENNReal BigOperators
namespace SeparableSource.SchroederChildren

def selection (rs : List ℕ) : List ℕ → ℕ
  | [] => if rs=[] then 1 else 0
  | y::ys => selection rs ys + match rs with
      | [] => 0
      | r::tail => y^r * selection tail ys

@[simp] theorem selection_empty (ys : List ℕ) : selection [] ys = 1 := by
  induction ys <;> simp [selection, *]

def splitTwo (ys : List ℕ) := 2*selection [1,1] ys
def splitThree (ys : List ℕ) := 3*(selection [1,2] ys + selection [2,1] ys) + 6*selection [1,1,1] ys
def splitFour (ys : List ℕ) :=
  4*(selection [1,3] ys + selection [3,1] ys) + 6*selection [2,2] ys +
  12*(selection [1,1,2] ys + selection [1,2,1] ys + selection [2,1,1] ys) +
  24*selection [1,1,1,1] ys

theorem direct_power_splits (ys : List ℕ) :
    ys.sum = selection [1] ys ∧
    ys.sum^2 = selection [2] ys + splitTwo ys ∧
    ys.sum^3 = selection [3] ys + splitThree ys ∧
    ys.sum^4 = selection [4] ys + splitFour ys := by
  induction ys with
  | nil => decide
  | cons a ys ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    simp only [splitTwo,splitThree,splitFour] at *
    simp only [List.sum_cons,selection,selection_empty,pow_one,mul_one]
    refine ⟨by rw [h₁]; omega, ?_, ?_, ?_⟩
    · rw [add_sq,h₂,h₁]
      ring
    · rw [show (a+ys.sum)^3=a^3+3*a^2*ys.sum+3*a*ys.sum^2+ys.sum^3 by ring,h₃,h₂,h₁]
      ring
    · rw [show (a+ys.sum)^4=a^4+4*a^3*ys.sum+6*a^2*ys.sum^2+4*a*ys.sum^3+ys.sum^4 by ring,h₄,h₃,h₂,h₁]
      ring

theorem selection_one_order (r : ℕ) (ys : List ℕ) :
    selection [r] ys = (ys.map (fun y => y^r)).sum := by
  induction ys with
  | nil => simp [selection]
  | cons a ys ih => simp only [selection,selection_empty,mul_one,ih,List.map_cons,List.sum_cons]; omega

theorem markedProduct_eq_selection {α : Type*} (w : α → ℝ≥0∞) (y : α → ℕ) (rs : List ℕ) (ts : List α) :
    markedProduct w (fun t => (y t:ℝ≥0∞)) rs ts =
      (ts.map w).prod*(selection rs (ts.map y):ℝ≥0∞) := by
  induction ts generalizing rs with
  | nil => cases rs <;> simp [markedProduct,selection]
  | cons a ts ih =>
    cases rs with
    | nil => simp [markedProduct,ih]
    | cons r rs =>
      simp only [markedProduct,ih,List.map_cons,List.prod_cons,selection,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
      ring

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.direct_power_splits
#print axioms SeparableSource.SchroederChildren.markedProduct_eq_selection
