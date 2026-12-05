import SchroederOccupationMoments

/-! Several distinguished children of a direct node with independent critical trees. -/
noncomputable section
open scoped ENNReal BigOperators
namespace SeparableSource.SchroederChildren

/-- Choose the marked children in left-to-right order. Each chosen child
contributes the power specified in the corresponding entry of `orders`. -/
def markedProduct {α : Type*} (w y : α → ℝ≥0∞) (orders : List ℕ) : List α → ℝ≥0∞
  | [] => if orders = [] then 1 else 0
  | a :: rest => w a * markedProduct w y orders rest +
      match orders with
      | [] => 0
      | r :: rs => w a * y a ^ r * markedProduct w y rs rest

def orderMoments {α : Type*} (w y : α → ℝ≥0∞) (rs : List ℕ) : ℝ≥0∞ :=
  (rs.map (fun r => ∑' a, w a * y a ^ r)).prod

/-- The sum of ordered selections of k marked children is binomial(n,k)
times the product of the single-child moments, even with infinite moments. -/
theorem marked_children_fixed {α : Type*} (w y : α → ℝ≥0∞) (hw : (∑' a,w a)=1)
    (n : ℕ) (orders : List ℕ) :
    (∑' f : Fin n → α, markedProduct w y orders (List.ofFn f)) =
      (n.choose orders.length : ℝ≥0∞)*orderMoments w y orders := by
  classical
  induction n generalizing orders with
  | zero =>
    cases orders <;> simp [markedProduct,orderMoments,tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).tsum_eq]
    cases orders with
    | nil =>
      simp_rw [List.ofFn_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,markedProduct,add_zero]
      rw [tsum_pair_weight w (fun f : Fin n → α => markedProduct w y [] (List.ofFn f)),hw,one_mul,ih]
      simp
    | cons r rs =>
      simp_rw [List.ofFn_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,markedProduct]
      rw [ENNReal.tsum_add,tsum_pair_weight w (fun f : Fin n → α => markedProduct w y (r::rs) (List.ofFn f)),
        tsum_pair_weight (fun a => w a*y a^r) (fun f : Fin n → α => markedProduct w y rs (List.ofFn f)),
        hw,one_mul,ih,ih]
      simp only [orderMoments,List.map_cons,List.prod_cons,List.length_cons,Nat.choose_succ_succ,Nat.cast_add]
      ring

theorem critical_arity_coefficient {s : ℝ} (hs : 0<s) (hs' : s<1) (k : ℕ) (hk : 1≤k) :
    (∑' j : ℕ, ((j+k).choose k : ℝ)*s^(j+k-1)) = s^(k-1)/(1-s)^(k+1) := by
  have he (j : ℕ) : j+k-1 = j+(k-1) := by omega
  simp_rw [he,pow_add,← mul_assoc,tsum_mul_right]
  rw [tsum_choose_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_eq_abs,abs_of_pos hs] using hs')]
  ring

def actualChildWeight (t : FittingTree false) : ℝ≥0∞ := ENNReal.ofReal (boltzmannTreeWeight t)
def actualChildHits (x : ℤ) (t : FittingTree false) : ℝ≥0∞ := diagonalPointCount t.1.2.toPerm x

theorem actualChildWeight_normalized : (∑' t, actualChildWeight t) = 1 := by
  have hR : 0≤SchroederAtoms.radius := SeparableSize.radius_bounds.1.le
  have hs : 0 < SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),Real.sqrt_nonneg 2]
  simp only [actualChildWeight,boltzmannTreeWeight,ENNReal.ofReal_div_of_pos hs,ENNReal.ofReal_pow hR]
  rw [show (∑' t : FittingTree false, ENNReal.ofReal SchroederAtoms.radius ^ t.1.1 /
        ENNReal.ofReal SchroederAtoms.criticalMass) =
      (∑' t : FittingTree false, ENNReal.ofReal SchroederAtoms.radius ^ t.1.1) /
        ENNReal.ofReal SchroederAtoms.criticalMass by simp only [div_eq_mul_inv,ENNReal.tsum_mul_right],
      tsum_fittingTree_weight false]
  exact ENNReal.div_self (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top

theorem marked_actual_children (n : ℕ) (orders : List ℕ) (x : ℤ) :
    (∑' f : Fin n → FittingTree false, markedProduct actualChildWeight (actualChildHits x) orders (List.ofFn f)) =
      (n.choose orders.length : ℝ≥0∞) * orderMoments actualChildWeight (actualChildHits x) orders :=
  marked_children_fixed _ _ actualChildWeight_normalized _ _

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.marked_actual_children
#print axioms SeparableSource.SchroederChildren.critical_arity_coefficient
