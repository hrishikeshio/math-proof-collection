import BoxStability
import IntegerLift

/-! # A counterexample to the integer joint-equidistribution conjecture of John C -/
noncomputable section
namespace JointRatios
open Filter Finset
open scoped Topology BigOperators Classical

/-- Every origin-anchored rectangle of the unit square has its area as limiting frequency.
The half-open convention includes fractional part zero. -/
def jointUniform (u v : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
    Tendsto (avg (fun n => hit a (u n)*hit b (v n))) atTop (𝓝 (a*b))

private theorem rational_cuts {x δ : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) :
    ∃ l h : Cut, threshold l ≤ x ∧ x ≤ threshold h ∧ x-δ < threshold l ∧ threshold h < x+δ := by
  rcases hx with ⟨hx0,hx1⟩
  rcases hx0.eq_or_lt with he|h0
  · subst x; exact ⟨⟨0,by norm_num⟩,⟨0,by norm_num⟩,by simp [threshold]; linarith⟩
  rcases hx1.eq_or_lt with he|h1
  · subst x; exact ⟨⟨1,by norm_num⟩,⟨1,by norm_num⟩,by simp [threshold]; linarith⟩
  obtain ⟨l,hl₀,hlx⟩ := exists_rat_btwn (max_lt h0 (by linarith : x-δ<x))
  obtain ⟨h,hxh,hh₁⟩ := exists_rat_btwn (lt_min h1 (by linarith : x<x+δ))
  have hl0 : (0:ℝ) ≤ l := (le_max_left ..).trans hl₀.le
  have hl1 : (l:ℝ) ≤ 1 := hlx.le.trans hx1
  have hh0 : (0:ℝ) ≤ h := hx0.trans hxh.le
  have hh1 : (h:ℝ) ≤ 1 := hh₁.le.trans (min_le_left ..)
  exact ⟨⟨l,by exact_mod_cast And.intro hl0 hl1⟩,⟨h,by exact_mod_cast And.intro hh0 hh1⟩,
    hlx.le,hxh.le,lt_of_le_of_lt (le_max_right ..) hl₀,hh₁.trans_le (min_le_right ..)⟩

theorem jointUniform_of_rationalBoxes {u v : ℕ → ℝ} (h : rationalBoxes u v) : jointUniform u v := by
  intro a b ha hb
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨al,ah,hal,hah,hal',hah'⟩ := rational_cuts ha (show 0<ε/3 by positivity)
  obtain ⟨bl,bh,hbl,hbh,hbl',hbh'⟩ := rational_cuts hb (show 0<ε/3 by positivity)
  have mono (a b c d : ℝ) (hac : a≤c) (hbd : b≤d) : ∀ᶠ j : ℕ in atTop,
      hit a (u j)*hit b (v j) ≤ hit c (u j)*hit d (v j) :=
    Eventually.of_forall fun j => mul_le_mul (hit_mono hac _) (hit_mono hbd _)
      (hit_bounds _ _).1 (hit_bounds _ _).1
  have diff (x y z t : ℝ) (hxy : x≤y) (hzt : z≤t) (hδ : y-x < ε/3) (hδ' : t-z < ε/3)
      (hx : x≤1) (ht : t≤1) : y*t - x*z < ε := by
    have h1 := mul_le_of_le_one_right (sub_nonneg.mpr hxy) ht
    have h2 := mul_le_of_le_one_left (sub_nonneg.mpr hzt) hx
    nlinarith
  have lo := lt_avg_of_comp (mono _ _ _ _ hal hbl) (h al bl) (t:=a*b-ε) (by
    linarith [diff _ _ _ _ hal hbl (by linarith) (by linarith) (threshold_mem al).2 hb.2])
  have hi := avg_lt_of_comp (mono _ _ _ _ hah hbh) (h ah bh) (t:=a*b+ε) (by
    linarith [diff _ _ _ _ hah hbh (by linarith) (by linarith) ha.2 (threshold_mem bh).2])
  filter_upwards [lo,hi] with n hn hn'
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith

/-- The ordinary proportion of sampling indices in a half-open rectangle. -/
def rectangleFrequency (u v : ℕ → ℝ) (a b c d : ℝ) (n : ℕ) : ℝ :=
  (((range n).filter (fun j => Int.fract (u j) ∈ Set.Ico a b ∧
    Int.fract (v j) ∈ Set.Ico c d)).card : ℝ) / n

private theorem hit_interval {a b : ℝ} (hab : a≤b) (x : ℝ) :
    (if Int.fract x ∈ Set.Ico a b then (1:ℝ) else 0) = hit b x-hit a x := by
  simp only [Set.mem_Ico,hit]
  split_ifs <;> norm_num <;> grind

/-- The anchored criterion entails every real rectangle, with literal finite cardinalities. -/
theorem rectangle_frequency_limit {u v : ℕ → ℝ} (h : jointUniform u v)
    {a b c d : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (hc : 0≤c) (hcd : c≤d) (hd : d≤1) :
    Tendsto (rectangleFrequency u v a b c d) atTop (𝓝 ((b-a)*(d-c))) := by
  have aI : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,hab.trans hb⟩
  have bI : b ∈ Set.Icc (0:ℝ) 1 := ⟨ha.trans hab,hb⟩
  have cI : c ∈ Set.Icc (0:ℝ) 1 := ⟨hc,hcd.trans hd⟩
  have dI : d ∈ Set.Icc (0:ℝ) 1 := ⟨hc.trans hcd,hd⟩
  have ht := (((h b d bI dI).sub (h a d aI dI)).sub (h b c bI cI)).add (h a c aI cI)
  rw [show (b-a)*(d-c)=b*d-a*d-b*c+a*c by ring]
  apply ht.congr'
  filter_upwards with n
  rw [←avg_sub,←avg_sub,←avg_add]
  unfold avg rectangleFrequency
  rw [Finset.natCast_card_filter]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  calc
    _ = (hit b (u j)-hit a (u j))*(hit d (v j)-hit c (v j)) := by ring
    _ = _ := by rw [←hit_interval hab,←hit_interval hcd]; split_ifs <;> simp_all

def secondRatio (x : ℕ → ℕ) (n : ℕ) : ℝ := x (n+2)/(x n : ℝ)

private theorem ratio_product {x : ℕ → ℕ} (hx : ∀ n,0<x n) (j : ℕ) :
    secondRatio x j = ratio x j * ratio x (j+1) := by
  unfold secondRatio ratio
  have h0 : (x j : ℝ) ≠ 0 := by exact_mod_cast (hx j).ne'
  have h1 : (x (j+1) : ℝ) ≠ 0 := by exact_mod_cast (hx (j+1)).ne'
  field_simp

/-- The source's integer hypotheses, including joint (two-dimensional) uniform distribution. -/
def qualifies (x : ℕ → ℕ) : Prop :=
  (∀ n, 0<x n) ∧ (∃ C : ℝ, ∀ n, ratio x n ≤ C) ∧ jointUniform (ratio x) (secondRatio x)

theorem integer_counterexample : ∃ x : ℕ → ℕ, qualifies x ∧ StrictMono x ∧
    ∀ k : ℕ, 0<k → Function.Periodic (fun n => x n % k) k.factorial := by
  obtain ⟨r,hr,hbox⟩ := real_ratio_model
  let x := lift r
  have hr0 := fun n => (hr n).1
  have hg (n) := lift_growth r hr0 n
  have hx (n) : 0<x n := (by positivity : 0<(2:ℕ)^n).trans_le (hg n)
  have hxR (n) : 0 < (x n : ℝ) := by exact_mod_cast hx n
  have hb (n) := lift_ratio_bounds r hr0 n
  let err := fun n => ratio x n-r n
  have he (n) : 0 ≤ err n := (hb n).1
  have he9 (n) : ratio x n ≤ 9 := by
    have hp : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    have h1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hav : (2*(n:ℝ)+3)/2^n ≤ 5 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have := (hb n).2.trans hav; dsimp [x]; linarith [(hr n).2]
  have te : Tendsto err atTop (𝓝 0) := lift_approximates r hr0
  have te' : Tendsto (fun n => err (n+1)) atTop (𝓝 0) := te.comp (tendsto_add_atTop_nat 1)
  have prod_diff (n) : secondRatio x n-r n*r (n+1) =
      err n*ratio x (n+1)+r n*err (n+1) := by rw [ratio_product hx]; dsimp [err]; ring
  have hpos (n) : 0 ≤ ratio x n := div_nonneg (Nat.cast_nonneg _) (hxR n).le
  have hp (n) : 0 ≤ secondRatio x n-r n*r (n+1) := by
    rw [prod_diff]; exact add_nonneg (mul_nonneg (he n) (hpos _))
      (mul_nonneg (le_trans (by norm_num) (hr n).1) (he _))
  have tp : Tendsto (fun n => secondRatio x n-r n*r (n+1)) atTop (𝓝 0) := by
    apply squeeze_zero hp (g:=fun n => err n*9 + 4*err (n+1))
    · intro n; rw [prod_diff]
      exact add_le_add (mul_le_mul_of_nonneg_left (he9 _) (he _))
        (mul_le_mul_of_nonneg_right (hr n).2 (he _))
    · simpa using (te.mul_const 9).add (te'.const_mul 4)
  have hu := rationalBoxes_stable he hp te tp hbox
  refine ⟨x,⟨hx,⟨9,he9⟩,jointUniform_of_rationalBoxes hu⟩,?_,fun k hk => lift_periodic r hk⟩
  apply strictMono_nat_of_lt_succ
  intro n
  have hh : (2:ℝ) ≤ ratio x n := by linarith [he n,(hr n).1]
  have hmul := (le_div_iff₀ (hxR n)).mp hh
  exact_mod_cast (by linarith [hxR n] : (x n : ℝ) < x (n+1))

/-- This stronger negation supplies a nontrivial modulus coprime to each proposed d. -/
theorem coprime_modular_conjecture_false : ∃ x : ℕ → ℕ, qualifies x ∧
    ∀ d : ℕ, 1 ≤ d → ∃ k : ℕ, 2 ≤ k ∧ Nat.Coprime k d ∧
      ∃ P : ℕ, 0<P ∧ Function.Periodic (fun n => x n % k) P := by
  obtain ⟨x,hx,_,hp⟩ := integer_counterexample
  refine ⟨x,hx,fun d hd => ⟨d+1,by omega,?_,(d+1).factorial,Nat.factorial_pos _,hp _ (by omega)⟩⟩
  simp

#print axioms JointRatios.rectangle_frequency_limit
#print axioms JointRatios.integer_counterexample
#print axioms JointRatios.coprime_modular_conjecture_false
end JointRatios
