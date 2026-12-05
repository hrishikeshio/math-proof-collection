import RatioLimits

noncomputable section
namespace JointRatios
open Filter Finset
open scoped Topology BigOperators

theorem hit_one (x : ℝ) : hit 1 x = 1 := if_pos (Int.fract_lt_one _)
theorem hit_zero (x : ℝ) : hit 0 x = 0 := if_neg (not_lt_of_ge (Int.fract_nonneg _))
theorem hit_mono {a b : ℝ} (hab : a ≤ b) (x : ℝ) : hit a x ≤ hit b x := by
  unfold hit; split_ifs <;> linarith

private theorem avg_comp {f g : ℕ → ℝ} (h : ∀ᶠ i in atTop, f i ≤ g i) :
    ∃ C : ℝ, ∀ᶠ n in atTop, avg f n ≤ avg g n + C/(n:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let C := (∑ j ∈ range N, f j)-(∑ j ∈ range N, g j)
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs : (∑ j ∈ range n, f j) ≤ (∑ j ∈ range n, g j)+C := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [C]; linarith
    | succ n hn ih => rw [sum_range_succ,sum_range_succ (f:=g)]; linarith [hN n hn]
  simpa [avg,add_div] using div_le_div_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) n)

theorem avg_lt_of_comp {f g : ℕ → ℝ} {L t : ℝ} (h : ∀ᶠ i in atTop, f i ≤ g i)
    (hg : Tendsto (avg g) atTop (𝓝 L)) (hlt : L<t) : ∀ᶠ n in atTop, avg f n<t := by
  obtain ⟨C,hC⟩ := avg_comp h
  have hc : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (hg.add hc).eventually_lt_const (show L+0<t by linarith)
  filter_upwards [hC,ht] with n hn hlt'; exact hn.trans_lt hlt'

theorem lt_avg_of_comp {f g : ℕ → ℝ} {L t : ℝ} (h : ∀ᶠ i in atTop, f i ≤ g i)
    (hf : Tendsto (avg f) atTop (𝓝 L)) (hlt : t<L) : ∀ᶠ n in atTop, t<avg g n := by
  obtain ⟨C,hC⟩ := avg_comp h
  have hc : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (hf.sub hc).eventually_const_lt (show t<L-0 by linarith)
  filter_upwards [hC,ht] with n hn hlt'
  change t < avg f n - C/n at hlt'; linarith

private theorem fract_equal {x y : ℝ} (hxy : 0 ≤ y-x) (h : Int.fract x + (y-x)<1) :
    Int.fract y = Int.fract x + (y-x) := by
  have he : y = (Int.fract x+(y-x))+(⌊x⌋:ℝ) := by rw [Int.fract]; ring
  conv_lhs => rw [he,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _) hxy,h⟩]

private theorem lower_hit {x y a l : ℝ} (ha : a ≤ 1) (hxy : 0 ≤ y-x) (h : y-x ≤ a-l) :
    hit l x ≤ hit a y := by
  by_cases hl : Int.fract x < l
  · have hfr := fract_equal hxy (show Int.fract x+(y-x)<1 by linarith)
    simp [hit,hl,show Int.fract y<a by linarith]
  · simp [hit,hl]; split_ifs <;> norm_num

private theorem upper_hit {x y a q : ℝ} (hxy : 0 ≤ y-x) (h : y-x ≤ q) :
    hit a y ≤ hit a x + (1-hit (1-q) x) := by
  by_cases hw : Int.fract x<1-q
  · have hfr := fract_equal hxy (show Int.fract x+(y-x)<1 by linarith)
    simp [hit,hw]; split_ifs <;> linarith
  · simp [hit,hw]; split_ifs <;> norm_num

private def capOne : Cut := ⟨1,by norm_num⟩

theorem rationalBoxes_stable {u v u' v' : ℕ → ℝ} (hu : ∀ j,0 ≤ u' j-u j)
    (hv : ∀ j,0 ≤ v' j-v j) (tu : Tendsto (fun j => u' j-u j) atTop (𝓝 0))
    (tv : Tendsto (fun j => v' j-v j) atTop (𝓝 0)) (h : rationalBoxes u v) :
    rationalBoxes u' v' := by
  intro a b
  let A := threshold a
  let B := threshold b
  have hA := threshold_mem a
  have hB := threshold_mem b
  change 0≤A ∧ A≤1 at hA
  change 0≤B ∧ B≤1 at hB
  change Tendsto (avg (fun j => hit A (u' j)*hit B (v' j))) atTop (𝓝 (A*B))
  rcases hA.1.eq_or_lt with ha|ha
  · rw [←ha]; simpa only [hit_zero,zero_mul] using (avg_const_limit 0)
  rcases hB.1.eq_or_lt with hb|hb
  · rw [←hb]; simpa only [hit_zero,mul_zero] using (avg_const_limit 0)
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (by norm_num : (0:ℝ)<1) (by positivity : 0<ε/4))
  have hq1 : (q:ℝ)<1 := hq'.trans_le (min_le_left ..)
  have hqε : (q:ℝ)<ε/4 := hq'.trans_le (min_le_right ..)
  have hqr : 0≤q := by exact_mod_cast hq.le
  have hqr1 : q≤1 := by exact_mod_cast hq1.le
  let c : Cut := ⟨1-q,⟨by linarith,by linarith⟩⟩
  let low (t : Cut) : Cut := ⟨t.1*(1-q),⟨mul_nonneg t.2.1 (by linarith),
    mul_le_one₀ t.2.2 (by linarith) (by linarith)⟩⟩
  have hlo (t : Cut) : threshold (low t) = threshold t*(1-(q:ℝ)) := by simp [low,threshold]
  have hc : threshold c = 1-(q:ℝ) := by simp [c,threshold]
  have lower : ∀ᶠ j in atTop, hit (threshold (low a)) (u j)*hit (threshold (low b)) (v j) ≤
      hit A (u' j)*hit B (v' j) := by
    filter_upwards [tu.eventually_lt_const (mul_pos ha hq),tv.eventually_lt_const (mul_pos hb hq)] with j hj hk
    rw [hlo,hlo]
    exact mul_le_mul (lower_hit hA.2 (hu j) (by dsimp [A] at *; linarith))
      (lower_hit hB.2 (hv j) (by dsimp [B] at *; linarith)) (hit_bounds _ _).1 (hit_bounds _ _).1
  have upper : ∀ᶠ j in atTop, hit A (u' j)*hit B (v' j) ≤
      hit A (u j)*hit B (v j) + (1-hit (threshold c) (u j)) + (1-hit (threshold c) (v j)) := by
    filter_upwards [tu.eventually_lt_const hq,tv.eventually_lt_const hq] with j hj hk
    rw [hc]
    have h₁ := upper_hit (a:=A) (hu j) hj.le
    have h₂ := upper_hit (a:=B) (hv j) hk.le
    have hm := mul_le_mul_of_nonneg_right h₁ (hit_bounds B (v' j)).1
    have hm' := mul_le_mul_of_nonneg_left h₂ (hit_bounds A (u j)).1
    nlinarith [mul_nonneg (sub_nonneg.mpr (hit_bounds (1-q) (u j)).2) (sub_nonneg.mpr (hit_bounds B (v' j)).2),
      mul_nonneg (sub_nonneg.mpr (hit_bounds (1-q) (v j)).2) (sub_nonneg.mpr (hit_bounds A (u j)).2)]
  have lo := lt_avg_of_comp lower (h (low a) (low b)) (t:=A*B-ε) (by
    rw [hlo,hlo]; change A*B-ε < A*(1-q)*(B*(1-q))
    have hab : A*B ≤ 1 := mul_le_one₀ hA.2 hB.1 hB.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) hq.le, mul_nonneg (mul_nonneg hA.1 hB.1) (sq_nonneg (q:ℝ))])
  have hmu : Tendsto (avg (fun j => hit (threshold c) (u j))) atTop (𝓝 (threshold c)) := by
    simpa [capOne,threshold,hit_one] using h c capOne
  have hmv : Tendsto (avg (fun j => hit (threshold c) (v j))) atTop (𝓝 (threshold c)) := by
    simpa [capOne,threshold,hit_one] using h capOne c
  have hi := ((h a b).add ((avg_const_limit 1).sub hmu)).add ((avg_const_limit 1).sub hmv)
  have up := avg_lt_of_comp upper (L:=A*B+(1-threshold c)+(1-threshold c)) (by
    apply hi.congr'; filter_upwards with n
    rw [avg_add,avg_add,avg_sub,avg_sub])
    (t:=A*B+ε) (by rw [hc]; linarith)
  filter_upwards [lo,up] with n hn hn'
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith
end JointRatios
