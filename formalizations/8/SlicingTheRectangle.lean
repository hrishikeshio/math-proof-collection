import Coordinates
import CellAreas
import ComponentCount

/-! # A counterexample to Conjecture 3 of Dan Ismailescu, Slicing the Pie (2003).
For every even number of curves at least four, the largest and smallest actual cells
have ratio at most 2048. The same bound holds on the exact source rectangle. -/
noncomputable section
namespace Slicing
open Set Real MeasureTheory RectangleCells
open scoped ENNReal

def complement {ι : Type*} (f : ι → ℝ → ℝ) : Set (ℝ×ℝ) :=
  {p | p.1 ∈ Ioo 0 π ∧ p.2 ∈ Ioo (-1) 1 ∧ ∀ j, p.2≠f j p.1}

def rawRegion (N : ℕ) := rawComplement (1/2) (width N+1/2) (width N) (fun p => rawGraph N p.1 p.2)

theorem raw_grid_data {N : ℕ} (hn : 2 ≤ N) :
    GridData (1/2) (width N+1/2) (2*N) (fun p => rawGraph N p.1 p.2) low (high N) := by
  have hm : (4:ℝ) ≤ width N := by
    have h : (2:ℝ) ≤ N := by exact_mod_cast hn
    unfold width; linarith
  have H : ((2*N:ℕ):ℝ)=width N := by unfold width; push_cast; rfl
  have hl {t : ℝ} (ht : t ∈ Ioo (1/2) (width N+1/2)) : rawGraph N t (low t) :=
    (raw_iff_diagonals ht.1.le ht.2.le (low_range t).1 ((low_range t).2.trans (by linarith))).2 (low_grid _)
  refine ⟨low_cont,high_cont _,fun t _ => (low_range t).1,?_,fun _ ht => hl ht,
    fun _ ht => raw_reflect (hl ht),fun p hp h => raw_between hp.1.le hp.2.le h,?_⟩
  · intro t _; rw [H]; unfold high; linarith [(low_range t).1]
  · intro p ht hy; rw [H] at hy
    exact raw_iff_diagonals ht.1.le ht.2.le hy.1 hy.2

theorem chart_complement {N : ℕ} (hm : 0<width N) :
    chart hm '' rawRegion N = complement (graph hm) := by
  set X := xAxis hm
  set Y := yAxis hm
  have h {t y : ℝ} : chart hm (t,y) ∈ complement (graph hm) ↔ (t,y) ∈ rawRegion N := by
    change (X t ∈ Ioo 0 π ∧ Y y ∈ Ioo (-1) 1 ∧
      ∀ i, Y y≠Y (raw N i (X.symm (X t)))) ↔
      (t ∈ Ioo (1/2) (width N+1/2) ∧ y ∈ Ioo (-1) (width N+1) ∧ ¬rawGraph N t y)
    have xl : X (1/2)=0 := xFirst hm
    have xr : X (width N+1/2)=π := xLast hm
    have yl : Y (-1)= -1 := yBottom hm
    have yr : Y (width N+1)=1 := yTop hm
    have xI : X t ∈ Ioo 0 π ↔ t ∈ Ioo (1/2) (width N+1/2) := by
      change 0<X t ∧ X t<π ↔ _; rw [←xl,←xr,X.lt_iff_lt,X.lt_iff_lt]; rfl
    have yI : Y y ∈ Ioo (-1) 1 ↔ y ∈ Ioo (-1) (width N+1) := by
      change -1<Y y ∧ Y y<1 ↔ _
      calc
        _ ↔ Y (-1)<Y y ∧ Y y<Y (width N+1) := by rw [yl,yr]
        _ ↔ _ := by rw [Y.lt_iff_lt,Y.lt_iff_lt]; rfl
    rw [xI,yI,X.symm_apply_apply,raw_graph_iff,not_exists]
    apply and_congr_right; intro _; apply and_congr_right; intro _
    apply forall_congr'; intro _; exact (not_congr Y.injective.eq_iff).trans ne_comm
  ext p
  obtain ⟨⟨x,y⟩,rfl⟩ := (chart hm).surjective p
  exact ((chart hm).injective.mem_set_image).trans (h (t:=x) (y:=y)).symm

theorem actual_cell_bounds {N : ℕ} (hn : 2 ≤ N) (hm : 0<width N)
    {p : ℝ×ℝ} (hp : p ∈ complement (graph hm)) :
    ENNReal.ofReal (xScale N*yScale N/512) ≤ volume (connectedComponentIn (complement (graph hm)) p) ∧
    volume (connectedComponentIn (complement (graph hm)) p) ≤ ENNReal.ofReal (4*(xScale N*yScale N)) := by
  rw [←chart_complement hm] at hp
  obtain ⟨a,ha,rfl⟩ := hp
  rw [←chart_complement hm,←(chart hm).image_connectedComponentIn ha]
  have hM : 4 ≤ 2*N := by omega
  have H : ((2*N:ℕ):ℝ)=width N := by unfold width; push_cast; rfl
  have Hd := raw_grid_data hn
  rw [←H] at Hd
  have hA : a ∈ rawComplement (1/2) (((2*N:ℕ):ℝ)+1/2) (2*N:ℕ) (fun p => rawGraph N p.1 p.2) := by simpa only [H,rawRegion] using ha
  have HH := cell_area_bounds Hd hM (fun t _ => (low_range t).2)
    (fun t _ => by rw [H]; unfold high; linarith [(low_range t).2]) hA (xScale_pos hm) (yScale_pos hm)
    (xOffset N) (yOffset N)
  have hchart : ⇑(chart hm)=reshape (width N) (xScale N) (yScale N) (xOffset N) (yOffset N) := funext (chart_eq hm)
  rw [hchart]
  simpa only [H,rawRegion] using HH

theorem actual_cell_count {N : ℕ} (hn : 2 ≤ N) (hm : 0<width N) :
    (regions (complement (graph hm))).ncard=1+N*(2*N+1) := by
  rw [←chart_complement hm,regions_ncard_image]
  have H : ((2*N:ℕ):ℝ)=width N := by unfold width; push_cast; rfl
  have Hd := raw_grid_data hn
  rw [←H] at Hd
  have h := raw_component_count hn Hd (fun x => (low_range x).2)
    (fun x => by rw [H]; unfold high; linarith [(low_range x).2]) (fun x => (low_range x).1)
  simpa only [H,rawRegion] using h

/-- The differentiability, range, one-turn, proper unique crossing and triple conditions. -/
def admissible {ι : Type*} (f : ι → ℝ → ℝ) : Prop :=
  (∀ i, Differentiable ℝ (f i)) ∧
  (∀ i x, x ∈ Icc 0 π → f i x ∈ Ioo (-1) 1) ∧
  (∀ i x y, x ∈ Ioo 0 π → y ∈ Ioo 0 π → IsLocalExtr (f i) x → IsLocalExtr (f i) y → x=y) ∧
  (∀ i j, i≠j → crosses f i j) ∧
  (∀ i j k, i≠j → j≠k → i≠k → ∀ x, ¬(f i x=f j x ∧ f j x=f k x))

/-- Every even number of curves at least four has an arrangement on the specified rectangle.
Every connected component of its open complement has area in [A,2048 A] for the same A>0. -/
theorem even_counterexamples (N : ℕ) (hn : 2 ≤ N) :
    ∃ f : Fin (2*N) → ℝ → ℝ, admissible f ∧ (regions (complement f)).ncard = 1+N*(2*N+1) ∧ ∃ A : ℝ, 0<A ∧
      ∀ p ∈ complement f, ENNReal.ofReal A ≤ volume (connectedComponentIn (complement f) p) ∧
        volume (connectedComponentIn (complement f) p) ≤ ENNReal.ofReal (2048*A) := by
  have hm : 0<width N := by
    have hh : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    unfold width; positivity
  have hc : Fintype.card (Curve N)=2*N := by simp [Curve]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f := fun (i : Fin (2*N)) => graph hm (e i)
  have hpos : 0<xScale N*yScale N/512 := div_pos (mul_pos (xScale_pos hm) (yScale_pos hm)) (by norm_num)
  have heq : complement f=complement (graph hm) := by
    ext p; change (_ ∧ _ ∧ ∀ i, p.2≠graph hm (e i) p.1) ↔ (_ ∧ _ ∧ ∀ i, p.2≠graph hm i p.1)
    apply and_congr_right; intro _; apply and_congr_right; intro _; constructor
    · intro h i; obtain ⟨j,rfl⟩ := e.surjective i; exact h j
    · intro h j; exact h (e j)
  refine ⟨f,⟨fun _ => graph_diff hm _,fun _ _ hx => graph_range hm _ hx,?_,
    fun i j hij => graph_crosses hm _ _ (e.injective.ne hij),
    fun i j k hab hbc hac => graph_no_triple hm (e.injective.ne hab) (e.injective.ne hbc) (e.injective.ne hac)⟩,
    by rw [heq]; exact actual_cell_count hn hm,
    xScale N*yScale N/512,hpos,?_⟩
  · intro i x y hx hy h₁ h₂
    exact (only_one_turn hm (e i) hx h₁).trans (only_one_turn hm (e i) hy h₂).symm
  · rw [heq]; intro p hp
    simpa only [show 2048*(xScale N*yScale N/512)=4*(xScale N*yScale N) by ring] using actual_cell_bounds hn hm hp

/-- No threshold on the number of curves can force the source's ratio to exceed 2048. -/
theorem arbitrarily_many_counterexamples (threshold : ℕ) :
    ∃ m ≥ threshold, ∃ f : Fin m → ℝ → ℝ, admissible f ∧ (regions (complement f)).ncard = 1+m*(m+1)/2 ∧ ∃ A : ℝ, 0<A ∧
      ∀ p ∈ complement f, ENNReal.ofReal A ≤ volume (connectedComponentIn (complement f) p) ∧
        volume (connectedComponentIn (complement f) p) ≤ ENNReal.ofReal (2048*A) :=
  by
    let N := threshold+2
    refine ⟨2*N,by dsimp [N]; omega,?_⟩
    have heq : (2*N)*(2*N+1)/2=N*(2*N+1) := by
      rw [show (2*N)*(2*N+1)=N*(2*N+1)*2 by ring]; omega
    rw [heq]; exact even_counterexamples N (by dsimp [N]; omega)

#print axioms even_counterexamples
#print axioms arbitrarily_many_counterexamples
end Slicing

