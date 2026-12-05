import CellTopology
import DiamondBounds

noncomputable section
namespace Slicing
open Set MeasureTheory RectangleCells

private theorem area_lower {M sx sy : ℝ} (hm : 0<M) (hx : 0<sx) (hy : 0<sy)
    (ox oy : ℝ) {C : Set Plane} {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (hsub : rect a b c d ⊆ C) (harea : 1/512 ≤ (b-a)*(height M d-height M c)) :
    ENNReal.ofReal (sx*sy/512) ≤ volume (reshape M sx sy ox oy '' C) := by
  apply le_trans _ (measure_mono (image_mono hsub))
  rw [reshape_volume_rect hm hx hy ox oy hab hcd]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left harea (mul_nonneg hx.le hy.le)]

private theorem area_upper {M sx sy : ℝ} (hm : 0<M) (hx : 0<sx) (hy : 0<sy)
    (ox oy : ℝ) {C : Set Plane} {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (hsub : C ⊆ rect a b c d) (harea : (b-a)*(height M d-height M c) ≤ 4) :
    volume (reshape M sx sy ox oy '' C) ≤ ENNReal.ofReal (4*(sx*sy)) := by
  apply le_trans (measure_mono (image_mono hsub))
  rw [reshape_volume_rect hm hx hy ox oy hab hcd]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left harea (mul_nonneg hx.le hy.le)]

theorem cell_area_bounds {M : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData (1/2) ((M:ℝ)+1/2) M g low high) (hM : 4 ≤ M)
    (hlow : ∀ x ∈ Ioo (1/2) ((M:ℝ)+1/2), low x ≤ 1)
    (hhigh : ∀ x ∈ Ioo (1/2) ((M:ℝ)+1/2), (M:ℝ)-1 ≤ high x)
    {p : Plane} (hp : p ∈ rawComplement (1/2) ((M:ℝ)+1/2) M g)
    {sx sy : ℝ} (hx : 0<sx) (hy : 0<sy) (ox oy : ℝ) :
    let C := connectedComponentIn (rawComplement (1/2) ((M:ℝ)+1/2) M g) p
    ENNReal.ofReal (sx*sy/512) ≤ volume (reshape M sx sy ox oy '' C) ∧
    volume (reshape M sx sy ox oy '' C) ≤ ENNReal.ofReal (4*(sx*sy)) := by
  dsimp only
  have hM' : (4:ℝ)≤M := by exact_mod_cast hM
  have hm : 0<(M:ℝ) := by linarith
  have hr : (1/2:ℝ)≤(M:ℝ)+1/2 := by linarith
  have h1 : (1:ℝ)≤M := by linarith
  have hwall := height_wall_positive h1
  have thick : 1/512 ≤ (M:ℝ)*(height M 0-height M (-1)) := by
    have h := (div_le_iff₀ (show 0<4*(M:ℝ) by positivity)).mp hwall
    linarith
  have topt := height_reflect_sub (M:ℝ) (-1) 0
  simp only [sub_neg_eq_add,sub_zero] at topt
  rcases classify_component H hp with hb | hb | ⟨i,j,hi,hi',_,heq⟩
  · rw [hb]
    constructor
    · apply area_lower hm hx hy ox oy hr (show (-1:ℝ)≤0 by norm_num)
      · exact fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le (H.lowNonneg _ hz.1)⟩
      · simpa using thick
    · apply area_upper hm hx hy ox oy hr (show (-1:ℝ)≤1 by norm_num)
      · exact fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le (hlow _ hz.1)⟩
      · have h := (le_div_iff₀ hm).mp (height_wall_bot h1)
        linarith
  · rw [hb]
    constructor
    · apply area_lower hm hx hy ox oy hr (show (M:ℝ)≤M+1 by linarith)
      · exact fun z hz => ⟨hz.1,(H.highLe _ hz.1).trans_lt hz.2.1,hz.2.2⟩
      · simpa [topt] using thick
    · apply area_upper hm hx hy ox oy hr (show (M:ℝ)-1≤M+1 by linarith)
      · exact fun z hz => ⟨hz.1,(hhigh _ hz.1).trans_lt hz.2.1,hz.2.2⟩
      · have h := (le_div_iff₀ hm).mp (height_wall_top h1)
        linarith
  · have hmem := mem_connectedComponentIn hp
    rw [heq] at hmem
    have hpos : |p.1-(j:ℝ)|<1 := by linarith only [hmem.2,abs_nonneg (p.2-(i:ℝ))]
    obtain ⟨a,b,c,d,hab,hcd,hsub,ha⟩ := diamond_sandwich hM hi hi' ⟨p.1,hmem.1.1,hmem.1.2,hpos⟩
    rw [heq]
    constructor
    · exact area_lower hm hx hy ox oy hab.le hcd.le hsub ha
    · apply area_upper hm hx hy ox oy (show (j:ℝ)-1≤j+1 by linarith)
        (show (i:ℝ)-1 ≤ i+1 by linarith)
      · intro z hz
        have h1 : |z.1-(j:ℝ)| < 1 := by linarith only [hz.2,abs_nonneg (z.2-(i:ℝ))]
        have h2 : |z.2-(i:ℝ)| < 1 := by linarith only [hz.2,abs_nonneg (z.1-(j:ℝ))]
        rw [abs_lt] at h1 h2
        exact ⟨⟨by linarith [h1.1],by linarith [h1.2]⟩,⟨by linarith [h2.1],by linarith [h2.2]⟩⟩
      · have h := height_lipschitz (m:=(M:ℝ)) (show (i:ℝ)-1 ≤ i+1 by linarith)
        nlinarith only [h]

#print axioms cell_area_bounds
end Slicing
