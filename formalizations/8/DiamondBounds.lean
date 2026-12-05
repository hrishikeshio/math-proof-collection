import BounceGrid
import FlattenHeight
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
namespace Slicing
open Set MeasureTheory

def rect (a b c d : ℝ) := Ioo a b ×ˢ Ioo c d
def reshape (m sx sy ox oy : ℝ) (p : ℝ×ℝ) := (sx*p.1+ox,sy*height m p.2+oy)

theorem reshape_rect {m sx sy : ℝ} (hm : 0<m) (hx : 0<sx) (hy : 0<sy)
    (ox oy a b c d : ℝ) :
    reshape m sx sy ox oy '' rect a b c d =
    rect (sx*a+ox) (sx*b+ox) (sy*height m c+oy) (sy*height m d+oy) := by
  ext ⟨t,y⟩; constructor
  · rintro ⟨⟨t',y'⟩,⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,he⟩
    change (sx*t'+ox,sy*height m y'+oy)=(t,y) at he
    injection he with he₁ he₂; subst t; subst y
    exact ⟨⟨by nlinarith only [mul_pos hx (sub_pos.mpr ha)],by nlinarith only [mul_pos hx (sub_pos.mpr hb)]⟩,
      ⟨by nlinarith only [mul_pos hy (sub_pos.mpr (height_strict hm hc))],
       by nlinarith only [mul_pos hy (sub_pos.mpr (height_strict hm hd))]⟩⟩
  · rintro ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    obtain ⟨z,hz⟩ := height_surj hm ((y-oy)/sy)
    refine ⟨((t-ox)/sx,z),⟨⟨(lt_div_iff₀ hx).2 (by linarith),(div_lt_iff₀ hx).2 (by linarith)⟩,?_,?_⟩,?_⟩
    · apply (height_strict hm).lt_iff_lt.mp; rw [hz]
      apply (lt_div_iff₀ hy).2; linarith
    · apply (height_strict hm).lt_iff_lt.mp; rw [hz]
      apply (div_lt_iff₀ hy).2; linarith
    · change (sx*((t-ox)/sx)+ox,sy*height m z+oy)=(t,y)
      rw [hz]; field_simp; ring_nf

theorem reshape_volume_rect {m sx sy : ℝ} (hm : 0<m) (hx : 0<sx) (hy : 0<sy)
    (ox oy : ℝ) {a b c d : ℝ} (hab : a ≤ b) (_hcd : c ≤ d) :
    volume (reshape m sx sy ox oy '' rect a b c d) =
    ENNReal.ofReal (sx*sy*((b-a)*(height m d-height m c))) := by
  rw [reshape_rect hm hx hy,rect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,
    ←ENNReal.ofReal_mul (by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hab)])]
  congr 1; ring

/-- Every positive clipped diamond contains a short vertical interval away from the two walls. -/
theorem diamond_sandwich {M : ℕ} (hM : 4 ≤ M) {i j : ℤ} (hi : 1 ≤ i) (hi' : i < (M:ℤ))
    (hn : ∃ x : ℝ, 1/2 < x ∧ x < (M:ℝ)+1/2 ∧ |x-(j:ℝ)|<1) :
    ∃ a b c d : ℝ, a<b ∧ c<d ∧
      rect a b c d ⊆ {p : ℝ×ℝ | p.1 ∈ Ioo (1/2) ((M:ℝ)+1/2) ∧ |p.1-(j:ℝ)|+|p.2-(i:ℝ)|<1} ∧
      1/512 ≤ (b-a)*(height M d-height M c) := by
  have hm : (4:ℝ) ≤ M := by exact_mod_cast hM
  have hir : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hir' : (i:ℝ)+1 ≤ M := by exact_mod_cast (show i+1 ≤ (M:ℤ) by omega)
  obtain ⟨x,hxl,hxr,hxd⟩ := hn
  obtain ⟨hxd₁,hxd₂⟩ := abs_lt.mp hxd
  have hj : 0 ≤ j := by
    by_contra! h; have : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith
  have hj' : j ≤ (M:ℤ)+1 := by
    by_contra! h; have : (M:ℝ)+2 ≤ j := by exact_mod_cast (show (M:ℤ)+2 ≤ j by omega)
    linarith
  have hor : ∃ a : ℝ, 1/2 ≤ a ∧ a+1/8 ≤ (M:ℝ)+1/2 ∧
      (j:ℝ)-3/4 ≤ a ∧ a+1/8 ≤ (j:ℝ)+3/4 := by
    rcases eq_or_lt_of_le hj with he|hh
    · subst j; refine ⟨1/2,le_rfl,?_,?_,?_⟩ <;> push_cast <;> linarith
    · rcases eq_or_lt_of_le hj' with he|hh'
      · subst j; refine ⟨(M:ℝ)+3/8,?_,?_,?_,?_⟩ <;> push_cast <;> linarith
      · have h1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        have h2 : (j:ℝ) ≤ M := by exact_mod_cast (show j ≤ (M:ℤ) by omega)
        exact ⟨j,by linarith,by linarith,by linarith,by linarith⟩
  have vert : ∃ c : ℝ, 1+1/8 ≤ c ∧ c+1/8 ≤ M-1-1/8 ∧
      (i:ℝ)-1/4 ≤ c ∧ c+1/8 ≤ (i:ℝ)+1/4 := by
    by_cases hh : i+1=(M:ℤ)
    · have H : (i:ℝ)+1=M := by exact_mod_cast hh
      exact ⟨(i:ℝ)-1/4,by linarith,by linarith,by linarith,by linarith⟩
    · have H : (i:ℝ)+2 ≤ M := by exact_mod_cast (show i+2 ≤ (M:ℤ) by omega)
      exact ⟨(i:ℝ)+1/8,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨a,h1,h2,h3,h4⟩ := hor
  obtain ⟨c,h5,h6,h7,h8⟩ := vert
  refine ⟨a,a+1/8,c,c+1/8,by linarith,by linarith,?_,?_⟩
  · rintro ⟨t,y⟩ ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,by
      have h9 : |t-(j:ℝ)|<3/4 := abs_lt.mpr ⟨by linarith,by linarith⟩
      have h10 : |y-(i:ℝ)|<1/4 := abs_lt.mpr ⟨by linarith,by linarith⟩
      change |t-(j:ℝ)|+|y-(i:ℝ)|<1; linarith⟩
  · have HH := height_middle (by norm_num : (1/8:ℝ) ≤ 1) h5 (show c ≤ c+1/8 by linarith) h6
    nlinarith

end Slicing

