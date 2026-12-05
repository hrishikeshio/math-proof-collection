import Mathlib

/-!
# Optimizing Jandhyala's squared-side probability formula

Hrishikesh Huilgolkar. The variables are squared side lengths in increasing order.
The positive Heron polynomial excludes degenerate triangles.
-/

namespace TriangleBounds

noncomputable section

def heron (a b c : ℝ) := 2*(a*b+b*c+c*a)-a^2-b^2-c^2
def acute (a b c : ℝ) := 1/3 - (heron a b c)^2 / (48*a*b*c*(a+b+c))
def obtuse (a b c : ℝ) := (3*c^2+a^2+b^2)/(6*c*(a+b+c))
def formula (a b c : ℝ) := if c ≤ a+b then acute a b c else obtuse a b c

theorem squared_side_criterion {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    0 < heron (x^2) (y^2) (z^2) ↔ z < x+y := by
  have hi : heron (x^2) (y^2) (z^2) =
      ((x+y+z)*(-x+y+z)*(x-y+z))*(x+y-z) := by unfold heron; ring
  have h : 0 < (x+y+z)*(-x+y+z)*(x-y+z) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [hi, mul_pos_iff_of_pos_left h]
  constructor <;> intro h1 <;> linarith

private theorem acute_gap (u x y : ℝ) :
    let a := u+y
    let b := u+y+x
    let c := u+2*y+x
    3*a*b*c*(a+b+c) - (heron a b c)^2 =
      5*u^2*x^2 + 5*u^2*x*y + 5*u^2*y^2 + 6*u*x^3 + 19*u*x^2*y +
      21*u*x*y^2 + 14*u*y^3 + 6*x^3*y + 14*x^2*y^2 + 16*x*y^3 + 8*y^4 := by
  dsimp [heron]; ring

theorem acute_bounds {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ a+b) (hH : 0 < heron a b c) :
    13/48 ≤ acute a b c ∧ acute a b c < 1/3 := by
  let u := a+b-c
  let x := b-a
  let y := c-b
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have gap := acute_gap u x y
  dsimp only at gap
  rw [show u+y=a by dsimp [u,y]; ring, show a+x=b by dsimp [x]; ring,
    show u+2*y+x=c by dsimp [u,y,x]; ring] at gap
  have hp : 0 ≤ 3*a*b*c*(a+b+c) - (heron a b c)^2 := by rw [gap]; positivity
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc' : 0 < c := lt_of_lt_of_le hb hbc
  have hd : 0 < 48*a*b*c*(a+b+c) := by positivity
  unfold acute
  constructor
  · have h : (heron a b c)^2/(48*a*b*c*(a+b+c)) ≤ 1/16 :=
      (div_le_iff₀ hd).2 (by nlinarith only [hp])
    linarith
  · exact sub_lt_self _ (div_pos (sq_pos_of_pos hH) hd)

theorem obtuse_bounds {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : a+b ≤ c) (hH : 0 < heron a b c) :
    13/48 < obtuse a b c ∧ obtuse a b c < 25/72 := by
  let x := a+b
  let z := c-x
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc' : 0 < c := lt_of_lt_of_le hb hbc
  have hx : 0 < x := by dsimp [x]; positivity
  have hz : 0 ≤ z := by dsimp [z,x]; linarith
  have hH' : heron a b c = 4*a*b-z^2 := by dsimp [heron,z,x]; ring
  have hzx : z < x := by
    by_contra! hge
    have hs := mul_nonneg (sub_nonneg.mpr hge) (show 0 ≤ z+x by positivity)
    rw [hH'] at hH
    dsimp [x] at hs
    nlinarith only [hs, hH, sq_nonneg (a-b)]
  have low : 8*(3*c^2+a^2+b^2)-13*c*(a+b+c) =
      2*x^2+9*x*z+11*z^2+4*(a-b)^2 := by dsimp [x,z]; ring
  have high : 25*c*(a+b+c)-12*(3*c^2+a^2+b^2) =
      (x-z)*(2*x+5*z)+6*heron a b c := by dsimp [x,z,heron]; ring
  have hl : 0 < 8*(3*c^2+a^2+b^2)-13*c*(a+b+c) := by rw [low]; positivity
  have hh : 0 < 25*c*(a+b+c)-12*(3*c^2+a^2+b^2) := by
    rw [high]
    have : 0 < x-z := sub_pos.mpr hzx
    positivity
  have hd : 0 < 6*c*(a+b+c) := by positivity
  unfold obtuse
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith only [hl]
  · apply (div_lt_iff₀ hd).2
    nlinarith only [hh]

theorem bounds {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hH : 0 < heron a b c) : formula a b c ∈ Set.Ico (13/48) (25/72) := by
  unfold formula
  split_ifs with h
  · obtain ⟨hl,hu⟩ := acute_bounds ha hab hbc h hH
    exact ⟨hl, lt_trans hu (by norm_num)⟩
  · obtain ⟨hl,hu⟩ := obtuse_bounds ha hab hbc (le_of_not_ge h) hH
    exact ⟨hl.le,hu⟩

private theorem acute_cont : ContinuousOn (acute 1 1) (Set.Icc 1 2) := by
  unfold acute heron
  apply ContinuousOn.sub continuousOn_const
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    have : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    positivity

private theorem obtuse_cont : ContinuousOn (obtuse 1 1) (Set.Icc 2 4) := by
  unfold obtuse
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    have : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    positivity

theorem exact_range (p : ℝ) :
    (∃ a b c : ℝ, 0<a ∧ a≤b ∧ b≤c ∧ 0<heron a b c ∧ formula a b c=p) ↔
    p ∈ Set.Ico (13/48) (25/72) := by
  constructor
  · rintro ⟨a,b,c,ha,hab,hbc,hH,rfl⟩
    exact bounds ha hab hbc hH
  · rintro ⟨hl,hu⟩
    have hiso (c : ℝ) : heron 1 1 c = c*(4-c) := by unfold heron; ring
    by_cases hm : p ≤ 7/24
    · have hi : p ∈ Set.Icc (acute 1 1 1) (acute 1 1 2) := by
        norm_num [acute,heron]; exact ⟨hl,hm⟩
      obtain ⟨c,hc,hp⟩ := intermediate_value_Icc (by norm_num) acute_cont hi
      refine ⟨1,1,c,by norm_num,le_rfl,hc.1,?_,?_⟩
      · rw [hiso]
        exact mul_pos (by linarith [hc.1]) (by linarith [hc.2])
      · rw [formula,if_pos (by linarith [hc.2])]
        exact hp
    · have hi : p ∈ Set.Icc (obtuse 1 1 2) (obtuse 1 1 4) := by
        norm_num [obtuse]; exact ⟨le_of_not_ge hm,hu.le⟩
      obtain ⟨c,hc,hp⟩ := intermediate_value_Icc (by norm_num) obtuse_cont hi
      have hlt : c < 4 := lt_of_le_of_ne hc.2 (by
        rintro rfl; norm_num [obtuse] at hp; linarith)
      have hgt : 2 < c := lt_of_le_of_ne hc.1 (by
        rintro rfl; norm_num [obtuse] at hp; linarith)
      refine ⟨1,1,c,by norm_num,le_rfl,by linarith,?_,?_⟩
      · rw [hiso]; exact mul_pos (by linarith) (by linarith)
      · rw [formula,if_neg (by linarith)]
        exact hp

#print axioms exact_range

theorem minimal_iff_equilateral {a b c : ℝ} (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (hH : 0 < heron a b c) : formula a b c = 13/48 ↔ a=b ∧ b=c := by
  have hb : 0 < b := ha.trans_le hab
  have hc' : 0 < c := hb.trans_le hbc
  constructor
  · intro he
    by_cases hc : c ≤ a+b
    · rw [formula,if_pos hc,acute] at he
      have hd : (48*a*b*c*(a+b+c)) ≠ 0 := by positivity
      field_simp [hd] at he
      let u := a+b-c
      let x := b-a
      let y := c-b
      have hu : 0 ≤ u := by dsimp [u]; linarith
      have hx : 0 ≤ x := by dsimp [x]; linarith
      have hy : 0 ≤ y := by dsimp [y]; linarith
      have gap := acute_gap u x y
      dsimp only at gap
      rw [show u+y=a by dsimp [u,y]; ring, show a+x=b by dsimp [x]; ring,
        show u+2*y+x=c by dsimp [u,y,x]; ring] at gap
      have hz : 3*a*b*c*(a+b+c) - (heron a b c)^2 = 0 := by nlinarith only [he]
      rw [hz] at gap
      have hcb : c=b := by
        by_contra hne
        have : 0 < y := sub_pos.mpr (lt_of_le_of_ne hbc (Ne.symm hne))
        have : 0 < 5*u^2*x^2 + 5*u^2*x*y + 5*u^2*y^2 + 6*u*x^3 + 19*u*x^2*y +
            21*u*x*y^2 + 14*u*y^3 + 6*x^3*y + 14*x^2*y^2 + 16*x*y^3 + 8*y^4 := by positivity
        linarith only [gap,this]
      refine ⟨?_,hcb.symm⟩
      by_contra hne
      have hx' : 0 < x := sub_pos.mpr (lt_of_le_of_ne hab hne)
      have hu' : 0 < u := by dsimp [u]; linarith
      have : 0 < 5*u^2*x^2 + 5*u^2*x*y + 5*u^2*y^2 + 6*u*x^3 + 19*u*x^2*y +
          21*u*x*y^2 + 14*u*y^3 + 6*x^3*y + 14*x^2*y^2 + 16*x*y^3 + 8*y^4 := by positivity
      linarith only [gap,this]
    · rw [formula, if_neg hc] at he
      exact False.elim ((obtuse_bounds ha hab hbc (le_of_not_ge hc) hH).1.ne' he)
  · rintro ⟨rfl,rfl⟩
    rw [formula,if_pos (by linarith)]
    unfold acute heron
    field_simp
    ring

end
end TriangleBounds
