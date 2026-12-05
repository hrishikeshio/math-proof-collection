import EnclosingCopy.Enclosing.Triangle
import Mathlib.Tactic

/-!
# The triangle probability in sorted squared-side coordinates

Hrishikesh Huilgolkar. The imported module is the upstream author's
formalization of Corollary 2, including its integral and antiderivative.
This file derives the two rational expressions used in the range argument.
-/

namespace TriangleRange

open Enclosing

/-- The variables are squared side lengths in increasing order. -/
noncomputable def formula (a b c : ℝ) : ℝ :=
  if c ≤ a+b then
    1/3 - (2*(a*b+b*c+c*a)-a^2-b^2-c^2)^2/(48*a*b*c*(a+b+c))
  else
    (3*c^2+a^2+b^2)/(6*c*(a+b+c))

/-- On the straddling interval, the two endpoints use different branches of Φ. -/
private theorem g_straddles {x y z : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hz : 0 < z)
    (hsum : z ≤ x+y) (hdiff : y-x ≤ z) :
    gfun (x/z) (y/z) =
      ((2*((x+y)/z)/3-1/4) - (((y-x)/z)^2/2-((y-x)/z)^4/12)) /
      (2*(x/z)*(y/z)) := by
  have hy : 0 < y := hx.trans_le hxy
  rw [g_closed (div_pos hx hz) (div_pos hy hz), ← add_div,
    show x/z-y/z = -((y-x)/z) by ring, Phi_even,
    Phi_of_one_le ((one_le_div hz).2 hsum),
    Phi_of_mem (div_nonneg (sub_nonneg.mpr hxy) hz.le) ((div_le_one hz).2 hdiff)]

/-- When both absolute endpoints exceed one, the two linear branches cancel. -/
private theorem g_wide {x y z : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hdiff : z ≤ y-x) :
    gfun (x/z) (y/z) = 2*z/(3*y) := by
  have hy : 0 < y := by linarith
  rw [g_closed (div_pos hx hz) (div_pos hy hz), ← add_div,
    show x/z-y/z = -((y-x)/z) by ring, Phi_even,
    Phi_of_one_le ((one_le_div hz).2 (by linarith : z ≤ x+y)),
    Phi_of_one_le ((one_le_div hz).2 hdiff)]
  field_simp
  ring

/-- The two-branch value is the upstream integral for all positive sorted inputs.
The triangle inequality for the unsquared lengths is unnecessary for this identity. -/
theorem ptri_eq_formula {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    Enclosing.ptri a b c = formula a b c := by
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  have hsum : 0 < a+b+c := by positivity
  by_cases h : c ≤ a+b
  · rw [formula, if_pos h, ptri,
      g_straddles hb hbc ha (by linarith) (by linarith),
      g_straddles ha (hab.trans hbc) hb (by linarith) (by linarith),
      g_straddles ha hab hc h (by linarith)]
    field_simp
    ring
  · rw [formula, if_neg h, ptri,
      g_wide hb ha (by linarith : a ≤ c-b),
      g_wide ha hb (by linarith : b ≤ c-a),
      g_small (div_pos ha hc) (div_pos hb hc)
        (by rw [← add_div, div_le_one hc]; linarith)]
    field_simp
    ring

end TriangleRange

#print axioms TriangleRange.ptri_eq_formula
