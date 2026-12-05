import TriangleRange
import SortedTriangleAdapter

/-! Hrishikesh Huilgolkar. Conjecture 4 using Jandhyala's own `Enclosing.ptri`. -/

namespace TriangleResult

open TriangleRange TriangleBounds

/-- Every genuine triangle can be described by listing its side lengths in increasing order.
The last strict inequality below is then exactly the triangle inequality. -/
theorem containment_probability_range (p : ℝ) :
    (∃ x y z : ℝ, 0<x ∧ x≤y ∧ y≤z ∧ z<x+y ∧ Enclosing.ptri (x^2) (y^2) (z^2)=p) ↔
    p ∈ Set.Ico (13/48) (25/72) := by
  rw [← exact_range]
  constructor
  · rintro ⟨x,y,z,hx,hxy,hyz,ht,hp⟩
    have hy : 0<y := hx.trans_le hxy
    have hab : x^2≤y^2 := pow_le_pow_left₀ hx.le hxy _
    have hbc : y^2≤z^2 := pow_le_pow_left₀ hy.le hyz _
    have ha : 0<x^2 := sq_pos_of_pos hx
    refine ⟨x^2,y^2,z^2,ha,hab,hbc,(squared_side_criterion hx hxy hyz).2 ht,?_⟩
    exact (ptri_eq_formula ha hab hbc).symm.trans hp
  · rintro ⟨a,b,c,ha,hab,hbc,hH,hp⟩
    have hb := ha.trans_le hab
    have hc := hb.trans_le hbc
    have hx := Real.sqrt_pos.2 ha
    have hxy := Real.sqrt_le_sqrt hab
    have hyz := Real.sqrt_le_sqrt hbc
    refine ⟨a.sqrt,b.sqrt,c.sqrt,hx,hxy,hyz,?_,?_⟩
    · apply (squared_side_criterion hx hxy hyz).1
      simpa [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,Real.sq_sqrt hc.le] using hH
    · simpa [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,Real.sq_sqrt hc.le] using
        (ptri_eq_formula ha hab hbc).trans hp

theorem unique_minimizer {x y z : ℝ} (hx : 0<x) (hxy : x≤y) (hyz : y≤z) (ht : z<x+y) :
    Enclosing.ptri (x^2) (y^2) (z^2)=13/48 ↔ x=y ∧ y=z := by
  have hy := hx.trans_le hxy
  have hz := hy.trans_le hyz
  have hab := pow_le_pow_left₀ hx.le hxy 2
  have hbc := pow_le_pow_left₀ hy.le hyz 2
  rw [ptri_eq_formula (sq_pos_of_pos hx) hab hbc]
  change TriangleBounds.formula (x^2) (y^2) (z^2) = 13/48 ↔ x=y ∧ y=z
  rw [minimal_iff_equilateral
    (sq_pos_of_pos hx) hab hbc ((squared_side_criterion hx hxy hyz).2 ht)]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨(sq_eq_sq₀ hx.le hy.le).1 h1, (sq_eq_sq₀ hy.le hz.le).1 h2⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

#print axioms containment_probability_range
#print axioms unique_minimizer

end TriangleResult
