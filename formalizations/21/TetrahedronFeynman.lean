import Mathlib

/-!
# The labeled fixed-perimeter integer tetrahedron count

Hrishikesh Huilgolkar. The six coordinates correspond to the edges 01,
02, 03, 12, 13, and 23 in East, Hendriksen and Park's labeled form of
Conjecture 4.2. The three columns of a real matrix give the vectors from
vertex zero to the other vertices. Its nonzero determinant asserts that
the tetrahedron has positive three-dimensional volume.
-/

namespace TetrahedronGeometry
open Matrix Finset
open scoped MatrixOrder Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Six := Fin 6 → ℝ
def sqColumn (M : Mat) (i : Fin 3) := ∑ k, (M k i)^2
def sqBetween (M : Mat) (i j : Fin 3) := ∑ k, (M k i-M k j)^2
def squaredEdges (M : Mat) : Six :=
  ![sqColumn M 0,sqColumn M 1,sqColumn M 2,sqBetween M 0 1,sqBetween M 0 2,sqBetween M 1 2]

noncomputable def fromSquared (a : Six) : Mat :=
  !![a 0,(a 0+a 1-a 3)/2,(a 0+a 2-a 4)/2;
     (a 0+a 1-a 3)/2,a 1,(a 1+a 2-a 5)/2;
     (a 0+a 2-a 4)/2,(a 1+a 2-a 5)/2,a 2]
def readGram (g : Mat) : Six :=
  ![g 0 0,g 1 1,g 2 2,g 0 0+g 1 1-2*g 0 1,g 0 0+g 2 2-2*g 0 2,g 1 1+g 2 2-2*g 1 2]

theorem read_fromSquared (a : Six) : readGram (fromSquared a)=a := by
  funext i
  fin_cases i <;> simp [readGram,fromSquared] <;> ring

theorem column_gram (M : Mat) : fromSquared (squaredEdges M)=M.transpose*M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fromSquared,squaredEdges,sqColumn,sqBetween,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

/-- A realization by four affinely independent points in Euclidean 3-space
after translating the vertex labeled zero to the origin. -/
def Realizes (lengths : Six) : Prop :=
  (∀ i, 0 < lengths i) ∧ ∃ M : Mat, M.det ≠ 0 ∧ squaredEdges M = fun i => (lengths i)^2
noncomputable def gram (lengths : Six) := fromSquared (fun i => (lengths i)^2)

theorem realizes_iff_gram_posDef (lengths : Six) :
    Realizes lengths ↔ (∀ i, 0 < lengths i) ∧ (gram lengths).PosDef := by
  constructor
  · rintro ⟨hL,M,hd,hm⟩
    refine ⟨hL,?_⟩
    have he : gram lengths=M.transpose*M := by rw [gram,←hm,column_gram]
    rw [he]
    have ht : M.conjTranspose=M.transpose := by ext i j; simp
    rw [←ht]
    exact (Matrix.posSemidef_conjTranspose_mul_self M).posDef_iff_det_ne_zero.mpr
      (by rw [ht,Matrix.det_mul,Matrix.det_transpose]; exact mul_ne_zero hd hd)
  · rintro ⟨hL,hP⟩
    let g := gram lengths
    let M := CFC.sqrt g
    have hp : 0≤g := hP.posSemidef.nonneg
    have hsym : M.transpose=M := by
      have hh := (CFC.sqrt_nonneg g).posSemidef.isHermitian.eq
      have ht : (CFC.sqrt g).conjTranspose=(CFC.sqrt g).transpose := by ext i j; simp
      simpa only [ht,M] using hh
    have he : M.transpose*M=g := by rw [hsym]; exact CFC.sqrt_mul_sqrt_self g hp
    have hd : M.det ≠ 0 := by
      have hg : g.det≠0 := hP.posSemidef.posDef_iff_det_ne_zero.mp hP
      rw [←he,Matrix.det_mul,Matrix.det_transpose] at hg
      exact (mul_ne_zero_iff.mp hg).1
    refine ⟨hL,M,hd,?_⟩
    have h : fromSquared (squaredEdges M)=fromSquared (fun i => (lengths i)^2) := (column_gram M).trans he
    have hh := congrArg readGram h
    simpa only [read_fromSquared] using hh

abbrev IntEdges (n : ℕ) := Fin 6 → Fin (n+1)
abbrev FiveEdges (n : ℕ) := Fin 5 → Fin (n+1)
def valid (n : ℕ) (l : IntEdges n) : Prop :=
  (∑ i, (l i).val)=n ∧ Realizes (fun i => ((l i).val:ℝ))
noncomputable def labeledCount (n : ℕ) : ℕ :=
  Nat.card {l : IntEdges n // valid n l}

/-- The sixth edge is fixed by the first five edges and the perimeter. -/
def complete (n : ℕ) (g : FiveEdges n) : IntEdges n :=
  Fin.snoc g ⟨n-∑ i, (g i).val,by omega⟩

theorem complete_init (n : ℕ) (l : IntEdges n) (hl : valid n l) :
    complete n (Fin.init l)=l := by
  have h := hl.1
  rw [Fin.sum_univ_castSucc] at h
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · apply Fin.ext
    simp only [complete,Fin.snoc_last,Fin.init]
    omega
  · simp [complete,Fin.init]

/-- An exact finite-grid formulation of the geometric labeled count. -/
theorem labeled_count_grid (n : ℕ) :
    labeledCount n = Nat.card {g : FiveEdges n // valid n (complete n g)} := by
  apply Nat.card_congr
  refine { toFun := fun l => ⟨Fin.init l.1,by rw [complete_init _ l.1 l.2]; exact l.2⟩
           invFun := fun g => ⟨complete n g.1,g.2⟩
           left_inv := fun l => Subtype.ext (complete_init n _ l.2)
           right_inv := fun g => Subtype.ext ?_ }
  funext i
  simp [complete,Fin.init]

private lemma scale_squared (c : ℝ) (M : Mat) :
    squaredEdges (c • M)=fun i => c^2*squaredEdges M i := by
  funext i
  fin_cases i <;> simp [squaredEdges,sqColumn,sqBetween,Fin.sum_univ_three] <;> ring

theorem scale_realization {l : Six} (hl : Realizes l) (c : ℝ) (hc : 0<c) :
    Realizes (fun i => c*l i) := by
  obtain ⟨h,M,hd,hm⟩ := hl
  refine ⟨fun i => mul_pos hc (h i),c • M,?_,?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc.ne') hd
  · rw [scale_squared,hm]
    funext i
    ring

theorem scale_iff (l : Six) (c : ℝ) (hc : 0<c) :
    Realizes (fun i => c*l i) ↔ Realizes l := by
  refine ⟨fun h => ?_,fun h => scale_realization h _ hc⟩
  simpa [←mul_assoc,hc.ne'] using scale_realization h c⁻¹ (inv_pos.mpr hc)

/-- A five-dimensional slice; the sixth normalized edge is the
remaining length of a stick of total length one. -/
def Region (x : Fin 5 → ℝ) : Prop := Realizes (Fin.snoc x (1-∑ i,x i))
noncomputable def meshPoint (n : ℕ) (g : FiveEdges n) (i : Fin 5) : ℝ := (g i).val/n

theorem mesh_valid_iff {n : ℕ} (hn : 0<n) (g : FiveEdges n) :
    valid n (complete n g) ↔ Region (meshPoint n g) := by
  let m := ∑ i, (g i).val
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsum : (∑ i, meshPoint n g i) = (m:ℝ)/n := by
    simp [meshPoint,m,Finset.sum_div]
  have hm (h : m ≤ n) : (fun i => ((complete n g i).val:ℝ)/n) =
      Fin.snoc (meshPoint n g) (1-∑ i, meshPoint n g i) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [complete,Fin.snoc_last,hsum]
      change ((n-m:ℕ):ℝ)/n=1-(m:ℝ)/n
      rw [Nat.cast_sub h]
      field_simp
    · simp [complete,meshPoint]
  have hscale : Realizes (fun i => ((complete n g i).val:ℝ)/n) ↔
      Realizes (fun i => ((complete n g i).val:ℝ)) := by
    simpa [div_eq_mul_inv,mul_comm] using
      scale_iff (fun i => ((complete n g i).val:ℝ)) (n:ℝ)⁻¹ (inv_pos.mpr hn')
  constructor
  · rintro ⟨hs,hr⟩
    have hh : m ≤ n := by
      rw [Fin.sum_univ_castSucc] at hs
      simpa only [complete,Fin.snoc_castSucc] using (hs ▸ Nat.le_add_right _ _)
    unfold Region
    rw [← hm hh]
    exact hscale.mpr hr
  · intro h
    have hh := h.1 (Fin.last 5)
    simp only [Fin.snoc_last,hsum] at hh
    have hm' : m ≤ n := by
      have hm1 : (m:ℝ)/n<1 := by linarith
      have := (div_lt_one hn').mp hm1
      exact_mod_cast this.le
    refine ⟨?_,hscale.mp ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [complete,Fin.snoc_last,Fin.snoc_castSucc]
      change m+(n-m)=n
      omega
    · rwa [hm hm']

theorem count_unit_mesh {n : ℕ} (hn : 0<n) : labeledCount n =
    Nat.card {g : FiveEdges n // Region (meshPoint n g)} := by
  rw [labeled_count_grid]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => mesh_valid_iff hn g))

#print axioms realizes_iff_gram_posDef
#print axioms labeled_count_grid
#print axioms count_unit_mesh
end TetrahedronGeometry
namespace TetrahedronGeometry
open Matrix Finset Polynomial MeasureTheory
open scoped Polynomial

/-- Eight times the Gram determinant, with the first and opposite edges
varying while their sum is fixed. This expression works over any real
algebra and hence also over the polynomial ring. -/
private def eightDet {R : Type*} [CommRing R] (x B C P Q K : R) : R :=
  let z := B+C-(K-x)^2
  8*x^2*B*C + 2*(x^2+P)*(x^2+Q)*z - 2*x^2*z^2 -
    2*B*(x^2+Q)^2-2*C*(x^2+P)^2

private noncomputable def fiberPolynomial (B C P Q K : ℝ) : ℝ[X] :=
  eightDet X (Polynomial.C B) (Polynomial.C C) (Polynomial.C P) (Polynomial.C Q) (Polynomial.C K)

private theorem fiber_eval (B C P Q K a : ℝ) :
    (fiberPolynomial B C P Q K).eval a=eightDet a B C P Q K := by
  simp [fiberPolynomial,eightDet]
  ring

/-- The sixth forward difference is the nonzero constant −4·6!. -/
private theorem sixth_diff (B C P Q K : ℝ) :
    eightDet 0 B C P Q K-6*eightDet 1 B C P Q K+15*eightDet 2 B C P Q K-
    20*eightDet 3 B C P Q K+15*eightDet 4 B C P Q K-6*eightDet 5 B C P Q K+
    eightDet 6 B C P Q K = -2880 := by unfold eightDet; ring

private theorem fiber_ne (B C P Q K : ℝ) : fiberPolynomial B C P Q K ≠ 0 := by
  intro h
  have hh (x : ℝ) : eightDet x B C P Q K=0 := by rw [←fiber_eval,h,Polynomial.eval_zero]
  have ht := sixth_diff B C P Q K
  simp [hh] at ht

noncomputable def sliceDet (a : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  eightDet a ((v 0)^2) ((v 1)^2) ((v 0)^2-(v 2)^2) ((v 1)^2-(v 3)^2)
    (1-v 0-v 1-v 2-v 3)

theorem sliceDet_eq_gram (a : ℝ) (v : Fin 4 → ℝ) :
    sliceDet a v=8*(gram ![a,v 0,v 1,v 2,v 3,1-a-v 0-v 1-v 2-v 3]).det := by
  simp [sliceDet,eightDet,gram,fromSquared,Matrix.det_fin_three]
  ring

theorem finite_singular_fiber (v : Fin 4 → ℝ) : Set.Finite {a : ℝ | sliceDet a v=0} := by
  let p := fiberPolynomial ((v 0)^2) ((v 1)^2) ((v 0)^2-(v 2)^2)
      ((v 1)^2-(v 3)^2) (1-v 0-v 1-v 2-v 3)
  have hf := Polynomial.finite_setOfPred_isRoot (p:=p) (fiber_ne _ _ _ _ _)
  simpa only [Polynomial.IsRoot,p,fiber_eval,sliceDet] using hf

theorem ae_nonsingular_slice :
    ∀ᵐ z : ℝ × (Fin 4 → ℝ) ∂volume, sliceDet z.1 z.2≠0 := by
  have hM : MeasurableSet {z : ℝ × (Fin 4 → ℝ) | sliceDet z.1 z.2 ≠0} := by
    have hC : Continuous (fun z : ℝ × (Fin 4 → ℝ) => sliceDet z.1 z.2) := by
      unfold sliceDet eightDet
      fun_prop
    exact (isClosed_eq hC continuous_const).isOpen_compl.measurableSet
  apply (Measure.ae_prod_iff_ae_ae hM).mpr
  apply (Measure.ae_ae_comm hM).mpr
  exact Filter.Eventually.of_forall (fun v => by simpa [ae_iff] using (finite_singular_fiber v).measure_zero (μ:=volume))

/-- The determinant vanishes on a Lebesgue null set in the five edge
coordinates of the unit-perimeter chart. -/
theorem unit_gram_nonsingular :
    ∀ᵐ w : Fin 5 → ℝ ∂volume, (gram (Fin.snoc w (1-∑ i,w i))).det≠0 := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) (0 : Fin 5)).quasiMeasurePreserving.ae ae_nonsingular_slice
  filter_upwards [h] with w hw
  change sliceDet (w 0) (fun j => w ((0 : Fin 5).succAbove j)) ≠ 0 at hw
  rw [sliceDet_eq_gram] at hw
  have he : Fin.snoc w (1-∑ i,w i) =
      ![w 0, w 1, w 2, w 3, w 4, 1-w 0-w 1-w 2-w 3-w 4] := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      change 1-∑ i,w i=1-w 0-w 1-w 2-w 3-w 4
      simp [Fin.sum_univ_succ]
      ring
    · rw [Fin.snoc_castSucc]
      fin_cases j <;> rfl
  rw [he]
  exact (mul_ne_zero_iff.mp hw).2

#print axioms unit_gram_nonsingular
end TetrahedronGeometry

namespace TetrahedronGeometry
open Matrix Finset Polynomial MeasureTheory
open scoped Matrix

private noncomputable def sym3 (a b c d e f : ℝ) : Mat := !![a,b,c;b,d,e;c,e,f]

/-- Sylvester's criterion in the concrete 3-dimensional model. -/
private theorem sym3_pos (a b c d e f : ℝ) :
    (sym3 a b c d e f).PosDef ↔ 0<a ∧ 0<a*d-b^2 ∧ 0<(sym3 a b c d e f).det := by
  let A := sym3 a b c d e f
  constructor
  · intro h
    have h2 := (h.submatrix (Fin.castSucc_injective (n:=2))).det_pos
    exact ⟨h.diag_pos (i:=0), by simpa [sym3,Matrix.det_fin_two,Matrix.submatrix,pow_two] using h2,h.det_pos⟩
  · rintro ⟨ha,hD,hdet⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sym3,Matrix.conjTranspose_apply]
    intro v hv
    let x:=v 0
    let y:=v 1
    let z:=v 2
    let D:=a*d-b^2
    have hQ : a*D*(star v ⬝ᵥ (A *ᵥ v)) =
        D*(a*x+b*y+c*z)^2+(D*y+(a*e-b*c)*z)^2+a*A.det*z^2 := by
      simp [A,sym3,D,x,y,z,Matrix.det_fin_three,dotProduct,Matrix.mulVec,Fin.sum_univ_three]
      ring
    have h00 : 0<D := hD
    have hff : 0<a*A.det := mul_pos ha hdet
    have hp : 0 < D*(a*x+b*y+c*z)^2+(D*y+(a*e-b*c)*z)^2+a*A.det*z^2 := by
      by_cases hz : z=0
      · by_cases hy : y=0
        · have hx : x ≠0 := by
            intro hx
            apply hv
            funext i
            fin_cases i
            · exact hx
            · exact hy
            · exact hz
          simpa [hz,hy] using mul_pos h00 (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx))
        · simp only [hz,mul_zero,add_zero,zero_pow (by decide : 2≠0)]
          exact add_pos_of_nonneg_of_pos (mul_nonneg h00.le (sq_nonneg _)) (sq_pos_of_ne_zero (mul_ne_zero h00.ne' hy))
      · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg h00.le (sq_nonneg _)) (sq_nonneg _))
          (mul_pos hff (sq_pos_of_ne_zero hz))
    exact pos_of_mul_pos_right (hQ.symm ▸ hp) (mul_pos ha h00).le

noncomputable def unitLength (w : Fin 5 → ℝ) : Six := Fin.snoc w (1-∑ i,w i)

private lemma continuous_unit_length (i : Fin 6) : Continuous (fun w : Fin 5 → ℝ => unitLength w i) := by
  unfold unitLength
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    fun_prop
  · simp only [Fin.snoc_castSucc]
    fun_prop

attribute [local fun_prop] continuous_unit_length in
private lemma continuous_unit_gram (i j : Fin 3) :
    Continuous (fun w : Fin 5 → ℝ => gram (unitLength w) i j) := by
  fin_cases i <;> fin_cases j <;> simp [gram,fromSquared] <;>
    fun_prop (disch := apply continuous_unit_length)

attribute [local fun_prop] continuous_unit_gram in
private lemma continuous_unit_det :
    Continuous (fun w : Fin 5 → ℝ => (gram (unitLength w)).det) := by
  simp only [Matrix.det_fin_three]
  fun_prop (disch := apply continuous_unit_gram)

private lemma gram_conditions (w : Fin 5 → ℝ) :
    let G := gram (unitLength w)
    G.PosDef ↔ 0<G 0 0 ∧ 0<G 0 0*G 1 1-(G 0 1)^2 ∧ 0<G.det := by
  dsimp only
  apply sym3_pos

/-- The tetrahedral unit-perimeter region is open. -/
theorem isOpen_region : IsOpen {w : Fin 5 → ℝ | Region w} := by
  have hi : IsOpen {w : Fin 5 → ℝ | ∀ i, 0<unitLength w i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_unit_length j)
  have he : {w : Fin 5 → ℝ | Region w} =
      {w | ∀ i, 0<unitLength w i} ∩ {w | 0<gram (unitLength w) 0 0} ∩
      {w | 0<gram (unitLength w) 0 0*gram (unitLength w) 1 1-(gram (unitLength w) 0 1)^2} ∩
      {w | 0<(gram (unitLength w)).det} := by
    ext w
    change Realizes (unitLength w) ↔ _
    have H := gram_conditions w
    dsimp only at H
    rw [realizes_iff_gram_posDef,H]
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
    tauto
  rw [he]
  exact ((hi.inter (isOpen_lt continuous_const (continuous_unit_gram _ _))).inter
    (isOpen_lt continuous_const (((continuous_unit_gram _ _).mul (continuous_unit_gram _ _)).sub
      ((continuous_unit_gram _ _).pow 2)))).inter (isOpen_lt continuous_const continuous_unit_det)
end TetrahedronGeometry


namespace TetrahedronGeometry
open Matrix Finset MeasureTheory Set
open scoped Matrix

private lemma sq_len_pos {l : Six} (h : (gram l).PosDef) (i : Fin 6) : 0<(l i)^2 := by
  have hq (v : Fin 3 → ℝ) (hv : v ≠ 0) := h.dotProduct_mulVec_pos hv
  fin_cases i
  · exact h.diag_pos (i:=0)
  · exact h.diag_pos (i:=1)
  · exact h.diag_pos (i:=2)
  · have h1 := hq ![1,-1,0] (by intro hh; have := congrFun hh 0; norm_num at this)
    simp [gram,fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0 < (l 3)^2
    nlinarith
  · have h1 := hq ![1,0,-1] (by intro hh; have := congrFun hh 0; norm_num at this)
    simp [gram,fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0 < (l 4)^2
    nlinarith
  · have h1 := hq ![0,1,-1] (by intro hh; have := congrFun hh 1; norm_num at this)
    simp [gram,fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0 < (l 5)^2
    nlinarith

attribute [local fun_prop] continuous_unit_gram in
theorem frontier_singular {w : Fin 5 → ℝ} (hw : w ∈ frontier {x|Region x}) :
    (gram (unitLength w)).det=0 := by
  have hcl := hw.1
  have hno : ¬Region w := by simpa [isOpen_region.interior_eq] using hw.2
  have hl (i : Fin 6) : 0≤unitLength w i :=
    closure_minimal (fun x (hx : Region x) => (hx.1 i).le)
      (isClosed_le continuous_const (continuous_unit_length i)) hcl
  let G := gram (unitLength w)
  have hh : G.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G,gram,fromSquared,Matrix.conjTranspose_apply]
  have hp : G.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh,?_⟩
    intro v
    refine closure_minimal (s:={x|Region x}) (t:={x | 0 ≤ star v ⬝ᵥ ((gram (unitLength x)) *ᵥ v)})
      (fun x (hx : Region x) => ((realizes_iff_gram_posDef _).mp hx).2.posSemidef.dotProduct_mulVec_nonneg _) ?_ hcl
    apply isClosed_le continuous_const
    simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_three]
    fun_prop (disch := apply continuous_unit_gram)
  by_contra hd
  have hpd := hp.posDef_iff_det_ne_zero.mpr hd
  apply hno
  apply (realizes_iff_gram_posDef _).mpr
  refine ⟨fun i => lt_of_le_of_ne (hl i) (fun h => ?_),hpd⟩
  have hs := sq_len_pos hpd i
  change 0 = unitLength w i at h
  rw [←h] at hs
  norm_num at hs

/-- Boundary sites have zero five-dimensional volume. -/
theorem null_frontier_region : volume (frontier {w : Fin 5 → ℝ | Region w})=0 := by
  apply measure_mono_null (t:={w : Fin 5 → ℝ | (gram (unitLength w)).det=0}) (fun w hw => frontier_singular hw)
  simpa [ae_iff,unitLength] using unit_gram_nonsingular

#print axioms null_frontier_region
end TetrahedronGeometry


namespace TetrahedronGeometry
open MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable def meshCell (n : ℕ) (g : FiveEdges n) : Set (Fin 5 → ℝ) :=
  univ.pi (fun i => Ico (meshPoint n g i) (meshPoint n g i+1/n))

private theorem cell_meas (n : ℕ) (g : FiveEdges n) : MeasurableSet (meshCell n g) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem cell_volume (n : ℕ) (g : FiveEdges n) : volume (meshCell n g) = ENNReal.ofReal ((1/(n:ℝ))^5) := by
  unfold meshCell
  simp only [volume_pi_pi,Real.volume_Ico,add_sub_cancel_left]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.ofReal_pow (by positivity)]

private theorem cell_disjoint {n : ℕ} (hn : 0<n) {g g' : FiveEdges n} (hne : g≠g') :
    Disjoint (meshCell n g) (meshCell n g') := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hne
  funext i
  apply Fin.ext
  have h := hx i (Set.mem_univ i)
  have k := hy i (Set.mem_univ i)
  change (g i).val/(n:ℝ)≤x i ∧ x i<(g i).val/(n:ℝ)+1/n at h
  change (g' i).val/(n:ℝ)≤x i ∧ x i<(g' i).val/(n:ℝ)+1/n at k
  have hh : (g i).val<(g' i).val+1 := by
    have hh := h.1.trans_lt k.2
    rw [←add_div,div_lt_div_iff_of_pos_right hp] at hh
    exact_mod_cast hh
  have kk : (g' i).val<(g i).val+1 := by
    have kk := k.1.trans_lt h.2
    rw [←add_div,div_lt_div_iff_of_pos_right hp] at kk
    exact_mod_cast kk
  omega

noncomputable def digitized (n : ℕ) : Set (Fin 5 → ℝ) :=
  ⋃ g : {g : FiveEdges n // Region (meshPoint n g)}, meshCell n g.1

theorem digitized_meas (n : ℕ) : MeasurableSet (digitized n) :=
  MeasurableSet.iUnion (fun _ => cell_meas _ _)

theorem count_div_pow {n : ℕ} (hn : 0<n) :
    volume.real (digitized n)=(labeledCount n:ℝ)/(n:ℝ)^5 := by
  classical
  let _ := Fintype.ofFinite {g : FiveEdges n // Region (meshPoint n g)}
  unfold digitized
  rw [measureReal_iUnion_fintype (fun g g' hgg => cell_disjoint hn (fun h => hgg (Subtype.ext h)))
      (fun _ => cell_meas _ _) (fun g => by rw [cell_volume]; exact ENNReal.ofReal_ne_top)]
  have hh : 0 ≤ (1 / (n:ℝ))^5 := by positivity
  simp only [measureReal_def,cell_volume,ENNReal.toReal_ofReal hh,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,count_unit_mesh hn,Nat.card_eq_fintype_card]
  ring
end TetrahedronGeometry

namespace TetrahedronGeometry
open MeasureTheory Filter Set
open scoped ENNReal Topology
private def enclosingBox : Set (Fin 5 → ℝ) := Icc 0 (fun _ => 2)

private lemma region_in_unit {w : Fin 5 → ℝ} (h : Region w) (i : Fin 5) :
    0≤w i ∧ w i≤1 := by
  have h0 (j : Fin 5) : 0<w j := by
    simpa only [Fin.snoc_castSucc] using h.1 j.castSucc
  have hs := h.1 (Fin.last 5)
  simp only [Fin.snoc_last] at hs
  have hi : w i≤∑ j,w j := Finset.single_le_sum (fun j _ => (h0 j).le) (Finset.mem_univ i)
  exact ⟨(h0 _).le,by linarith⟩

private lemma near_cell {n : ℕ} {w : Fin 5 → ℝ} {g : FiveEdges n} (h : w ∈ meshCell n g) :
    dist (meshPoint n g) w ≤ 1/(n:ℝ) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hi := h i (Set.mem_univ i)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hi.1),neg_sub]
  linarith [hi.2]

private lemma in_some_cell {n : ℕ} (hn : 0<n) {w : Fin 5 → ℝ}
    (h : ∀ i, 0≤w i ∧ w i≤1) : ∃ g : FiveEdges n, w∈meshCell n g := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  let g : FiveEdges n := fun i => ⟨⌊w i*n⌋₊,Nat.lt_succ_of_le <| Nat.floor_le_of_le
      (by simpa using mul_le_mul_of_nonneg_right (h i).2 hp.le)⟩
  refine ⟨g,?_⟩
  intro i _
  constructor
  · exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (h i).1 hp.le))
  · change w i < (⌊w i*n⌋₊:ℝ)/n + 1/n
    rw [←add_div,lt_div_iff₀ hp]
    exact Nat.lt_floor_add_one _

private lemma digitized_in_box {n : ℕ} (hn : 0<n) : digitized n ⊆ enclosingBox := by
  have hN : 1≤(n:ℝ) := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := by positivity
  have hn1 : 1/(n:ℝ)≤1 := (div_le_one hp).mpr hN
  intro w hw
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hw
  have h := region_in_unit g.2
  refine ⟨fun i => (h i).1.trans (hg i (Set.mem_univ i)).1,?_⟩
  intro i
  have hi := (hg i (Set.mem_univ i)).2
  exact le_trans hi.le (by linarith [(h i).2])

private theorem grid_membership {w : Fin 5 → ℝ} (hw : w ∉ frontier {w | Region w}) :
    ∀ᶠ n : ℕ in atTop, w∈digitized n ↔ Region w := by
  let S : Set (Fin 5 → ℝ) := {w|Region w}
  have eventual (δ : ℝ) (hd : 0<δ) : ∀ᶠ n : ℕ in atTop, 0<n ∧ 1/(n:ℝ)<δ :=
    (eventually_gt_atTop 0).and (tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hd)
  by_cases h : w∈S
  · obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp isOpen_region w h
    filter_upwards [eventual ε he] with n hn
    obtain ⟨g,hg⟩ := in_some_cell hn.1 (region_in_unit h)
    have good := hball ((near_cell hg).trans_lt hn.2)
    exact iff_of_true (Set.mem_iUnion.mpr ⟨⟨g,good⟩,hg⟩) h
  · have hnom : w∉closure S := fun hc => hw ⟨hc,fun hi => h (interior_subset hi)⟩
    obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hnom
    filter_upwards [eventual ε he] with n hn
    refine iff_of_false (fun hg => ?_) h
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hg
    exact hball ((near_cell hg).trans_lt hn.2) (subset_closure g.2)

/-- East–Hendriksen–Park's labeled count divided by n⁵ tends to the
Lebesgue volume of the exact realizability region in the unit-perimeter chart. -/
theorem labeled_asymptotic :
    Tendsto (fun n : ℕ => (labeledCount n:ℝ)/(n:ℝ)^5) atTop
      (𝓝 (volume.real {w : Fin 5 → ℝ | Region w})) := by
  let S : Set (Fin 5 → ℝ) := {w|Region w}
  have hb : volume enclosingBox≠⊤ := isCompact_Icc.measure_lt_top.ne
  have hs : volume S≠⊤ := (lt_of_le_of_lt (measure_mono (s:=S) (t:=enclosingBox)
      (fun x hx => ⟨fun i => (region_in_unit hx i).1,fun i => by
       have := (region_in_unit hx i).2
       change x i≤2
       linarith⟩)) (lt_top_iff_ne_top.mpr hb)).ne
  have ha : ∀ᵐ w : Fin 5 → ℝ ∂volume, w ∉ frontier S := by simpa [ae_iff,S] using null_frontier_region
  have ht : Tendsto (fun n : ℕ => volume (digitized n)) atTop (𝓝 (volume S)) :=
    tendsto_measure_of_ae_tendsto_indicator atTop isOpen_region.measurableSet digitized_meas
      measurableSet_Icc hb ((eventually_gt_atTop 0).mono (fun _ hn => digitized_in_box hn))
      (ha.mono (fun _ hw => grid_membership hw))
  exact ((ENNReal.tendsto_toReal hs).comp ht).congr' ((eventually_gt_atTop 0).mono
    (fun n hn => count_div_pow hn))

#print axioms labeled_asymptotic
end TetrahedronGeometry

namespace TetrahedronGeometry
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal Pointwise Topology
private noncomputable def slice (s : ℝ) : Set (Fin 5 → ℝ) :=
  {x | Realizes (Fin.snoc x (s-∑ i,x i))}

private lemma slice_pos {s : ℝ} {x : Fin 5 → ℝ} (hx : x∈slice s) : 0<s := by
  have hn (j : Fin 5) : 0<x j := by simpa only [Fin.snoc_castSucc] using hx.1 j.castSucc
  have hm := hx.1 (Fin.last 5)
  rw [Fin.snoc_last] at hm
  linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (hn i).le)]

private lemma mem_slice {s : ℝ} (hs : 0<s) (x : Fin 5 → ℝ) :
    x ∈ slice s ↔ Region (s⁻¹ • x) := by
  change Realizes (Fin.snoc x (s-∑ i,x i)) ↔ Realizes (unitLength (s⁻¹ • x))
  rw [← (scale_iff (Fin.snoc x (s-∑ i,x i)) s⁻¹ (inv_pos.mpr hs))]
  apply iff_of_eq
  apply congrArg Realizes
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [unitLength,Fin.snoc_last,Pi.smul_apply,smul_eq_mul,mul_sub,inv_mul_cancel₀ hs.ne',Finset.mul_sum]
  · simp [unitLength,Fin.snoc_castSucc]

private lemma slice_eq (s : ℝ) (hs : 0<s) :
    slice s = s • {w : Fin 5 → ℝ | Region w} := by
  ext x
  rw [mem_slice hs]
  constructor
  · intro h
    exact ⟨s⁻¹ • x,h,smul_inv_smul₀ hs.ne' _⟩
  · rintro ⟨w,hw,rfl⟩
    simpa [hs.ne'] using hw

noncomputable def markedExpMass : ℝ≥0∞ :=
  ∫⁻ x : Fin 5 → ℝ, ∫⁻ y : ℝ,
    {z : ℝ | Realizes (Fin.snoc x z)}.indicator (fun z => ENNReal.ofReal (Real.exp (-(z+∑ i,x i)))) y

private noncomputable def radial (x : Fin 5 → ℝ) (s : ℝ) : ℝ≥0∞ :=
  (slice s).indicator (fun _ => ENNReal.ofReal (Real.exp (-s))) x

private theorem radial_meas : Measurable (Function.uncurry radial) := by
  have eq : Function.uncurry radial =
      {p : (Fin 5 → ℝ) × ℝ | 0<p.2 ∧ Region (p.2⁻¹ • p.1)}.indicator
        (fun p => ENNReal.ofReal (Real.exp (-p.2))) := by
    funext p
    by_cases ht : 0<p.2
    · by_cases h : Region (p.2⁻¹ • p.1)
      · have hh := (mem_slice ht p.1).mpr h
        simp [Function.uncurry,radial,Set.indicator,ht,h,hh]
      · have hh := mt (mem_slice ht p.1).mp h
        simp [Function.uncurry,radial,Set.indicator,ht,h,hh]
    · have hm : p.1∉slice p.2 := fun h => ht (slice_pos h)
      simp [Function.uncurry,radial,Set.indicator,ht,hm]
  rw [eq]
  apply Measurable.indicator (by fun_prop)
  exact (isOpen_lt continuous_const continuous_snd).measurableSet.inter
    (isOpen_region.measurableSet.preimage (by fun_prop))

private lemma radial_each (s : ℝ) :
    (∫⁻ x : Fin 5 → ℝ, radial x s) =
      120*gammaPDF 6 1 s*volume {x : Fin 5 → ℝ | Region x} := by
  have hΓ : Real.Gamma 6=120 := by
    norm_num [Nat.factorial]
  by_cases hs : 0<s
  · have hm : MeasurableSet (slice s) := by
      have he : slice s=(fun x : Fin 5 → ℝ => s⁻¹ • x) ⁻¹' {x|Region x} := Set.ext (mem_slice hs)
      rw [he]
      exact isOpen_region.measurableSet.preimage (by fun_prop)
    unfold radial
    rw [lintegral_indicator_const hm,slice_eq s hs, Measure.addHaar_smul_of_nonneg volume hs.le]
    simp only [Module.finrank_pi,Fintype.card_fin]
    rw [gammaPDF_eq,if_pos hs.le]
    norm_num [hΓ,Real.rpow_natCast]
    rw [←mul_assoc]
    congr 1
    rw [←ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [show (120:ℝ≥0∞)=ENNReal.ofReal (120:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · have he : slice s=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hs (slice_pos h))
    rcases eq_or_lt_of_le (not_lt.mp hs) with rfl|hn
    · norm_num [radial,he,gammaPDF_eq,hΓ]
    · simp [radial,he,gammaPDF_of_neg hn]

/-- The mass of the realized cone in six independent unit-rate
exponential length densities equals 5! times its unit-perimeter volume. -/
theorem exponential_mass_eq_simplex_volume :
    markedExpMass = 120*volume {x : Fin 5 → ℝ | Region x} := by
  classical
  unfold markedExpMass
  calc
    _ = ∫⁻ x : Fin 5 → ℝ, ∫⁻ s : ℝ, radial x s := by
      apply lintegral_congr
      intro x
      rw [← lintegral_add_right_eq_self (radial x) (∑ i,x i)]
      apply lintegral_congr
      intro y
      by_cases h : Realizes (Fin.snoc x y) <;>
        simp [radial,slice,Set.indicator,h]
    _ = ∫⁻ s : ℝ, ∫⁻ x : Fin 5 → ℝ, radial x s := lintegral_lintegral_swap radial_meas.aemeasurable
    _ = _ := by
      simp_rw [radial_each]
      have h1 : Measurable (gammaPDF 6 1) := (measurable_gammaPDFReal 6 1).ennreal_ofReal
      have h2 : Measurable (fun s : ℝ => 120 * gammaPDF 6 1 s) := measurable_const.mul h1
      rw [lintegral_mul_const (f:=fun s : ℝ => 120 * gammaPDF 6 1 s) _ h2,
        lintegral_const_mul (f:=gammaPDF 6 1) _ h1,lintegral_gammaPDF_eq_one (by norm_num) (by norm_num),mul_one]

theorem labeled_exp_asymptotic :
    Filter.Tendsto (fun n : ℕ => (labeledCount n:ℝ)/(n:ℝ)^5) Filter.atTop
      (𝓝 (markedExpMass.toReal/120)) := by
  rw [exponential_mass_eq_simplex_volume,ENNReal.toReal_mul]
  simpa [measureReal_def] using labeled_asymptotic

#print axioms exponential_mass_eq_simplex_volume
#print axioms labeled_exp_asymptotic
end TetrahedronGeometry



namespace TetrahedronGeometry
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory Matrix
open scoped ENNReal Pointwise Topology Matrix

private lemma realizes_meas : MeasurableSet {l : Six | Realizes l} := by
  have he : {l : Six | Realizes l} =
      {l : Six | 0<∑ i,l i} ∩ {l : Six | Region ((∑ i,l i)⁻¹ • Fin.init l)} := by
    ext l
    let x:=Fin.init l
    let s:=∑ i,l i
    have hh : Fin.snoc x (s-∑ i,x i)=l := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        simp [s,x,Fin.sum_univ_castSucc,Fin.init]
      · simp [x,Fin.init]
    change Realizes l ↔ 0<s ∧ Region (s⁻¹ • x)
    constructor
    · intro hr
      have h : x∈slice s := by change Realizes _; rwa [hh]
      have hs := slice_pos h
      exact ⟨hs,(mem_slice hs x).mp h⟩
    · rintro ⟨hs,hr⟩
      have h := (mem_slice hs x).mpr hr
      change Realizes _ at h
      rwa [hh] at h
  rw [he]
  refine (isOpen_lt continuous_const (by fun_prop)).measurableSet.inter ?_
  apply isOpen_region.measurableSet.preimage
  have hm : Measurable (Fin.init : Six → Fin 5 → ℝ) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hs : Measurable (fun x : Six => ∑ i,x i) := by fun_prop
  exact hs.inv.smul hm

noncomputable def expIntegrand (l : Six) : ℝ≥0∞ :=
  {l : Six | Realizes l}.indicator (fun x => ENNReal.ofReal (Real.exp (-∑ i,x i))) l

theorem exponential_six_edges : markedExpMass = ∫⁻ l : Six, expIntegrand l := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) (Fin.last 5)).symm
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) (Fin.last 5)).symm
  have hf : Measurable expIntegrand := Measurable.indicator (by fun_prop) realizes_meas
  rw [←hm.lintegral_comp_emb e.measurableEmbedding]
  change markedExpMass = ∫⁻ a, (expIntegrand ∘ e) a ∂volume.prod volume
  rw [lintegral_prod_symm' _ (hf.comp e.measurable)]
  unfold Function.comp markedExpMass
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  have he : e (y,x)=Fin.snoc x y := Fin.insertNth_last' ..
  rw [he]
  by_cases h : Realizes (Fin.snoc x y)
  · have hsum : (∑ i,Fin.snoc x y i) = (∑ i,x i)+y := by
      rw [Fin.sum_univ_castSucc,Fin.snoc_last]; simp only [Fin.snoc_castSucc]
    simp only [expIntegrand,Set.indicator,Set.mem_ofPred_eq,h,if_true,hsum,add_comm]
  · simp [expIntegrand,h]

private def positiveOrthant : Set Six := {l | ∀ i, 0<l i}
private lemma orthant_meas : MeasurableSet positiveOrthant := by
  unfold positiveOrthant
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => (isOpen_lt continuous_const (continuous_apply i)).measurableSet)

private def squareMap (l : Six) : Six := fun i => (l i)^2
private noncomputable def squareJac (l : Six) : Six →L[ℝ] Six :=
  LinearMap.toContinuousLinearMap (Matrix.diagonal (fun i => 2*l i)).toLin'

private lemma square_deriv (x : Six) : HasFDerivAt (𝕜:=ℝ) squareMap (squareJac x) x := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have hc := (hasFDerivAt_apply (𝕜:=ℝ) i x).pow 2
  apply hc.congr_fderiv
  ext u
  simp [squareJac,Matrix.toLin'_apply,Matrix.mulVec_diagonal,two_mul]

private lemma square_det (x : Six) : (squareJac x).det=∏ i, 2*x i := by
  simp [squareJac,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin',Matrix.det_diagonal]

private lemma square_image : squareMap '' positiveOrthant=positiveOrthant := by
  ext l
  constructor
  · rintro ⟨v,hv,rfl⟩ i
    exact sq_pos_of_pos (hv i)
  · intro hl
    exact ⟨fun i => Real.sqrt (l i),fun i => Real.sqrt_pos.mpr (hl i),
      funext (fun i => Real.sq_sqrt (hl i).le)⟩

private lemma square_inj : Set.InjOn squareMap positiveOrthant := by
  intro l hl k hk h
  funext i
  have he := congrFun h i
  change (l i)^2=(k i)^2 at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (fun hn => (hl i).not_ge (hn ▸ neg_nonpos.mpr (hk i).le))

/-- Change of variables from six positive lengths to their squares. -/
theorem squared_edge_change (g : Six → ℝ≥0∞) :
    (∫⁻ q in positiveOrthant, g q) =
      ∫⁻ l in positiveOrthant, ENNReal.ofReal (∏ i,2*l i)*g (squareMap l) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume orthant_meas
    (fun l _ => (square_deriv l).hasFDerivWithinAt) square_inj g
  rw [square_image] at h
  rw [h]
  apply setLIntegral_congr_fun orthant_meas
  intro l hl
  have hp : 0 ≤ ∏ i,2*l i := Finset.prod_nonneg (fun i _ => mul_nonneg (by norm_num) (hl i).le)
  dsimp only
  rw [square_det,abs_of_nonneg hp]

end TetrahedronGeometry

namespace TetrahedronGeometry
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ENNReal Matrix

private lemma positive_squared {q : Six} (h : (fromSquared q).PosDef) (i : Fin 6) : 0<q i := by
  have hq (v : Fin 3 → ℝ) (hv : v≠0) := h.dotProduct_mulVec_pos hv
  fin_cases i
  · exact h.diag_pos (i:=0)
  · exact h.diag_pos (i:=1)
  · exact h.diag_pos (i:=2)
  · have h1 := hq ![1,-1,0] (by intro hh; have := congrFun hh 0; norm_num at this)
    simp [fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0<q 3; linarith
  · have h1 := hq ![1,0,-1] (by intro hh; have := congrFun hh 0; norm_num at this)
    simp [fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0<q 4; linarith
  · have h1 := hq ![0,1,-1] (by intro hh; have := congrFun hh 1; norm_num at this)
    simp [fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0<q 5; linarith

private noncomputable def sqWeight (q : Six) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-∑ i,Real.sqrt (q i))/(∏ i,Real.sqrt (q i)))
private noncomputable def sqIntegrand (q : Six) : ℝ≥0∞ :=
  {q : Six | (fromSquared q).PosDef}.indicator sqWeight q

private lemma remove_orthant (f : Six → ℝ≥0∞)
    (hf : ∀ v, v∉positiveOrthant → f v=0) :
    (∫⁻ x in positiveOrthant, f x)=∫⁻ x,f x := by
  rw [←lintegral_indicator orthant_meas]
  apply lintegral_congr
  intro v
  by_cases h:v∈positiveOrthant
  · exact indicator_of_mem h f
  · rw [indicator_of_notMem h f,hf v h]

/-- Six square substitutions supply a factor of 2⁶. -/
theorem squared_edge_mass : (∫⁻ q, sqIntegrand q)=64*markedExpMass := by
  have hq : (∫⁻ q in positiveOrthant,sqIntegrand q)=∫⁻ q,sqIntegrand q := by
    apply remove_orthant
    intro q hq
    apply indicator_of_notMem
    exact fun h => hq (positive_squared h)
  have hl : (∫⁻ l in positiveOrthant, expIntegrand l)=∫⁻ l,expIntegrand l := by
    apply remove_orthant
    intro l hl
    apply indicator_of_notMem
    exact fun h => hl h.1
  rw [← hq,squared_edge_change,exponential_six_edges,←hl,
     ←lintegral_const_mul' (64:ℝ≥0∞) _ (by norm_num)]
  apply setLIntegral_congr_fun orthant_meas
  intro l hl
  dsimp only
  have hs (i : Fin 6) : Real.sqrt (squareMap l i)=l i := Real.sqrt_sq (hl i).le
  have hd : (∏ i,l i)≠0 := (Finset.prod_pos (fun i _ => hl i)).ne'
  by_cases h : (fromSquared (squareMap l)).PosDef
  · have hr := (realizes_iff_gram_posDef l).mpr ⟨hl,h⟩
    simp only [sqIntegrand,expIntegrand,Set.indicator,Set.mem_ofPred_eq,h,hr,if_true,sqWeight,hs]
    have hp : 0≤∏ i,2*l i := Finset.prod_nonneg (fun i _ => mul_nonneg (by norm_num) (hl i).le)
    rw [← ENNReal.ofReal_mul hp,← ENNReal.ofReal_ofNat (n:=64),← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [Finset.prod_mul_distrib]
    norm_num
    field_simp
  · have hn : ¬Realizes l := fun hh => h ((realizes_iff_gram_posDef l).mp hh).2
    simp [sqIntegrand,expIntegrand,h,hn]

/-- Coordinates in lower-triangular reading order of the symmetric Gram matrix. -/
noncomputable def gramBlock (x : Six) : Mat := !![x 0,x 1,x 3;x 1,x 2,x 4;x 3,x 4,x 5]
private noncomputable def toLengths : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1,0,0,0,0,0; 0,0,1,0,0,0; 0,0,0,0,0,1;
     1,-2,1,0,0,0; 1,0,0,-2,0,1; 0,0,1,0,-2,1]

private lemma toLengths_read (x : Six) : toLengths.toLin' x=readGram (gramBlock x) := by
  funext i
  fin_cases i <;> simp [toLengths,readGram,gramBlock,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ] <;> ring
private lemma lengths_inverse (x : Six) : fromSquared (toLengths.toLin' x)=gramBlock x := by
  rw [toLengths_read]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fromSquared,readGram,gramBlock]
private lemma lengths_volume : |toLengths.det⁻¹|=1/8 := by
  let e : Fin 6 ≃ Fin 6 := ⟨![0,2,5,1,3,4], ![0,3,1,4,5,2],
      by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩
  let M := toLengths.submatrix (Equiv.refl (Fin 6)) e
  have ha : |M.det|=|toLengths.det| := Matrix.abs_det_submatrix_equiv_equiv _ _ _
  have hd : M.det = -8 := by
    rw [Matrix.det_of_isLowerTriangular]
    · norm_num [M,e,toLengths,Matrix.submatrix,Fin.prod_univ_succ]
      change (1:ℝ)*(1*(2*((-2)*(-2))))=8
      norm_num
    · intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  rw [abs_inv,←ha,hd]
  norm_num

/-- The original marked exponential mass expressed in six independent symmetric
Gram entries. Here 8 is the net Jacobian from squaring lengths and reading Gram entries. -/
theorem gram_integral_mass : (∫⁻ x in {x : Six | (gramBlock x).PosDef},
    sqWeight (readGram (gramBlock x)))=8*markedExpMass := by
  have hd : toLengths.det≠0 := by intro h; have := lengths_volume; norm_num [h] at this
  have hu := toLengths.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
  let e := (toLengths.toLinearEquiv' hu.invertible).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hh := e.measurableEmbedding.lintegral_map (μ:=volume) sqIntegrand
  change (∫⁻ y,sqIntegrand y ∂Measure.map toLengths.toLin' volume) =
    ∫⁻ x,sqIntegrand (toLengths.toLin' x) at hh
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hd,lintegral_smul_measure,lengths_volume,squared_edge_mass] at hh
  have hpd : MeasurableSet {x : Six | (gramBlock x).PosDef} := by
    have symm (x : Six) : (gramBlock x).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gramBlock,Matrix.conjTranspose_apply]
    have eq : {x : Six | (gramBlock x).PosDef}={x | 0<x 0 ∧ 0<x 0*x 2-(x 1)^2 ∧ 0<(gramBlock x).det} := by
      ext x
      exact sym3_pos (x 0) (x 1) (x 3) (x 2) (x 4) (x 5)
    rw [eq]
    apply IsOpen.measurableSet
    apply IsOpen.inter (isOpen_lt continuous_const (continuous_apply 0))
    apply IsOpen.inter (isOpen_lt continuous_const (show Continuous (fun x : Six => x 0*x 2-(x 1)^2) by fun_prop))
    exact isOpen_lt continuous_const (show Continuous (fun x : Six => (gramBlock x).det) by
      simp [gramBlock,Matrix.det_fin_three]; fun_prop)
  rw [← lintegral_indicator hpd]
  have heq : (fun x : Six => sqIntegrand (toLengths.toLin' x)) =
      {x : Six | (gramBlock x).PosDef}.indicator (fun x => sqWeight (readGram (gramBlock x))) := by
    funext x
    unfold sqIntegrand
    simp only [Set.indicator,Set.mem_ofPred_eq]
    by_cases hx : (gramBlock x).PosDef
    · have hh : (fromSquared (toLengths.toLin' x)).PosDef := by rwa [lengths_inverse]
      rw [if_pos hh,if_pos hx,toLengths_read]
    · have hh : ¬(fromSquared (toLengths.toLin' x)).PosDef := by rwa [lengths_inverse]
      rw [if_neg hh,if_neg hx]
  rw [heq] at hh
  rw [←hh]
  change ENNReal.ofReal (1/8)*(64*markedExpMass)=8*markedExpMass
  rw [←mul_assoc,←ENNReal.ofReal_ofNat 64,←ENNReal.ofReal_mul (by norm_num)]
  norm_num
#print axioms gram_integral_mass
end TetrahedronGeometry




/-!
# Cholesky coordinates in the three-dimensional matrix gamma integral
Hrishikesh Huilgolkar. The six coordinates below list the independent
entries in the lower triangular part of a symmetric real Gram matrix.
-/
namespace TetrahedronGamma
open Real Matrix Set MeasureTheory
open scoped Matrix ENNReal
abbrev V := Fin 6 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
noncomputable def block (x : V) : M :=
  !![x 0,x 1,x 3; x 1,x 2,x 4; x 3,x 4,x 5]
private def lower (x : V) : M := !![x 0,0,0; x 1,x 2,0; x 3,x 4,x 5]
private def cone : Set V := {v|0<v 0 ∧ 0<v 2 ∧ 0<v 5}
def pdCone : Set V := {x | (block x).PosDef}
private def chol (v : V) : V :=
  ![(v 0)^2,v 0*v 1,(v 1)^2+(v 2)^2,v 0*v 3,v 1*v 3+v 2*v 4,(v 3)^2+(v 4)^2+(v 5)^2]

private lemma gram_eq (v : V) : block (chol v)=lower v * (lower v).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,chol,lower,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

private lemma late_det (u v w p q f : ℝ) :
    (block ![u^2,u*v,v^2+w^2,u*p,v*p+w*q,f]).det=(u*w)^2*(f-p^2-q^2) := by
  simp [block,Matrix.det_fin_three]; ring

private theorem chol_image : chol '' cone=pdCone := by
  classical
  ext x
  constructor
  · rintro ⟨v,⟨hu,hw,hr⟩,rfl⟩
    change (block (chol v)).PosDef
    rw [gram_eq]
    apply (Matrix.posSemidef_self_mul_conjTranspose (lower v)).posDef_iff_det_ne_zero.mpr
    rw [Matrix.det_mul,Matrix.det_conjTranspose]
    have h1 : (lower v).det ≠ 0 := by
      simp [lower,Matrix.det_fin_three,hu.ne',hw.ne',hr.ne']
    simp [h1]
  · intro hx
    change (block x).PosDef at hx
    let u := Real.sqrt (x 0)
    have ha : 0<x 0 := hx.diag_pos (i:=0)
    have hu : 0<u := Real.sqrt_pos.mpr ha
    have hu2 : u^2=x 0 := Real.sq_sqrt ha.le
    let v := x 1/u
    have huv : u*v=x 1 := by dsimp [v]; field_simp
    have hm := (hx.submatrix (Fin.castSucc_injective (n:=2))).det_pos
    change 0<det (Matrix.submatrix _ _ _) at hm
    simp [block,Matrix.det_fin_two,Matrix.submatrix] at hm
    have hN : 0<x 2-v^2 := by
      apply pos_of_mul_pos_right (a:=u^2) _ (sq_nonneg _)
      calc 0 < x 0*x 2-x 1*x 1 := sub_pos.mpr hm
           _ = u^2*(x 2-v^2) := by rw [←hu2,←huv]; ring
    let w:=Real.sqrt (x 2-v^2)
    have hw : 0<w := Real.sqrt_pos.mpr hN
    have hw0 : w^2=x 2-v^2 := Real.sq_sqrt hN.le
    have hvw : v^2+w^2=x 2 := by linarith
    let p:=x 3/u
    have hup : u*p=x 3 := by dsimp [p]; field_simp
    let q:=(x 4-v*p)/w
    have hpq : v*p+w*q=x 4 := by dsimp [q]; field_simp; ring
    have he : ![u^2,u*v,v^2+w^2,u*p,v*p+w*q,x 5]=x := by
      funext i
      fin_cases i <;> simp [hu2,huv,hvw,hup,hpq]
    have hh := late_det u v w p q (x 5)
    rw [he] at hh
    have hz : 0<x 5-p^2-q^2 := pos_of_mul_pos_right (hh ▸ hx.det_pos) (sq_nonneg _)
    let r:=Real.sqrt (x 5-p^2-q^2)
    have hr : 0<r := Real.sqrt_pos.mpr hz
    have hr0 : r^2=x 5-p^2-q^2 := Real.sq_sqrt hz.le
    exact ⟨![u,v,w,p,q,r],⟨hu,hw,hr⟩,by
      funext i
      fin_cases i <;> simp [chol,hu2,huv,hvw,hup,hpq]; linarith⟩

private theorem chol_inj : InjOn chol cone := by
  intro a ha b hb h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  simp [chol] at h0 h1 h2 h3 h4 h5
  have hsq {x y : ℝ} (hx : 0<x) (hy : 0<y) (h : x^2=y^2) : x=y :=
     (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right (by linarith)
  have h00 := hsq ha.1 hb.1 h0
  rw [h00] at h1 h3
  have h11 := mul_left_cancel₀ hb.1.ne' h1
  have h33 := mul_left_cancel₀ hb.1.ne' h3
  rw [h11] at h2
  have h22 := hsq ha.2.1 hb.2.1 (add_left_cancel h2)
  rw [h11,h33,h22] at h4
  have h44 := mul_left_cancel₀ hb.2.1.ne' (add_left_cancel h4)
  rw [h33,h44] at h5
  have h55 := hsq ha.2.2 hb.2.2 (add_left_cancel h5)
  funext i
  fin_cases i
  exacts [h00,h11,h22,h33,h44,h55]

private noncomputable def jacMat (x : V) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![2*x 0,0,0,0,0,0; x 1,x 0,0,0,0,0; 0,2*x 1,2*x 2,0,0,0;
     x 3,0,0,x 0,0,0; 0,x 3,x 4,x 1,x 2,0; 0,0,0,2*x 3,2*x 4,2*x 5]

private noncomputable def jacobian (x : V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (jacMat x).toLin'

private lemma derivative (x : V) : HasFDerivAt (𝕜:=ℝ) chol (jacobian x) x := by
  have h (i : Fin 6) := hasFDerivAt_apply (𝕜:=ℝ) i x
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · apply ((h 0).pow 2).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]
  · apply ((h 0).mul (h 1)).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
  · apply (((h 1).pow 2).add ((h 2).pow 2)).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]
  · apply ((h 0).mul (h 3)).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
  · apply (((h 1).mul (h 3)).add ((h 2).mul (h 4))).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
  · apply ((((h 3).pow 2).add ((h 4).pow 2)).add ((h 5).pow 2)).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring

private lemma det_jac (x : V) : (jacobian x).det=8*(x 0)^3*(x 2)^2*x 5 := by
  rw [jacobian,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin',Matrix.det_of_isLowerTriangular]
  · simp [jacMat,Fin.prod_univ_succ]; ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private lemma cone_meas : MeasurableSet cone := by
  apply IsOpen.measurableSet
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 2)).inter (isOpen_lt continuous_const (continuous_apply 5)))

theorem cholesky_change (f : V → ℝ≥0∞) :
    (∫⁻ x in pdCone,f x)=
       ∫⁻ v in cone, ENNReal.ofReal (8*(v 0)^3*(v 2)^2*v 5)*f (chol v) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume cone_meas
    (fun x _ => (derivative x).hasFDerivWithinAt) chol_inj f
  rw [chol_image] at h
  rw [h]
  apply setLIntegral_congr_fun cone_meas
  intro v hv
  have h0:=hv.1
  have h2:=hv.2.1
  have h5:=hv.2.2
  dsimp only
  rw [det_jac,abs_of_pos (by positivity)]
#print axioms cholesky_change
private def powerIndex : Fin 6 → ℕ := ![3,0,2,0,0,1]
private def support (i : Fin 6) : Set ℝ := if powerIndex i=0 then univ else Ioi 0
private noncomputable def moment (i : Fin 6) (z : ℝ) := z^(powerIndex i)*exp (-z^2)

private lemma cone_eq : cone=univ.pi support := by
  ext v
  simp only [Set.mem_univ_pi]
  constructor
  · intro hv i
    fin_cases i <;> simp [support,powerIndex,hv.1,hv.2.1,hv.2.2]
  · intro h
    exact ⟨h 0,h 2,h 5⟩

private lemma moment_int (i : Fin 6) : IntegrableOn (moment i) (support i) := by
  rw [support]
  split_ifs with h
  · rw [integrableOn_univ]
    change Integrable (fun z : ℝ => z^powerIndex i*exp (-z^2))
    simpa [h] using (integrable_exp_neg_mul_sq (b:=1) (by norm_num))
  · change IntegrableOn (fun z : ℝ => z^powerIndex i*exp (-z^2)) (Ioi 0)
    simpa only [Real.rpow_natCast,Real.rpow_ofNat] using
       (integrableOn_rpow_mul_exp_neg_rpow (s:=(powerIndex i : ℝ)) (p:=2) (by have := Nat.cast_nonneg (α:=ℝ) (powerIndex i); linarith) (by norm_num))

private lemma first_moment (n : ℕ) :
    (∫ z in Ioi (0:ℝ),z^n*exp (-z^2))=1/2*Real.Gamma (((n:ℝ)+1)/2) := by
  simpa only [Real.rpow_natCast,Real.rpow_ofNat] using
     (integral_rpow_mul_exp_neg_rpow (p:=2) (q:=(n:ℝ)) (by norm_num) (by have := Nat.cast_nonneg (α:=ℝ) n; linarith))

private lemma norm_moments : (∏ i, ∫ z in support i,moment i z)=Real.pi^2/16 := by
  have gaussian : (∫ z:ℝ,exp (-z^2))=Real.sqrt Real.pi := by simpa using integral_gaussian 1
  have ga : Real.Gamma ((3:ℝ)/2) = (1/2)*Real.sqrt Real.pi := by
    rw [show (3:ℝ)/2=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  have hm1 : (∫ z in Ioi (0:ℝ),z*exp (-z^2))=1/2 := by
    have := first_moment 1
    norm_num at this ⊢; exact this
  simp only [Fin.prod_univ_succ]
  simp [support,powerIndex,moment,hm1,first_moment,gaussian]
  norm_num [ga,Real.Gamma_nat_eq_factorial]
  conv_rhs => rw [←Real.sq_sqrt Real.pi_pos.le]
  ring

private lemma exp_chol (v : V) : exp (-(block (chol v)).trace) =
    ∏ i, exp (-(v i)^2) := by
  rw [←Real.exp_sum]
  congr 1
  simp [block,chol,Matrix.trace,Fin.sum_univ_succ]; ring

/-- The real rank-three matrix-gamma constant in independent symmetric coordinates. -/
theorem identity_matrix_gamma :
    (∫⁻ x in pdCone, ENNReal.ofReal (exp (-(block x).trace)))=ENNReal.ofReal (Real.pi^2/2) := by
  rw [cholesky_change]
  let μ : Fin 6 → Measure ℝ := fun i => volume.restrict (support i)
  have hvol : volume.restrict cone=Measure.pi μ := by
    change (Measure.pi (fun _ : Fin 6 => (volume : Measure ℝ))).restrict cone=_
    rw [cone_eq,Measure.restrict_pi_pi]
  have hprod : Integrable (fun v : V => ∏ i, moment i (v i)) (Measure.pi μ) :=
    Integrable.fintype_prod moment_int
  have hpos : 0 ≤ᵐ[Measure.pi μ] fun v : V => 8*∏ i, moment i (v i) := by
    rw [←hvol]
    filter_upwards [ae_restrict_mem (μ:=volume) cone_meas] with v hv
    simp [moment,powerIndex,Fin.prod_univ_succ]
    have h0:=hv.1
    have h5:=hv.2.2
    positivity
  calc
    _ = ∫⁻ v in cone, ENNReal.ofReal (8*∏ i, moment i (v i)) := by
      apply setLIntegral_congr_fun cone_meas
      intro v hv
      dsimp only
      have h0:=hv.1
      have h5:=hv.2.2
      rw [← ENNReal.ofReal_mul (by positivity), exp_chol]
      congr 1
      simp [moment,powerIndex,Fin.prod_univ_succ]; ring
    _ = ENNReal.ofReal (8*(∏ i, ∫ z in support i,moment i z)) := by
      rw [hvol,←ofReal_integral_eq_lintegral_ofReal (hprod.const_mul 8) hpos,
         integral_const_mul,integral_fintype_prod_eq_prod]
    _ = _ := by rw [norm_moments]; congr 1; ring
#print axioms identity_matrix_gamma


private noncomputable def congrMat (v : V) : Matrix (Fin 6) (Fin 6) ℝ :=
  let u:=v 0; let a:=v 1; let w:=v 2; let p:=v 3; let q:=v 4; let r:=v 5
  !![u^2,2*u*a,a^2,2*u*p,2*a*p,p^2;
     0,u*w,a*w,u*q,a*q+p*w,p*q;
     0,0,w^2,0,2*w*q,q^2;
     0,0,0,u*r,a*r,p*r;
     0,0,0,0,w*r,q*r;
     0,0,0,0,0,r^2]
private lemma conjugate (v x : V) : block ((congrMat v).toLin' x) =
    (lower v).conjTranspose * block x * lower v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [congrMat,block,lower,Matrix.toLin'_apply,dotProduct,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
private lemma congr_det (v : V) : (congrMat v).det=(v 0*v 2*v 5)^4 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [congrMat,Fin.prod_univ_succ]; ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private lemma linear_scale (G : Matrix (Fin 6) (Fin 6) ℝ) (hd : G.det≠0) (f : V→ℝ≥0∞) :
    (∫⁻ x, f (G.toLin' x))=ENNReal.ofReal |G.det⁻¹| *(∫⁻ y,f y) := by
  have hu : IsUnit G := G.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
  let e := (G.toLinearEquiv' hu.invertible).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have h := e.measurableEmbedding.lintegral_map (μ:=volume) f
  change (∫⁻ y,f y ∂Measure.map G.toLin' volume)=∫⁻ x,f (G.toLin' x) at h
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hd,lintegral_smul_measure] at h
  exact h.symm

/-- Real rank-three matrix gamma for every positive definite parameter, using the
six independent entries of a real symmetric matrix as Lebesgue coordinates. -/
theorem matrix_gamma (a : V) (ha : a∈pdCone) :
    (∫⁻ x in pdCone, ENNReal.ofReal (exp (-(block a * block x).trace))) =
      ENNReal.ofReal (Real.pi^2/(2*(block a).det^2)) := by
  classical
  obtain ⟨v,hv,he⟩ := (show a∈chol '' cone by rwa [chol_image])
  subst a
  have hpos : 0<v 0*v 2*v 5 := mul_pos (mul_pos hv.1 hv.2.1) hv.2.2
  have hda : (block (chol v)).det=(v 0*v 2*v 5)^2 := by
    rw [gram_eq,Matrix.det_mul,Matrix.det_conjTranspose]
    simp [lower,Matrix.det_fin_three]; ring
  have hd : (congrMat v).det≠0 := by rw [congr_det]; positivity
  have hu : IsUnit (lower v) := by
    apply (lower v).isUnit_iff_isUnit_det.mpr
    apply isUnit_iff_ne_zero.mpr
    simpa [lower,Matrix.det_fin_three] using hpos.ne'
  have hpre (x : V) : (congrMat v).toLin' x∈pdCone ↔ x∈pdCone := by
    change (block _).PosDef ↔ (block x).PosDef
    rw [conjugate]
    exact hu.posDef_star_left_conjugate_iff
  have htr (x : V) : (block ((congrMat v).toLin' x)).trace=(block (chol v)*block x).trace := by
    rw [conjugate,gram_eq,Matrix.trace_mul_cycle]
  let f : V→ℝ≥0∞ := pdCone.indicator (fun x => ENNReal.ofReal (exp (-(block x).trace)))
  have heq := linear_scale (congrMat v) hd f
  have hmeas : MeasurableSet pdCone := by
    rw [←chol_image]
    exact (cone_meas.image_of_continuousOn_injOn (by
      unfold chol; fun_prop) chol_inj)
  have hvf : (∫⁻ y, f y) = ENNReal.ofReal (Real.pi^2/2) := by
    rw [← identity_matrix_gamma]; exact lintegral_indicator hmeas _
  rw [hvf,congr_det,abs_of_pos (inv_pos.mpr (pow_pos hpos 4)),←ENNReal.ofReal_mul (by positivity)] at heq
  have hfun : (fun x : V => f ((congrMat v).toLin' x)) =
      pdCone.indicator (fun x => ENNReal.ofReal (exp (-(block (chol v)*block x).trace))) := by
    funext x
    by_cases hx : x∈pdCone
    · simp only [f,Set.indicator_of_mem hx,Set.indicator_of_mem ((hpre x).mpr hx),htr]
    · simp only [f,Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt (hpre x).mp hx)]
  rw [hfun,lintegral_indicator hmeas] at heq
  rw [heq,hda]
  congr 1
  ring
#print axioms matrix_gamma


end TetrahedronGamma



/-!
# The scalar Schwinger identity in the broken-stick integral

Hrishikesh Huilgolkar. This verifies an analytic input used in Vamshi
Jandhyala's 2026 tetrahedron integral. The proof pairs the substitutions
u ↦ a/u and u ↦ u−a/u in a positive Gaussian integral.
-/
namespace TetrahedronSchwinger
open Real MeasureTheory Set
open scoped ENNReal Topology
private noncomputable def ψ (a u : ℝ) := u-a/u
private noncomputable def gaussian (x : ℝ) := ENNReal.ofReal (Real.exp (-x^2))

private lemma reduce_lintegral {f df : ℝ → ℝ} {target : Set ℝ} (hg : f '' Ioi 0=target)
    (hd : ∀ x : ℝ, 0<x → HasDerivAt f (df x) x) (hj : InjOn f (Ioi 0)) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in target, g x = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (|df u|)*g (f u) := by
  rw [←hg]
  exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (fun u hu => (hd _ hu).hasDerivWithinAt) hj g

private lemma reciprocal_substitution (a : ℝ) (ha : 0<a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi (0:ℝ), g u = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (a/u^2)*g (a/u) := by
  have he : (fun u : ℝ => a/u) '' Ioi 0=Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact div_pos ha hu
    · intro hx
      refine ⟨a/x,div_pos ha hx,?_⟩
      field_simp
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt (fun x : ℝ => a/x) (-(a/x^2)) x := by
    have hdx : HasDerivAt (fun y : ℝ => a/y) ((0*x-a*1)/x^2) x :=
      (hasDerivAt_const x a).div (hasDerivAt_id x) hx.ne'
    simpa only [zero_mul,mul_one,zero_sub,neg_div] using hdx
  have hj : InjOn (fun u : ℝ => a/u) (Ioi 0) := by
    intro x hx y hy h
    have hh := (div_eq_div_iff hx.ne' hy.ne').mp h
    nlinarith
  rw [reduce_lintegral he hd hj g]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp [abs_of_nonpos (neg_nonpos.mpr (div_nonneg ha.le (sq_nonneg u)))]

private theorem psi_range {a : ℝ} (ha : 0<a) : ψ a '' Ioi 0=univ := by
  apply Set.eq_univ_of_forall
  intro y
  let t := Real.sqrt (y^2+4*a)
  have ht : 0≤t := Real.sqrt_nonneg _
  have ht2 : t^2=y^2+4*a := Real.sq_sqrt (by positivity)
  have hy : 0<y+t := by
    by_contra! h
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr (show y≤t by linarith))]
  refine ⟨(y+t)/2,by exact half_pos hy,?_⟩
  unfold ψ
  field_simp
  nlinarith

private lemma psi_deriv (a x : ℝ) (hx : 0<x) :
    HasDerivAt (ψ a) (1+a/x^2) x := by
  have hdx : HasDerivAt (ψ a) (1-(0*x-a*1)/x^2) x :=
    (hasDerivAt_id x).sub ((hasDerivAt_const x a).div (hasDerivAt_id x) hx.ne')
  simpa only [zero_mul,mul_one,zero_sub,neg_div,sub_neg_eq_add] using hdx

private lemma psi_inj (a : ℝ) (ha : 0<a) : InjOn (ψ a) (Ioi 0) := by
  have h : StrictMonoOn (ψ a) (Ioi 0) := by
    intro x hx y hy hxy
    have hd : a/y < a/x := div_lt_div_of_pos_left ha hx hxy
    unfold ψ
    linarith
  exact h.injOn

private theorem gaussian_mass : (∫⁻ x : ℝ, gaussian x)=ENNReal.ofReal (Real.sqrt Real.pi) := by
  have hi := integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)
  have hh := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le)
  have hG : (∫ x : ℝ, Real.exp (-x^2))=Real.sqrt Real.pi := by simpa using integral_gaussian 1
  simpa [gaussian,hG] using hh.symm

/-- The transformed Gaussian on the positive half-line has exactly half
the full Gaussian mass. -/
theorem paired_half_gaussian {a : ℝ} (ha : 0<a) :
    2*(∫⁻ u in Ioi (0:ℝ), gaussian (ψ a u)) = ENNReal.ofReal (Real.sqrt Real.pi) := by
  let g := fun u => gaussian (ψ a u)
  have hm : Measurable g := by unfold g gaussian ψ; fun_prop
  have hg := reciprocal_substitution a ha g
  have hpair : (∫⁻ u in Ioi (0:ℝ), g u) =
      ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (a/u^2)*g u := by
    rw [hg]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hw : ψ a (a/u) = -ψ a u := by unfold ψ; field_simp; ring
    simp [g,gaussian,hw]
  have hh := reduce_lintegral (psi_range ha) (psi_deriv a) (psi_inj a ha) gaussian
  rw [Measure.restrict_univ,gaussian_mass] at hh
  rw [hh]
  calc
    2 * (∫⁻ u in Ioi (0:ℝ), g u) = (∫⁻ u in Ioi (0:ℝ), g u) +
        ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (a/u^2)*g u := by rw [←hpair,two_mul]
    _ = ∫⁻ u in Ioi (0:ℝ), g u+ENNReal.ofReal (a/u^2)*g u := (lintegral_add_left hm _).symm
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hn : 0≤a/u^2 := div_nonneg ha.le (sq_nonneg _)
      change g u+ENNReal.ofReal (a/u^2)*g u=ENNReal.ofReal (|1+a/u^2|)*g u
      rw [abs_of_nonneg (by linarith : 0≤1+a/u^2),ENNReal.ofReal_add (by norm_num) hn,
        add_mul,ENNReal.ofReal_one,one_mul]

/-- The Schwinger representation in the source paper, with its normalizing
factor moved to the right. All integrals in this statement are nonnegative. -/
theorem schwinger (l : ℝ) (hl : 0<l) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((Real.sqrt t)⁻¹*
        Real.exp (-(t*l^2)-1/(4*t)))) =
        ENNReal.ofReal (Real.sqrt Real.pi * Real.exp (-l)/l) := by
  let f := fun u : ℝ => (u/l)^2
  have hmap : f '' Ioi 0=Ioi 0 := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact sq_pos_of_pos (div_pos hu hl)
    · intro ht
      refine ⟨l*Real.sqrt t,mul_pos hl (Real.sqrt_pos.mpr ht),?_⟩
      simp [f,hl.ne',Real.sq_sqrt ht.le]
  have hder (u : ℝ) (_ : 0<u) : HasDerivAt f (2*u/l^2) u := by
    have h1 : HasDerivAt (fun v:ℝ => v/l) (1/l) u := (hasDerivAt_id u).div_const l
    have h2 : HasDerivAt f ((2:ℝ)*(u/l)^(2-1:ℕ)*(1/l)) u := h1.pow 2
    convert h2 using 1
    ring
  have hinj : InjOn f (Ioi 0) := by
    intro u hu v hv hh
    have he : u/l=v/l := by
      have hp := div_pos hu hl
      have hq := div_pos hv hl
      change (u/l)^2=(v/l)^2 at hh
      nlinarith [sq_nonneg (u/l-v/l)]
    exact (div_left_inj' hl.ne').mp he
  rw [reduce_lintegral hmap hder hinj]
  let g := fun u => gaussian (ψ (l/2) u)
  have hg : Measurable g := by unfold g gaussian ψ; fun_prop
  calc
    _ = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-l)/l)*(2*g u) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu' : 0<u := hu
      have hv := div_pos hu' hl
      have hz : -((u/l)^2*l^2)-1/(4*(u/l)^2) = -l-(ψ (l/2) u)^2 := by
        unfold ψ
        field_simp
        ring
      have ha : 0≤2*u/l^2 := by positivity
      change ENNReal.ofReal (|2*u/l^2|)*ENNReal.ofReal
         ((Real.sqrt ((u/l)^2))⁻¹*Real.exp (-((u/l)^2*l^2)-1/(4*(u/l)^2))) = ENNReal.ofReal (Real.exp (-l)/l)*(2*g u)
      rw [abs_of_nonneg ha,Real.sqrt_sq hv.le,hz,sub_eq_add_neg,Real.exp_add]
      unfold g gaussian
      rw [←ENNReal.ofReal_mul ha, show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
        ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = _ := by
      have h2 : Measurable (fun u => 2*g u) := measurable_const.mul hg
      rw [lintegral_const_mul (f:=fun u => 2*g u) _ h2,lintegral_const_mul 2 hg,
        paired_half_gaussian (half_pos hl),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

#print axioms schwinger
end TetrahedronSchwinger




namespace TetrahedronTransform
open MeasureTheory Matrix Set Real TetrahedronGeometry TetrahedronGamma
open scoped ENNReal Matrix
private lemma product_integral {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i,SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i,Measurable (f i)) :
    (∫⁻ x : Fin n → ℝ, ∏ i,f i (x i) ∂Measure.pi μ)=∏ i,∫⁻ z,f i z ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hm := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [←hm.lintegral_comp_emb E.measurableEmbedding]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero]
    rw [lintegral_prod_mul (g:=fun y : Fin n→ℝ => ∏ i,f i.succ (y i)) (hf 0).aemeasurable ((Finset.measurable_prod _ (fun i _=>(hf i.succ).comp (measurable_pi_apply i))).aemeasurable),ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ)]

private noncomputable def posMeasure : Measure ℝ := volume.restrict (Ioi 0)
private instance : SigmaFinite posMeasure := by unfold posMeasure; infer_instance
private noncomputable def paramMeasure : Measure Six := Measure.pi (fun _ => posMeasure)
private instance : SigmaFinite paramMeasure := by unfold paramMeasure; infer_instance
private noncomputable def schFactor (q t : ℝ) :=
  ENNReal.ofReal ((Real.sqrt t)⁻¹*Real.exp (-(t*q)-1/(4*t)))
private noncomputable def joint (x t : Six) :=
  ∏ i, schFactor (readGram (gramBlock x) i) (t i)

private lemma qprod (q : Six) (hq : ∀ i,0<q i) :
    (∫⁻ t,∏ i,schFactor (q i) (t i) ∂paramMeasure)=ENNReal.ofReal (Real.pi^3)*sqWeight q := by
  unfold paramMeasure
  rw [product_integral _ _ (fun _ => by unfold schFactor; fun_prop)]
  have hs (i : Fin 6) : (∫⁻ t,schFactor (q i) t ∂posMeasure) =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.exp (-Real.sqrt (q i))/Real.sqrt (q i)) := by
    simpa [posMeasure,schFactor,Real.sq_sqrt (hq i).le] using
      TetrahedronSchwinger.schwinger (Real.sqrt (q i)) (Real.sqrt_pos.mpr (hq i))
  simp_rw [hs]
  have hn (i : Fin 6) : 0≤Real.sqrt Real.pi*Real.exp (-Real.sqrt (q i))/Real.sqrt (q i) := by positivity
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _=>hn i),sqWeight,←ENNReal.ofReal_mul (by positivity),
    Finset.prod_div_distrib,Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_neg_distrib]
  congr 1
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show Real.sqrt Real.pi^6=(Real.sqrt Real.pi^2)^3 by ring,Real.sq_sqrt Real.pi_pos.le]
  ring

private noncomputable def precision (t : Six) : Six :=
  ![t 0+t 3+t 4,-t 3,t 1+t 3+t 5,-t 4,-t 5,t 2+t 4+t 5]
private lemma energy (x t : Six) : (block (precision t)*gramBlock x).trace =
    ∑ i,t i*readGram (gramBlock x) i := by
  simp [block,precision,readGram,gramBlock,Matrix.trace,Fin.sum_univ_succ]; ring

private lemma precision_pos {t : Six} (ht : ∀ i,0<t i) : precision t∈pdCone := by
  change (block (precision t)).PosDef
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [block,precision,Matrix.conjTranspose_apply]
  · intro v hv
    have e : star v ⬝ᵥ (block (precision t) *ᵥ v) =
        t 0*(v 0)^2+t 1*(v 1)^2+t 2*(v 2)^2+
        t 3*(v 0-v 1)^2+t 4*(v 0-v 2)^2+t 5*(v 1-v 2)^2 := by
      simp [block,precision,dotProduct,Matrix.mulVec,Fin.sum_univ_succ]; ring
    rw [e]
    have nn (i : Fin 6) (y : ℝ) : 0≤t i*y^2 := mul_nonneg (ht i).le (sq_nonneg _)
    have hn : ∃ i,v i≠0 := by by_contra! h; exact hv (funext h)
    obtain ⟨i,hi⟩ := hn
    have hd : 0<t 0*(v 0)^2+t 1*(v 1)^2+t 2*(v 2)^2 := by
      fin_cases i
      · change v 0 ≠ 0 at hi
        have := mul_pos (ht 0) (sq_pos_of_ne_zero hi); linarith [nn 1 (v 1),nn 2 (v 2)]
      · change v 1 ≠ 0 at hi
        have := mul_pos (ht 1) (sq_pos_of_ne_zero hi); linarith [nn 0 (v 0),nn 2 (v 2)]
      · change v 2 ≠ 0 at hi
        have := mul_pos (ht 2) (sq_pos_of_ne_zero hi); linarith [nn 0 (v 0),nn 1 (v 1)]
    linarith [nn 3 (v 0-v 1),nn 4 (v 0-v 2),nn 5 (v 1-v 2)]
end TetrahedronTransform


namespace TetrahedronTransform
open MeasureTheory Matrix Set Real TetrahedronGeometry TetrahedronGamma
open scoped ENNReal Matrix

private noncomputable def paramWeight (t : Six) : ℝ :=
  ∏ i,(Real.sqrt (t i))⁻¹*Real.exp (-1/(4*t i))
private lemma joint_factor (x t : Six) : joint x t =
    ENNReal.ofReal (paramWeight t) * ENNReal.ofReal (Real.exp (-(block (precision t)*gramBlock x).trace)) := by
  have hn (i : Fin 6) : 0≤(Real.sqrt (t i))⁻¹*Real.exp (-(t i*readGram (gramBlock x) i)-1/(4*t i)) := by positivity
  have hp : 0≤paramWeight t := Finset.prod_nonneg (fun _ _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
  rw [←ENNReal.ofReal_mul hp]
  simp only [joint,schFactor,←ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i),
    energy,←Finset.sum_neg_distrib,Real.exp_sum,paramWeight,←Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_assoc,←Real.exp_add]
  ring_nf

private lemma param_ae : ∀ᵐ t ∂paramMeasure, ∀ i,0<t i := by
  have eq : paramMeasure=(volume : Measure Six).restrict (univ.pi (fun _ => Ioi 0)) := by
    change Measure.pi (fun _ : Fin 6 => (volume : Measure ℝ).restrict (Ioi 0))=(Measure.pi (fun _ : Fin 6 => (volume : Measure ℝ))).restrict _
    rw [Measure.restrict_pi_pi]
  rw [eq]
  filter_upwards [ae_restrict_mem (μ:=volume) (MeasurableSet.univ_pi (fun _=>measurableSet_Ioi))] with x hx
  exact fun i => hx i (mem_univ i)

/-- Six Schwinger transforms and the rank-three matrix-gamma integral,
in positive Schwinger coordinates before inversion of the six coordinates. -/
theorem exponential_to_schwinger_parameters :
    ENNReal.ofReal (Real.pi^3) * (8*markedExpMass) =
      ∫⁻ t, ENNReal.ofReal (paramWeight t * (Real.pi^2/(2*(block (precision t)).det^2))) ∂paramMeasure := by
  rw [←gram_integral_mass,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hraw (x : Six) (hx : x∈pdCone) : ∀ i,0<readGram (gramBlock x) i := by
    rw [←toLengths_read]
    exact positive_squared (by rwa [lengths_inverse])
  have hj : Measurable (Function.uncurry joint) := by
    unfold Function.uncurry joint schFactor readGram gramBlock
    apply Finset.measurable_prod
    intro i hi
    fin_cases i <;> simp <;> fun_prop
  calc
    _ = ∫⁻ x in pdCone, ∫⁻ t, joint x t ∂paramMeasure := by
      apply setLIntegral_congr_fun (s:={x : Six | (gramBlock x).PosDef})
      · change MeasurableSet pdCone
        rw [←chol_image]
        exact cone_meas.image_of_continuousOn_injOn (by unfold chol; fun_prop) chol_inj
      · intro x hx
        exact (qprod (readGram (gramBlock x)) (hraw x hx)).symm
    _ = ∫⁻ t, (∫⁻ x in pdCone, joint x t) ∂paramMeasure := lintegral_lintegral_swap hj.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [param_ae] with t ht
      simp_rw [joint_factor]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      change ENNReal.ofReal (paramWeight t)*(∫⁻ x in pdCone,ENNReal.ofReal (exp (-(block (precision t)*block x).trace)))=_
      rw [matrix_gamma _ (precision_pos ht)]
      exact (ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ =>
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le))).symm

#print axioms exponential_to_schwinger_parameters
end TetrahedronTransform


namespace TetrahedronTransform
open MeasureTheory Matrix Set Real TetrahedronGeometry TetrahedronGamma
open scoped ENNReal Matrix

private noncomputable def invertParams (b : Six) : Six := fun i => 1/(4*b i)
private noncomputable def invJac (b : Six) : Six →L[ℝ] Six :=
  LinearMap.toContinuousLinearMap (Matrix.diagonal (fun i => -(4*b i^2)⁻¹)).toLin'

private lemma invert_deriv {b : Six} (hb : b∈positiveOrthant) :
    HasFDerivAt (𝕜:=ℝ) invertParams (invJac b) b := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have h := (hasFDerivAt_apply (𝕜:=ℝ) i b).const_mul (4:ℝ)
  have hne : 4*b i≠0 := mul_ne_zero (by norm_num) (hb i).ne'
  have hi := (hasDerivAt_inv hne).comp_hasFDerivAt b h
  change HasFDerivAt (fun b : Six => 1/(4*b i)) _ b
  simp only [one_div]
  apply hi.congr_fderiv
  ext y
  simp [invJac,Matrix.toLin'_apply,Matrix.mulVec_diagonal]
  field_simp

private lemma invself (b : Six) : invertParams (invertParams b)=b := by
  funext i
  by_cases h : b i=0
  · simp [invertParams,h]
  · simp [invertParams,field]

private lemma invorth {b : Six} (hb : b∈positiveOrthant) : invertParams b∈positiveOrthant :=
  fun i => one_div_pos.mpr (mul_pos (by norm_num) (hb i))

private lemma invert_change (g : Six→ℝ≥0∞) : (∫⁻ t in positiveOrthant,g t)=
    ∫⁻ b in positiveOrthant, ENNReal.ofReal ((4:ℝ)^6*(∏ i,b i)^2)⁻¹*g (invertParams b) := by
  have hi : InjOn invertParams positiveOrthant := fun x _ y _ h => by
    simpa only [invself] using congrArg invertParams h
  have him : invertParams '' positiveOrthant=positiveOrthant := by
    ext x
    exact ⟨fun ⟨v,hv,he⟩=>he ▸ invorth hv, fun hx=>⟨invertParams x,invorth hx,invself x⟩⟩
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume orthant_meas
    (fun x hx => (invert_deriv hx).hasFDerivWithinAt) hi g
  rw [him] at h
  rw [h]
  apply setLIntegral_congr_fun orthant_meas
  intro b hb
  dsimp only
  congr 2
  simp only [invJac,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin',Matrix.det_diagonal,Fin.prod_univ_succ]
  have h0:=(hb 0).ne'; have h1:=(hb 1).ne'; have h2:=(hb 2).ne'; have h3:=(hb 3).ne'; have h4:=(hb 4).ne'; have h5:=(hb 5).ne'
  rw [abs_of_nonneg (by simp only [neg_mul, mul_neg,neg_neg]; positivity)]
  field_simp
  ring

private lemma param_measure : paramMeasure=volume.restrict positiveOrthant := by
  change Measure.pi (fun _ : Fin 6 => (volume : Measure ℝ).restrict (Ioi 0))=_
  rw [←Measure.restrict_pi_pi]
  congr 1
  ext v
  simp [positiveOrthant]

private lemma paramWeight_inv {b : Six} (_hb : b∈positiveOrthant) :
    paramWeight (invertParams b)=64*(∏ i,Real.sqrt (b i))*Real.exp (-∑ i,b i) := by
  have hi (i : Fin 6) : (Real.sqrt (invertParams b i))⁻¹=2*Real.sqrt (b i) := by
    norm_num [invertParams,one_div]
  have hself (i : Fin 6) : 1/(4*invertParams b i)=b i := congrFun (invself b) i
  simp only [paramWeight,hi,neg_div,hself,Finset.prod_mul_distrib,←Real.exp_sum,
    Finset.sum_neg_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  norm_num
end TetrahedronTransform


namespace TetrahedronTransform
open MeasureTheory Matrix Set Real TetrahedronGeometry TetrahedronGamma
open scoped ENNReal Matrix

/-- The first Symanzik polynomial, as the 16 products complementary to
spanning trees for the coordinate order 01, 02, 03, 12, 13, 23. -/
def symanzik (b : Six) := b 0*b 1*b 3+
    b 0*b 1*b 4+
    b 0*b 1*b 5+
    b 0*b 2*b 3+
    b 0*b 2*b 4+
    b 0*b 2*b 5+
    b 0*b 3*b 5+
    b 0*b 4*b 5+
    b 1*b 2*b 3+
    b 1*b 2*b 4+
    b 1*b 2*b 5+
    b 1*b 3*b 4+
    b 1*b 4*b 5+
    b 2*b 3*b 4+
    b 2*b 3*b 5+
    b 3*b 4*b 5

private lemma inverse_precision {b : Six} (hb : b∈positiveOrthant) :
    (block (precision (invertParams b))).det = symanzik b / (64*∏ i,b i) := by
  have h0 := (hb 0).ne'; have h1 := (hb 1).ne'; have h2 := (hb 2).ne'
  have h3 := (hb 3).ne'; have h4 := (hb 4).ne'; have h5 := (hb 5).ne'
  simp [precision,block,invertParams,symanzik,Matrix.det_fin_three,Fin.prod_univ_succ]
  field_simp
  ring

/-- The nonsingular marked tetrahedron probability as an explicit positive
six-dimensional Feynman integral, following Jandhyala's transformation. -/
theorem feynman_mass : markedExpMass = ENNReal.ofReal (4/Real.pi)*
    ∫⁻ b in positiveOrthant, ENNReal.ofReal
      (Real.exp (-(∑ i,b i))*(∏ i,Real.sqrt (b i))/(symanzik b)^2) := by
  have h := exponential_to_schwinger_parameters
  rw [param_measure,invert_change] at h
  have eq : (∫⁻ b in positiveOrthant, ENNReal.ofReal ((4:ℝ)^6*(∏ i,b i)^2)⁻¹*
      ENNReal.ofReal (paramWeight (invertParams b)*(π^2/(2*(block (precision (invertParams b))).det^2)))) =
      ENNReal.ofReal (32*π^2)* ∫⁻ b in positiveOrthant, ENNReal.ofReal
        (Real.exp (-(∑ i,b i))*(∏ i,Real.sqrt (b i))/(symanzik b)^2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun orthant_meas
    intro b hb
    dsimp only
    rw [paramWeight_inv hb,inverse_precision hb]
    have hp := Finset.prod_pos (fun i (_ : i∈(Finset.univ : Finset (Fin 6)))=>hb i)
    have hU : symanzik b≠0 := by
      have := (show (block (precision (invertParams b))).PosDef from precision_pos (invorth hb)).det_pos
      change 0<(block (precision (invertParams b))).det at this
      rw [inverse_precision hb] at this
      exact fun h => by rw [h,zero_div] at this; exact this.false
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [eq] at h
  change ENNReal.ofReal (π^3)*(8*markedExpMass)=_ at h
  have hfac : ENNReal.ofReal (π^3)*8 = ENNReal.ofReal (π^3*8) := by
    rw [ENNReal.ofReal_mul (by positivity)]; simp
  rw [←mul_assoc,hfac] at h
  have hpos : 0<π^3*8 := by positivity
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mp
  rw [h,←mul_assoc,←ENNReal.ofReal_mul hpos.le]
  congr 2
  field_simp; ring
#print axioms feynman_mass
end TetrahedronTransform

