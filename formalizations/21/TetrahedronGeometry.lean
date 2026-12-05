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


