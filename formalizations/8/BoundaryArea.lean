import SlicingTheRectangle

/-! Counting boundary points in the closure of a cell leaves its ordinary area unchanged. -/
noncomputable section
namespace Slicing
open Set Real MeasureTheory Filter

private def graphSet (f : ℝ → ℝ) : Set (ℝ×ℝ) := {p | p.2=f p.1}
private theorem graphSet_null {f : ℝ → ℝ} (hf : Continuous f) : volume (graphSet f)=0 := by
  have hm : MeasurableSet (graphSet f) := (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he (x : ℝ) : (fun y => (x,y)) ⁻¹' graphSet f={f x} := by ext y; rfl
  simp [he]

private theorem vertical_null (x : ℝ) : volume ({x} ×ˢ (univ : Set ℝ))=0 := by
  rw [Measure.volume_eq_prod,Measure.prod_prod]; simp

private theorem component_closed_within {X : Type*} [TopologicalSpace X] {U : Set X}
    {p z : X} (hp : p ∈ U) (hz : z ∈ U) (h : z ∈ closure (connectedComponentIn U p)) :
    z ∈ connectedComponentIn U p := by
  rw [connectedComponentIn_eq_image hp] at h ⊢
  have hh : (⟨z,hz⟩ : U) ∈ closure (connectedComponent (⟨p,hp⟩:U)) := closure_subtype.mpr h
  rw [isClosed_connectedComponent.closure_eq] at hh
  exact ⟨⟨z,hz⟩,hh,rfl⟩

theorem closed_cell_area {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) {p : ℝ×ℝ} (hp : p ∈ complement f) :
    volume (closure (connectedComponentIn (complement f) p)) =
    volume (connectedComponentIn (complement f) p) := by
  let C := connectedComponentIn (complement f) p
  let bad := (({0} ×ˢ (univ : Set ℝ)) ∪ ({π} ×ˢ (univ : Set ℝ))) ∪
    ((graphSet (fun _ => -1)) ∪ (graphSet (fun _ => 1))) ∪ (⋃ i, graphSet (f i))
  have hbad : volume bad=0 := by
    exact measure_union_null (measure_union_null (measure_union_null (vertical_null _) (vertical_null _))
      (measure_union_null (graphSet_null continuous_const) (graphSet_null continuous_const)))
      (measure_iUnion_null fun i => graphSet_null (hf i))
  have hbox : closure C ⊆ Icc (0:ℝ) π ×ˢ Icc (-1:ℝ) 1 := by
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro z hz
    have h := connectedComponentIn_subset _ _ hz
    exact ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.1.le,h.2.1.2.le⟩⟩
  have hae : ∀ᵐ z ∂volume, z ∉ bad := ae_iff.mpr (by simpa using hbad)
  apply measure_congr
  filter_upwards [hae] with z hz
  apply propext
  change z ∈ closure C ↔ z ∈ C
  constructor
  · intro hh
    have B := hbox hh
    apply component_closed_within hp _ hh
    change z.1 ∈ Ioo 0 π ∧ z.2 ∈ Ioo (-1) 1 ∧ ∀ i, z.2≠f i z.1
    have hz' : z.1≠0 ∧ z.1≠π ∧ z.2≠ -1 ∧ z.2≠1 ∧ ∀ i, z.2≠f i z.1 := by
      simpa [bad,graphSet,not_or,and_assoc] using hz
    exact ⟨⟨lt_of_le_of_ne B.1.1 hz'.1.symm,lt_of_le_of_ne B.1.2 hz'.2.1⟩,
      ⟨lt_of_le_of_ne B.2.1 hz'.2.2.1.symm,lt_of_le_of_ne B.2.2 hz'.2.2.2.1⟩,hz'.2.2.2.2⟩
  · intro hz'; exact subset_closure hz'

/-- A source-level formulation directly comparing ordinary areas of two closed pieces. -/
theorem bounded_closed_piece_ratios (N : ℕ) (hn : 2 ≤ N) :
    ∃ f : Fin (2*N) → ℝ → ℝ, admissible f ∧ (regions (complement f)).ncard=1+N*(2*N+1) ∧
      ∀ p ∈ complement f, ∀ q ∈ complement f,
        volume.real (closure (connectedComponentIn (complement f) p)) /
          volume.real (closure (connectedComponentIn (complement f) q)) ≤ 2048 := by
  obtain ⟨f,hf,hc,A,hA,h⟩ := even_counterexamples N hn
  refine ⟨f,hf,hc,?_⟩
  intro p hp q hq
  have hcont := fun j => (hf.1 j).continuous
  simp only [measureReal_def,closed_cell_area hcont hp,closed_cell_area hcont hq]
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h p hp).2
  have fin : volume (connectedComponentIn (complement f) q) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h q hq).2
  have h₂ := ENNReal.toReal_mono fin (h q hq).1
  rw [ENNReal.toReal_ofReal hA.le] at h₂
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hA.le)] at h₁
  exact (div_le_iff₀ (hA.trans_le h₂)).2 (by linarith)

#print axioms closed_cell_area
#print axioms bounded_closed_piece_ratios
end Slicing

