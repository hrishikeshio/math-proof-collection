import SchroederMarkedChildren

/-! An actual direct root is an ordered family of at least two negative-fitting children. -/
noncomputable section
open scoped ENNReal BigOperators Classical
namespace SeparableSource.SchroederChildren

abbrev DirectFamily := Σ n : ℕ, Fin (n+2) → FittingTree false

private theorem negative_fits (a : PackedTree) : Fits false a ↔
    a.2.leftIndecomposable ∧ rootKind a.2 ≠ some true := by
  cases h : rootKind a.2 with
  | none => simp [Fits,h]
  | some v => cases v <;> simp [Fits,h]

private def familyNode : DirectFamily → NodeData true
  | ⟨n,f⟩ => {
      children := (List.ofFn f).map Subtype.val
      arity := by simp
      alternating := by
        intro a ha
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
        exact (negative_fits t.1).mp t.2 }

private theorem familyNode_bijective : Function.Bijective familyNode := by
  constructor
  · rintro ⟨n,f⟩ ⟨m,g⟩ h
    have hc := congrArg NodeData.children h
    change (List.ofFn f).map Subtype.val = (List.ofFn g).map Subtype.val at hc
    have hnm := congrArg List.length hc
    simp only [List.length_map,List.length_ofFn] at hnm
    obtain rfl : n=m := by omega
    have hfg := List.map_injective_iff.mpr Subtype.val_injective hc
    obtain rfl := List.ofFn_injective hfg
    rfl
  · intro a
    let ls := a.children.attachWith (Fits false) (fun t ht => (negative_fits t).mpr (a.alternating t ht))
    have he : ls.length - 2 + 2 = ls.length := by
      have ht : 2≤ls.length := by simpa [ls] using a.arity
      omega
    let f (i : Fin (ls.length-2+2)) := ls.get (Fin.cast he i)
    refine ⟨⟨ls.length-2,f⟩,NodeData.ext ?_⟩
    have heq : List.ofFn f = ls := by
      exact (List.ofFn_congr he f).trans (List.ofFn_get ls)
    change (List.ofFn f).map Subtype.val = _
    rw [heq]
    simp [ls]

def directFamilyEquiv : DirectFamily ≃ CanonicalRoot true :=
  (Equiv.ofBijective familyNode familyNode_bijective).trans (nodeEquiv true).symm

theorem directFamily_children (n : ℕ) (f : Fin (n+2) → FittingTree false) :
    (nodeEquiv true (directFamilyEquiv ⟨n,f⟩)).children = (List.ofFn f).map Subtype.val := by
  change (nodeEquiv true ((nodeEquiv true).symm (familyNode ⟨n,f⟩))).children = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem directFamily_size (n : ℕ) (f : Fin (n+2) → FittingTree false) :
    (directFamilyEquiv ⟨n,f⟩).1.1 = ∑ i,(f i).1.1 := by
  rw [← nodeEquiv_size true (directFamilyEquiv ⟨n,f⟩),directFamily_children,List.map_map,
    List.map_ofFn,List.sum_ofFn]
  rfl

theorem directFamily_real_weight (n : ℕ) (f : Fin (n+2) → FittingTree false) :
    SchroederAtoms.radius^((directFamilyEquiv ⟨n,f⟩).1.1) / SchroederAtoms.criticalMass =
      SchroederAtoms.criticalMass^(n+1) * ∏ i,boltzmannTreeWeight (f i) := by
  have hs : 0<SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),Real.sqrt_nonneg 2]
  rw [directFamily_size]
  simp only [boltzmannTreeWeight,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← Finset.prod_pow_eq_pow_sum]
  field_simp
  ring

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.directFamilyEquiv
#print axioms SeparableSource.SchroederChildren.directFamily_real_weight
