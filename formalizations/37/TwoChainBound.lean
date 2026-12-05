import PermutationDiagram

/-! An exponential bound on the entire hereditary class of permutations that
are covered by two increasing subsequences. Encoding the colors in position
and in value order gives at most four to the n permutations. -/
namespace VatterFork
open VatterRange
noncomputable section

def IncreasingColors {n : ℕ} (π : Perm n) (c : Fin n → Bool) : Prop :=
  ∀ i j, c i=c j → (π i<π j ↔ i<j)

def twoChains (n : ℕ) : Set (Perm n) := {π | ∃ c, IncreasingColors π c}

theorem twoChains_closed : IsClass twoChains := by
  rintro m n σ π ⟨c,hc⟩ ⟨f,hf⟩
  exact ⟨c ∘ f,fun i j he => (hf i j).trans ((hc _ _ he).trans f.lt_iff_lt)⟩

private theorem two_codes_determine {n : ℕ} {π τ : Perm n} {c : Fin n → Bool}
    (hπ : IncreasingColors π c) (hτ : IncreasingColors τ c)
    (he : ∀ k, c (π.symm k)=c (τ.symm k)) : π=τ := by
  have fixColor (i : Fin n) : c (τ.symm (π i))=c i := by simpa using (he (π i)).symm
  apply Equiv.ext
  intro i
  let A := {k : Fin n // c k=c i}
  let f : A → A := fun k => ⟨τ.symm (π k), (fixColor k).trans k.property⟩
  have hm : StrictMono f := by
    intro x y hxy
    have hc : c x.val=c y.val := x.property.trans y.property.symm
    change τ.symm (π x.val)<τ.symm (π y.val)
    apply (hτ _ _ ((fixColor x).trans (hc.trans (fixColor y).symm))).mp
    simpa using (hπ _ _ hc).mpr hxy
  have hi := congrArg Subtype.val (congrFun hm.eq_id (⟨i,rfl⟩:A))
  change τ.symm (π i)=i at hi
  exact (τ.symm_apply_eq).mp hi

theorem twoChains_card (n : ℕ) : Nat.card (twoChains n) ≤ 4^n := by
  classical
  let c (π : twoChains n) : Fin n → Bool := π.property.choose
  let code (π : twoChains n) := (c π, fun k => c π (π.val.symm k))
  have hi : Function.Injective code := by
    intro π τ he
    have h := congrArg Prod.fst he
    change c π=c τ at h
    have hr := congrArg Prod.snd he
    have hπ : IncreasingColors π.val (c π) := π.property.choose_spec
    have hτ : IncreasingColors τ.val (c π) := h ▸ τ.property.choose_spec
    apply Subtype.ext
    apply two_codes_determine hπ hτ
    intro k
    have hrk : c π (π.val.symm k)=c τ (τ.val.symm k) := congrFun hr k
    simpa only [h] using hrk
  have hc := Nat.card_le_card_of_injective code hi
  simpa [Nat.card_prod,Nat.card_fun, ←mul_pow] using hc

theorem draw_twoChains {n : ℕ} (x y : Fin n → ℤ) (hx : Function.Injective x)
    (hy : Function.Injective y) (col : Fin n → Bool)
    (hc : ∀ i j, col i=col j → (x i<x j ↔ y i<y j)) :
    draw x y hx hy ∈ twoChains n := by
  refine ⟨fun i => col ((sortedRank x hx).symm i),?_⟩
  intro i j he
  obtain ⟨i,rfl⟩ := (sortedRank x hx).surjective i
  obtain ⟨j,rfl⟩ := (sortedRank x hx).surjective j
  simpa [draw,sortedRank_lt] using (hc i j (by simpa using he)).symm

end
end VatterFork
