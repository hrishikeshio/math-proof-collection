import RationalDerangements

/-! A finite diagram in two injective coordinates and its standardized
permutation. The score construction in ForkAntichain uses integer ranks. -/

namespace VatterFork
open VatterRange
noncomputable section

def sortedRank {n : ℕ} (x : Fin n → ℤ) (hinj : Function.Injective x) : Fin n ≃ Fin n :=
  let S := Finset.univ.image x
  let e : Fin n ≃ ↥S := Equiv.ofBijective (fun i => ⟨x i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ he => hinj (congrArg Subtype.val he),fun y => by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp y.property
      exact ⟨i,Subtype.ext hi⟩⟩
  e.trans (S.orderIsoOfFin (by simp [S,Finset.card_image_of_injective _ hinj])).symm.toEquiv

theorem sortedRank_lt {n : ℕ} (x : Fin n → ℤ) (hinj : Function.Injective x) (i j : Fin n) :
    sortedRank x hinj i<sortedRank x hinj j ↔ x i<x j := by
  unfold sortedRank
  dsimp only
  change (Finset.orderIsoOfFin _ _).symm _ < (Finset.orderIsoOfFin _ _).symm _ ↔ _
  rw [OrderIso.lt_iff_lt]
  rfl

def draw {n : ℕ} (x y : Fin n → ℤ) (hx : Function.Injective x) (hy : Function.Injective y) : Perm n :=
  (sortedRank x hx).symm.trans (sortedRank y hy)

def Discord {α β : Type*} [LT β] (x y : α → β) (i j : α) : Prop :=
  (x i<x j ∧ y j<y i) ∨ (x j<x i ∧ y i<y j)

theorem transport {m n : ℕ} {x y : Fin m → ℤ} {X Y : Fin n → ℤ}
    {hx : Function.Injective x} {hy : Function.Injective y}
    {hX : Function.Injective X} {hY : Function.Injective Y}
    (h : Contains (draw x y hx hy) (draw X Y hX hY)) :
    ∃ F : Fin m ↪ Fin n, (∀ i j, x i<x j ↔ X (F i)<X (F j)) ∧
      ∀ i j, y i<y j ↔ Y (F i)<Y (F j) := by
  obtain ⟨g,hg⟩ := h
  let F := (sortedRank x hx).toEmbedding.trans (g.toEmbedding.trans (sortedRank X hX).symm.toEmbedding)
  refine ⟨F,?_,?_⟩
  · intro i j
    rw [←sortedRank_lt x hx, ←sortedRank_lt X hX]
    simp [F]
  · intro i j
    rw [←sortedRank_lt y hy, ←sortedRank_lt Y hY]
    simpa [F,draw] using hg (sortedRank x hx i) (sortedRank x hx j)

end
end VatterFork
