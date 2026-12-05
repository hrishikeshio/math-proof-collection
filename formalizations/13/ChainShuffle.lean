import AdmissibleDeterminant

/-! The number of interleavings of prescribed finite chains is their
multinomial coefficient. Hrishikesh Huilgolkar. -/

namespace AdmissibleTableaux.ChainShuffle
open scoped BigOperators
open FirstExitFormula
set_option linter.unusedSectionVars false
variable {C I : Type} [Fintype C] [DecidableEq C] [DecidableEq I] [Fintype I]
variable (color : C → I) (ord : C → ℕ)

def before (x y : C) : Prop := color x = color y ∧ ord x < ord y
instance : DecidableRel (before color ord) := fun _ _ => by unfold before; infer_instance

def pop (s : Finset C) (i : I) : ℕ := (s.filter (fun x => color x = i)).card

theorem pop_all (s : Finset C) : ∑ i, pop color s i = s.card :=
  (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm

theorem minima_image (s : Finset C) :
    (available (before color ord) s).image color = s.image color := by
  ext i
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨x,((mem_av _).mp hx).1,rfl⟩
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    let group := s.filter (fun y => color y = color x)
    have hg : group.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
    obtain ⟨w,hw,hm⟩ := Finset.exists_min_image group ord hg
    obtain ⟨hsw,hcw⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_image.mpr ⟨w,(mem_av _).mpr ⟨hsw,?_⟩,hcw⟩
    rintro y hy ⟨hc,ho⟩
    exact ho.not_ge (hm y (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hy).2,hc.trans hcw⟩))

variable (node : ∀ x y, color x = color y → ord x = ord y → x = y)
include node in
theorem minima_unique (s : Finset C) : Set.InjOn color (available (before color ord) s) := by
  intro x hx y hy hc
  by_contra hne
  obtain ⟨hsx,hmx⟩ := (mem_av _).mp hx
  obtain ⟨hsy,hmy⟩ := (mem_av _).mp hy
  have h₁ : ¬ ord x < ord y := fun h => hmy x (Finset.mem_erase.mpr ⟨hne,hsx⟩) ⟨hc,h⟩
  have h₂ : ¬ ord y < ord x := fun h => hmx y (Finset.mem_erase.mpr ⟨Ne.symm hne,hsy⟩) ⟨hc.symm,h⟩
  exact hne (node _ _ hc (by omega))

theorem pop_erase_here (s : Finset C) {x : C} (hx : x ∈ s) :
    pop color s (color x) = pop color (s.erase x) (color x) + 1 := by
  unfold pop
  have hmem : x ∈ s.filter (fun y => color y = color x) := Finset.mem_filter.mpr ⟨hx,rfl⟩
  rw [Finset.filter_erase,Finset.card_erase_of_mem hmem]
  have hh : 0 < (s.filter (fun y => color y = color x)).card :=
    Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  omega

theorem pop_erase_other (s : Finset C) {x : C} {i : I} (hi : i ≠ color x) :
    pop color (s.erase x) i = pop color s i := by
  unfold pop
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp [hi.symm]

def weight (s : Finset C) := ∏ i, (pop color s i).factorial

theorem weight_erase (s : Finset C) {x : C} (hx : x ∈ s) :
    weight color s = pop color s (color x) * weight color (s.erase x) := by
  let i := color x
  have he : ∏ j ∈ Finset.univ.erase i, (pop color s j).factorial =
      ∏ j ∈ Finset.univ.erase i, (pop color (s.erase x) j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [pop_erase_other _ _ (Finset.mem_erase.mp hj).1]
  unfold weight
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (pop color s j).factorial) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => (pop color (s.erase x) j).factorial) (Finset.mem_univ i),
    he]
  dsimp [i]
  rw [pop_erase_here _ _ hx,Nat.factorial_succ, Nat.mul_assoc]

include node in
theorem shuffle_factorial (s : Finset C) :
    weight color s * (labelOrders (before color ord) s).card = s.card.factorial := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : s = ∅
    · subst s
      simp [weight,pop,orders_empty]
    · have hne := Finset.nonempty_iff_ne_empty.mpr h
      rw [orders_recur _ _ hne,Finset.mul_sum]
      calc
        _ = ∑ x ∈ available (before color ord) s, pop color s (color x) * (s.card-1).factorial := by
          apply Finset.sum_congr rfl
          intro x hx
          have hs := ((mem_av _).mp hx).1
          rw [weight_erase _ _ hs,Nat.mul_assoc,ih _ (Finset.erase_ssubset hs),Finset.card_erase_of_mem hs]
        _ = (∑ x ∈ available (before color ord) s, pop color s (color x)) * (s.card-1).factorial :=
          (Finset.sum_mul ..).symm
        _ = s.card * (s.card-1).factorial := by
          rw [← Finset.sum_image (minima_unique _ _ node s), minima_image]
          exact congrArg (fun n => n * (s.card-1).factorial) (Finset.card_eq_sum_card_image color s).symm
        _ = s.card.factorial := by
          have hh : s.card = (s.card-1)+1 := by have := Finset.card_pos.mpr hne; omega
          conv_rhs => rw [hh,Nat.factorial_succ]
          exact congrArg (· * (s.card-1).factorial) hh

include node in
theorem shuffle_multinomial (s : Finset C) :
    (labelOrders (before color ord) s).card = Nat.multinomial Finset.univ (pop color s) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < weight color s by unfold weight; positivity)
  rw [shuffle_factorial _ _ node]
  unfold weight
  rw [Nat.multinomial_spec,pop_all]

end AdmissibleTableaux.ChainShuffle

