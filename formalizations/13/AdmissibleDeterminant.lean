import AdmissibleTableaux
import FirstExitDeterminant

/-! Counting admissible tableaux of every shape with a first-exit determinant.
Hrishikesh Huilgolkar. -/

namespace AdmissibleTableaux
namespace FirstExitFormula
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {C : Type} [Fintype C] [DecidableEq C]
variable (pre base : C → C → Prop) [DecidableRel pre] [DecidableRel base]

theorem mem_av {s : Finset C} {x : C} : x ∈ available pre s ↔ x ∈ s ∧ ∀ y ∈ s.erase x, ¬ pre y x := by
  simp only [available, Finset.mem_filter]

/-- The unfilled set is closed upwards under the comparisons. -/
def Good (s : Finset C) := ∀ x ∈ s, ∀ y, pre x y → y ∈ s

theorem good_erase {s : Finset C} (hs : Good pre s) {x : C} (hx : x ∈ s) :
    Good pre (s.erase x) ↔ x ∈ available pre s := by
  simp only [Good, available, Finset.mem_filter, hx, true_and, Finset.mem_erase]
  constructor
  · intro H y hy hp
    exact (H y hy x hp).1 rfl
  · rintro H y hy z hp
    exact ⟨fun he => H y hy (he ▸ hp), hs _ hy.2 _ hp⟩

noncomputable def boundary : Finset (Finset C) := by
  classical exact Finset.univ.filter fun b => ¬ Good pre b ∧
    ∃ s, Good pre s ∧ ∃ x ∈ available base s, s.erase x = b

@[simp] theorem mem_boundary (b : Finset C) :
    b ∈ boundary pre base ↔ ¬ Good pre b ∧
    ∃ s, Good pre s ∧ ∃ x ∈ available base s, s.erase x = b := by
  classical simp [boundary]

noncomputable def kernel (s t : Finset C) : ℤ := if t ⊆ s
  then ((labelOrders base (s \ t)).card : ℤ) else 0

theorem orders_empty : (labelOrders base ∅).card = 1 := by
  rw [count_labelOrders]
  simp [subsetCount]

theorem orders_recur (s : Finset C) (hs : s.Nonempty) :
    (labelOrders base s).card = ∑ x ∈ available base s, (labelOrders base (s.erase x)).card := by
  have he : s.card = (s.card-1)+1 := by have := Finset.card_pos.mpr hs; omega
  rw [count_labelOrders, he, subsetCount]
  apply Finset.sum_congr rfl
  intro x hx
  rw [count_labelOrders, Finset.card_erase_of_mem ((mem_av _).mp hx).1]

theorem kernel_diag (s : Finset C) : kernel base s s = 1 := by
  simp [kernel, orders_empty]

theorem available_diff (s t : Finset C) (ht : Good base t) :
    available base (s \ t) = (available base s).filter (· ∉ t) := by
  ext x
  simp only [available, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hsx,htx⟩,ha⟩
    refine ⟨⟨hsx,?_⟩,htx⟩
    rintro y ⟨hne,hy⟩ hp
    exact ha y ⟨hne,hy,fun hy' => htx (ht _ hy' _ hp)⟩ hp
  · rintro ⟨⟨hsx,ha⟩,htx⟩
    exact ⟨⟨hsx,htx⟩,fun y hy => ha y ⟨hy.1,hy.2.1⟩⟩

theorem kernel_step (s t : Finset C) (hne : s ≠ t) (ht : Good base t) :
    kernel base s t = ∑ x ∈ available base s, kernel base (s.erase x) t := by
  classical
  by_cases hts : t ⊆ s
  · have hd : (s \ t).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hne (Finset.Subset.antisymm h hts))
    simp only [kernel, if_pos hts]
    rw [orders_recur _ _ hd, Nat.cast_sum, available_diff _ _ _ ht, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ t
    · have hh : ¬t ⊆ s.erase x := fun h => Finset.notMem_erase _ _ (h hx)
      simp [hx,hh]
    · have hh : t ⊆ s.erase x := fun y hy => Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hy),hts hy⟩
      have he : (s \ t).erase x = s.erase x \ t := by ext z; simp; tauto
      simp [hx,hh,he]
  · have hh (x : C) : ¬ t ⊆ s.erase x := fun q => hts (q.trans (Finset.erase_subset _ _))
    simp [kernel,hts,hh]

variable (rel : ∀ x y, base x y → pre x y)
include rel in
theorem good_base {s : Finset C} (hs : Good pre s) : Good base s :=
  fun x hx y hp => hs x hx y (rel x y hp)

include rel in
theorem boundary_good {b : Finset C} (hb : b ∈ boundary pre base) : Good base b := by
  obtain ⟨_,s,hs,x,hx,rfl⟩ := (mem_boundary _ _ _).mp hb
  exact (good_erase base (good_base _ _ rel hs) ((mem_av _).mp hx).1).mpr hx

include rel in
theorem all_legal (s : Finset C) (hs : Good pre s) :
    FirstExit.determinant (boundary pre base) ∅ (kernel base) s = (labelOrders pre s).card := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases he : s = ∅
    · subst s
      rw [orders_empty, Nat.cast_one]
      apply FirstExit.at_terminal _ _ _ (fun v => Fintype.card C - v.card) (kernel_diag base)
      · intro a b hab hr
        have hall := Finset.card_le_univ a
        have hall' := Finset.card_le_univ b
        have hba : ¬ b ⊆ a := by
          intro hh
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hh,Ne.symm hab⟩)
          omega
        simp [kernel,hba]
      · intro b hb
        have hne : b ≠ ∅ := by
          rintro rfl
          exact ((mem_boundary _ _ _).mp hb).1 (by simp [Good])
        simp [kernel,hne]
    · have hne := Finset.nonempty_iff_ne_empty.mpr he
      rw [FirstExit.step (choices := available base s) (next := s.erase) (s := s) (split := ?split),
        orders_recur pre s hne, Nat.cast_sum]
      case split =>
        intro u hu
        rcases hu with h | rfl
        · exact kernel_step _ _ _ (fun e => ((mem_boundary _ _ _).mp h).1 (e ▸ hs))
            (boundary_good _ _ rel h)
        · exact kernel_step _ _ _ he (by simp [Good])
      have hset : available pre s = (available base s).filter (fun x => Good pre (s.erase x)) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · intro hx
          have hh := (mem_av _).mp hx
          exact ⟨(mem_av _).mpr ⟨hh.1, fun y hy hp => hh.2 y hy (rel y x hp)⟩,
            (good_erase _ hs hh.1).mpr hx⟩
        · rintro ⟨hx,hg⟩
          exact (good_erase _ hs ((mem_av _).mp hx).1).mp hg
      rw [hset, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hg : Good pre (s.erase x)
      · rw [if_pos hg]
        exact ih _ (Finset.erase_ssubset ((mem_av _).mp hx).1) hg
      · rw [if_neg hg]
        exact FirstExit.on_boundary _ _ _ ((mem_boundary _ _ _).mpr ⟨hg,s,hs,x,hx,rfl⟩)

end FirstExitFormula
end AdmissibleTableaux

