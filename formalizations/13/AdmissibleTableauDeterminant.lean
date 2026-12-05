import Mathlib

/-! # Admissible tableaux via one integer determinant. Hrishikesh Huilgolkar, with AI assistance. Source: Du Preez et al., Problem 6.8, https://arxiv.org/html/2412.18058v1#S6. -/

section

/-!
# Counting admissible tableaux by deletion of cells

Hrishikesh Huilgolkar. For Problem 6.8 of Du Preez et al. (arXiv:2412.18058).
An ordered list of cells records the positions of the labels in increasing order.
The recurrence uses only subsets of cells and precedence comparisons. This is
the independent deletion method in the manuscript, not the skew-determinant formula.
-/

namespace AdmissibleTableaux

variable {C : Type} [DecidableEq C] (before : C → C → Prop) [DecidableRel before]

/-- Independently enumerate every bijective labeling that respects the comparisons. -/
noncomputable def labelOrders (s : Finset C) : Finset (List C) :=
  s.toList.permutations.toFinset.filter (List.Pairwise fun x y => ¬ before y x)

private theorem mem_orders {s : Finset C} {xs : List C} :
    xs ∈ labelOrders before s ↔ xs.Nodup ∧ xs.toFinset = s ∧
      xs.Pairwise (fun x y => ¬ before y x) := by
  simp only [labelOrders, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp.nodup_iff.mpr s.nodup_toList,
      (List.toFinset_eq_of_perm _ _ hp).trans s.toList_toFinset, h⟩
  · rintro ⟨hn, he, h⟩
    exact ⟨List.perm_of_nodup_nodup_toFinset_eq hn s.nodup_toList
      (he.trans s.toList_toFinset.symm), h⟩

/-- Cells eligible for the next label when precisely the cells in `s` remain. -/
def available (s : Finset C) : Finset C :=
  s.filter fun x => ∀ y ∈ s.erase x, ¬ before y x

private theorem cons_mem {s : Finset C} {x : C} {xs : List C} :
    x :: xs ∈ labelOrders before s ↔
      x ∈ available before s ∧ xs ∈ labelOrders before (s.erase x) := by
  simp only [mem_orders, List.nodup_cons, List.toFinset_cons, List.pairwise_cons,
    available, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hx, hn⟩, rfl, hall, hp⟩
    have hx' : x ∉ xs.toFinset := by simpa using hx
    simp only [Finset.erase_insert hx', Finset.mem_insert_self, true_and]
    exact ⟨fun y hy => hall y (List.mem_toFinset.mp hy), hn, hp⟩
  · rintro ⟨⟨hx, hall⟩, hn, he, hp⟩
    have hnot : x ∉ xs := by
      intro h
      have h' : x ∈ s.erase x := he ▸ List.mem_toFinset.mpr h
      exact Finset.notMem_erase _ _ h'
    refine ⟨⟨hnot, hn⟩, ?_, ?_, hp⟩
    · rw [he, Finset.insert_erase hx]
    · intro y hy
      exact hall y (he ▸ List.mem_toFinset.mpr hy)

private theorem orders_split (s : Finset C) (hs : s.Nonempty) :
    labelOrders before s = (available before s).biUnion
      (fun x => (labelOrders before (s.erase x)).image (List.cons x)) := by
  ext xs
  cases xs with
  | nil =>
    simp [mem_orders, hs.ne_empty.symm]
  | cons x xs =>
    simp [cons_mem]

private theorem count_step (s : Finset C) (hs : s.Nonempty) :
    (labelOrders before s).card =
      ∑ x ∈ available before s, (labelOrders before (s.erase x)).card := by
  rw [orders_split before s hs, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v, _, h⟩ := Finset.mem_image.mp hz'
    exact hxy (List.cons.inj h).1.symm

/-- Transfer recurrence. A table indexed by subsets reuses the same smaller count. -/
def subsetCount : ℕ → Finset C → ℕ
  | 0, s => if s = ∅ then 1 else 0
  | k + 1, s => ∑ x ∈ available before s, subsetCount k (s.erase x)

theorem count_labelOrders (s : Finset C) :
    (labelOrders before s).card = subsetCount before s.card s := by
  generalize he : s.card = k
  induction k generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp he
    subst s
    have hempty : labelOrders before ∅ = {[]} := by
      ext xs
      cases xs <;> simp [mem_orders]
    simp [hempty, subsetCount]
  | succ k ih =>
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    rw [count_step before s hs, subsetCount]
    apply Finset.sum_congr rfl
    intro x hx
    exact ih _ (by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hx).1, he]; omega)

/-- A cell consists of its column and its row measured from the top, both zero-based. -/
abbrev Cell {w : ℕ} (h : Fin w → ℕ) := (j : Fin w) × Fin (h j)

/-- Comparisons down a column, across an ordinary row, and across a bottom-justified row. -/
def tableauBefore {w : ℕ} (h : Fin w → ℕ) (a b : Cell h) : Prop :=
  (a.1 = b.1 ∧ a.2.val < b.2.val) ∨
  (a.1 < b.1 ∧ (a.2.val = b.2.val ∨ h a.1 - a.2.val = h b.1 - b.2.val))

instance {w : ℕ} (h : Fin w → ℕ) : DecidableRel (tableauBefore h) :=
  fun _ _ => by unfold tableauBefore; infer_instance

/-- The subset formula for every shape, including the empty diagram. A Young
diagram uses nonincreasing column heights; the same formula also works for
arbitrary column heights. Label positions are listed from 1 through the size. -/
theorem admissible_tableau_count {w : ℕ} (h : Fin w → ℕ) :
    (labelOrders (tableauBefore h) Finset.univ).card =
      subsetCount (tableauBefore h) (Fintype.card (Cell h)) Finset.univ := by
  simpa using count_labelOrders (tableauBefore h) (Finset.univ : Finset (Cell h))

end AdmissibleTableaux

#print axioms AdmissibleTableaux.admissible_tableau_count

end

section

/-! A first-exit determinant for a finite graded directed graph. An unrestricted
path kernel supplies the entries; a linearity argument at the last row enforces
absorption at the boundary. Hrishikesh Huilgolkar. -/

namespace FirstExit
open Matrix
open scoped BigOperators Matrix

variable {S : Type*} [DecidableEq S] (B : Finset S) (t : S) (K : S → S → ℤ)
abbrev Index := ↥B ⊕ Unit

def row (s : S) : Index B → ℤ := Sum.elim (fun i => K s i.val) (fun _ => K s t)

def upper : Matrix B B ℤ := Matrix.of (fun i j => K i.val j.val)
def lastColumn : Matrix B Unit ℤ := Matrix.of (fun i _ => K i.val t)
def base : Matrix (Index B) (Index B) ℤ :=
  Matrix.fromBlocks (upper B K) (lastColumn B t K) 0 1

noncomputable def determinant (s : S) : ℤ :=
  ((base B t K).updateRow (.inr ()) (row B t K s)).det

theorem on_boundary {s : S} (hs : s ∈ B) : determinant B t K s = 0 := by
  classical
  let i : ↥B := ⟨s,hs⟩
  have he : row B t K s = base B t K (.inl i) := by funext j; cases j <;> rfl
  rw [determinant,he]
  exact Matrix.det_updateRow_eq_zero (by simp)

theorem triangular (grade : S → ℕ) (diagonal : ∀ s, K s s = 1)
    (zero : ∀ s u, s ≠ u → grade u ≤ grade s → K s u = 0) :
    (upper B K).det = 1 := by
  classical
  let g : ↥B → ℕ := fun i => grade i.val
  have tri : (upper B K).BlockTriangular g := by
    intro i j h
    apply zero _ _ _ h.le
    intro he
    have h' : i = j := Subtype.ext he
    subst j
    exact (lt_irrefl _) h
  rw [tri.det]
  apply Finset.prod_eq_one
  intro k _
  have e : (upper B K).toSquareBlock g k = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq]
      exact diagonal i.val.val
    · rw [Matrix.one_apply_ne hij]
      apply zero
      · intro hh
        exact hij (Subtype.ext (Subtype.ext hh))
      · exact le_of_eq (j.property.trans i.property.symm)
  rw [e, Matrix.det_one]

theorem at_terminal (grade : S → ℕ) (diagonal : ∀ s, K s s = 1)
    (zero : ∀ s u, s ≠ u → grade u ≤ grade s → K s u = 0)
    (last : ∀ b ∈ B, K t b = 0) : determinant B t K t = 1 := by
  classical
  have he : row B t K t = base B t K (.inr ()) := by
    funext j
    cases j with
    | inl j => exact last _ j.property
    | inr j => cases j; exact (diagonal t).trans (by simp [base])
  rw [determinant, he, Matrix.updateRow_eq_self, base, Matrix.det_fromBlocks_zero₂₁,
    triangular B K grade diagonal zero, Matrix.det_one, mul_one]

theorem step {I : Type*} (choices : Finset I) (next : I → S) (s : S)
    (split : ∀ u, u ∈ B ∨ u = t → K s u = ∑ i ∈ choices, K (next i) u) :
    determinant B t K s = ∑ i ∈ choices, determinant B t K (next i) := by
  classical
  have hr : row B t K s = ∑ i ∈ choices, row B t K (next i) := by
    funext j
    rw [Finset.sum_apply]
    cases j with
    | inl j => exact split _ (.inl j.property)
    | inr j => exact split _ (.inr rfl)
  simp only [determinant, ← Matrix.cramer_transpose_apply]
  rw [hr, map_sum, Finset.sum_apply]

end FirstExit

end

section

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

end

section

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

end

section

/-! A determinant with multinomial entries for Problem 6.8 of Du Preez et al.
The rows in the bottom-aligned diagram are the tracks for unrestricted paths.
Hrishikesh Huilgolkar. -/

namespace AdmissibleTableaux
namespace TableauFirstExit
open FirstExitFormula
open scoped BigOperators

variable {w : ℕ} (h : Fin w → ℕ)

/-- The bottom row has level one. An empty diagram uses no nonzero levels. -/
def level (a : Cell h) : Fin ((∑ i, h i)+1) :=
  ⟨h a.1 - a.2.val, by
    have hbound := Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a.1)
    omega⟩

def column (a : Cell h) := a.1.val

def rowBefore := ChainShuffle.before (level h) (column h)
instance : DecidableRel (rowBefore h) := fun _ _ => by unfold rowBefore; infer_instance

theorem position_unique (x y : Cell h) : level h x = level h y → column h x = column h y → x = y := by
  rintro hc ho
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  have hij : i = j := Fin.ext ho
  subst j
  have hh := congrArg Fin.val hc
  change h i - x.val = h i - y.val at hh
  have hxy : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
  subst y
  rfl

theorem row_is_required (x y : Cell h) (hxy : rowBefore h x y) : tableauBefore h x y :=
  Or.inr ⟨hxy.2, Or.inr (congrArg Fin.val hxy.1)⟩

/-- The boundary consists of invalid unfilled sets obtainable by one available
row step from a valid unfilled set. It is determined by column heights alone. -/
noncomputable def exits := boundary (tableauBefore h) (rowBefore h)

/-- Unrestricted monotone paths. The coordinates are the numbers of cells
removed from each gravity row. -/
def pathEntry (s t : Finset (Cell h)) : ℤ := if t ⊆ s then
    (Nat.multinomial Finset.univ (ChainShuffle.pop (level h) (s \ t)) : ℤ) else 0

theorem entry_eq (s t : Finset (Cell h)) : kernel (rowBefore h) s t = pathEntry h s t := by
  by_cases hh : t ⊆ s
  · simp only [kernel, pathEntry, if_pos hh]
    exact congrArg (fun k : ℕ => (k : ℤ))
      (ChainShuffle.shuffle_multinomial (level h) (column h) (position_unique h) (s \ t))
  · simp [kernel, pathEntry, hh]

/-- For every shape, the number of actual admissible label orders equals the
determinant indexed by its first exits plus one terminal index. -/
theorem admissible_tableau_determinant :
    ((labelOrders (tableauBefore h) Finset.univ).card : ℤ) =
      FirstExit.determinant (exits h) ∅ (pathEntry h) Finset.univ := by
  have he : kernel (rowBefore h) = pathEntry h := funext fun s => funext (entry_eq h s)
  rw [← he]
  exact (all_legal (tableauBefore h) (rowBefore h) (row_is_required h) _ (by simp [Good])).symm

end TableauFirstExit
end AdmissibleTableaux

#print axioms AdmissibleTableaux.TableauFirstExit.admissible_tableau_determinant

end
