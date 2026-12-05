import Mathlib

/-! Genuine permutation counts for Question 4.13 of Robert Laudone,
https://arxiv.org/html/2607.21466v1#S4.SS1. Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints
open Equiv
variable {n : ℕ}

/-- The two forbidden triples, written as inequalities in the one-line word. -/
def Avoids (p : Perm (Fin n)) : Prop := ∀ i j k, i < j → j < k →
  ¬ (p i < p k ∧ p k < p j) ∧ ¬ (p j < p i ∧ p i < p k)

/-- The orbit is the entire ground set, so fixed points outside the cycle
are excluded. -/
def Eligible (p : Perm (Fin n)) : Prop := Avoids p ∧ ∀ i j, p.SameCycle i j

theorem avoids_inverse {p : Perm (Fin n)} (h : Avoids p) : Avoids p⁻¹ := by
  intro i j k hij hjk
  constructor
  · rintro ⟨hik,hkj⟩
    have H := (h _ _ _ hik hkj).1
    exact H (by simpa using And.intro hij hjk)
  · rintro ⟨hji,hik⟩
    have H := (h _ _ _ hji hik).2
    exact H (by simpa using And.intro hij hjk)

theorem eligible_inverse (p : Perm (Fin n)) : Eligible p⁻¹ ↔ Eligible p := by
  have aux {f : Perm (Fin n)} (h : Eligible f) : Eligible f⁻¹ :=
    ⟨avoids_inverse h.1,fun i j => (h.2 i j).inv⟩
  exact ⟨fun h => by simpa using aux h,aux⟩

noncomputable def total (n : ℕ) : Finset (Perm (Fin n)) := by
  classical exact Finset.univ.filter Eligible

/-- First block has length one precisely when the first value is the largest. -/
noncomputable def initial (m : ℕ) : Finset (Perm (Fin (m+1))) :=
  (total (m+1)).filter (fun p => p 0 = Fin.last m)

/-- Last block has length one precisely when the last value is the smallest. -/
noncomputable def finalBlock (m : ℕ) : Finset (Perm (Fin (m+1))) :=
  (total (m+1)).filter (fun p => p (Fin.last m) = 0)

@[simp] theorem mem_total (p : Perm (Fin n)) : p ∈ total n ↔ Eligible p := by
  classical simp [total]

theorem inverse_image (m : ℕ) : (initial m).image (·⁻¹) = finalBlock m := by
  classical
  ext p
  simp only [Finset.mem_image, initial, finalBlock, Finset.mem_filter, mem_total]
  constructor
  · rintro ⟨p,⟨h,h₀⟩,rfl⟩
    exact ⟨(eligible_inverse _).mpr h, p.symm_apply_eq.mpr h₀.symm⟩
  · rintro ⟨h,h₀⟩
    exact ⟨p⁻¹,⟨(eligible_inverse _).mpr h,p.symm_apply_eq.mpr h₀.symm⟩,inv_inv _⟩

theorem first_last_equal (m : ℕ) : (initial m).card = (finalBlock m).card := by
  rw [← inverse_image, Finset.card_image_of_injective _ inv_injective]

theorem disjoint_ends {m : ℕ} (h : 2 ≤ m) : Disjoint (initial m) (finalBlock m) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨ht,h₁⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,h₂⟩ := Finset.mem_filter.mp hq
  have sub (k : ℕ) : (p^k) 0 = 0 ∨ (p^k) 0 = Fin.last m := by
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with ih | ih
      · exact .inr ((congrArg p ih).trans h₁)
      · exact .inl ((congrArg p ih).trans h₂)
  let j : Fin (m+1) := ⟨1,by omega⟩
  obtain ⟨k,hk⟩ := ((mem_total _).mp ht).2 0 j |>.exists_nat_pow_eq
  rcases sub k with hz | hz
  · have he := congrArg Fin.val (hk.symm.trans hz)
    change 1 = 0 at he
    omega
  · have he := congrArg Fin.val (hk.symm.trans hz)
    change 1 = m at he
    omega

/-- For sizes above two, at most half the eligible permutations have the
final singleton. This also holds without assuming any asymptotic estimate. -/
theorem twice_final_le {m : ℕ} (h : 2 ≤ m) :
    2 * (finalBlock m).card ≤ (total (m+1)).card := by
  have hsub : initial m ∪ finalBlock m ⊆ total (m+1) :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  calc
    _ = (initial m).card + (finalBlock m).card := by rw [first_last_equal, two_mul]
    _ = (initial m ∪ finalBlock m).card := (Finset.card_union_of_disjoint (disjoint_ends h)).symm
    _ ≤ _ := Finset.card_le_card hsub

end CyclicEndpoints

#print axioms CyclicEndpoints.first_last_equal
#print axioms CyclicEndpoints.twice_final_le

