import ChainShuffle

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

