import TableauColoring

/-! Kernel check of the single, specified coloring printed in Figure 4.1
of Du Preez et al. Labels in the bibliography are one-based. -/

namespace TableauColoring.FigureFourOne

def number (printed : ℕ) : Fin 13 := Fin.ofNat 13 (printed - 1)
def site (input : ℕ) (c : Fin 2) (output : ℕ) : Site 13 2 :=
  ⟨number input, c, number output⟩

def witness : Board (Site 13 2) :=
  [[site 6 1 1, site 5 0 2, site 4 1 3, site 3 1 6, site 2 0 7, site 1 1 8],
   [site 10 1 4, site 9 0 5, site 8 1 10, site 7 0 12],
   [site 13 0 9, site 12 0 11, site 11 0 13]]

def part (c : Fin 2) : ℕ := if c = 0 then 7 else 6

theorem printed_cycles :
    (visits Site.color 0 witness).map Site.input = [5,9,13,11,12,7,2].map number ∧
    (visits Site.color 1 witness).map Site.input = [6,3,4,10,8,1].map number := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem printed_coloring : Valid part witness := by
  constructor
  · decide +kernel
  · intro c
    fin_cases c
    all_goals
      refine ⟨by decide +kernel, (Segment.closed_ofList _).mp ?_⟩
      decide +kernel

end TableauColoring.FigureFourOne
