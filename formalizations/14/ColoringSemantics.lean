import Spiral

/-! A board stores physical columns of the reflected recording tableau.
The source definition is a coloring whose cyclic predecessor values produce
a standard tableau. The witness output is unique. Hrishikesh Huilgolkar. -/

namespace TableauColoring

abbrev Board (α : Type*) := List (List α)

def project {α β : Type*} (f : α → β) (t : Board α) : Board β := t.map (List.map f)

structure Site (n k : ℕ) where
  input : Fin n
  color : Fin k
  output : Fin n
  deriving DecidableEq, Fintype

variable {n k : ℕ}

def mark (x : Site n k) : Fin n × Fin k := (x.input, x.color)
def arrow (x : Site n k) : Arrow (Fin n) := (x.input, x.output)

def visits {X K : Type*} [DecidableEq K] (color : X → K) (c : K) (t : Board X) : List X :=
  spiral (t.map fun col => col.filter (fun x => decide (color x = c)))

theorem visits_map {X Y K : Type*} [DecidableEq K] (f : X → Y) (tag : Y → K)
    (c : K) (t : Board X) :
    visits tag c (project f t) = (visits (tag ∘ f) c t).map f := by
  unfold visits project
  rw [← spiral_map]
  simp only [List.map_map, Function.comp_def, List.filter_map]

theorem mem_visits {X K : Type*} [DecidableEq K] {tag : X → K} {c : K} {t : Board X} {x : X} :
    x ∈ visits tag c t ↔ x ∈ t.flatten ∧ tag x = c := by
  rw [visits, (spiral_perm _).mem_iff]
  simp only [List.mem_flatten, List.mem_map, exists_exists_and_eq_and, List.mem_filter,
    decide_eq_true_eq]
  aesop

def arrows (c : Fin k) (t : Board (Site n k)) := (visits Site.color c t).map arrow

def visible (t : Board (Site n k)) := project Site.output t

/-- Strict comparisons of corresponding sites in adjacent columns. -/
def across (l r : List (Fin n)) : Bool := (l.zip r).all (fun p => decide (p.1 < p.2))

def standard : Board (Fin n) → Bool
  | [] => true
  | col :: rest =>
    decide (col.Pairwise (· < ·)) && (rest.head?.all (across col)) && standard rest

/-- Independent source predicate. Each part has its own named color, including
all singleton parts. The inverse-arrow list has the prescribed length. -/
def Valid (d : Fin k → ℕ) (t : Board (Site n k)) : Prop :=
  standard (visible t) = true ∧
  ∀ c, (arrows c t).length = d c ∧ Cyclic (arrows c t)

theorem inputs_arrows (c : Fin k) (t : Board (Site n k)) :
    (arrows c t).map Prod.fst = (visits Prod.snd c (project mark t)).map Prod.fst := by
  rw [visits_map]
  simp only [arrows, List.map_map]
  rfl

theorem arrows_determined {d : Fin k → ℕ} {t u : Board (Site n k)}
    (ht : Valid d t) (hu : Valid d u) (h : project mark t = project mark u) (c : Fin k) :
    arrows c t = arrows c u := by
  apply Segment.cyclic_unique (ht.2 c).2 (hu.2 c).2
  rw [inputs_arrows, inputs_arrows, h]

private theorem eq_of_map_eq {X K : Type*} (key : X → K) {xs ys : List X}
    (hm : xs.map key = ys.map key)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, key x = key y → x = y) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hm
    | cons y ys =>
      obtain ⟨hxy, hh⟩ := List.cons.inj hm
      have he : x = y := h x (by simp) y (by simp) hxy
      subst y
      exact congrArg (List.cons x) (ih hh fun z hz w hw => h z (by simp [hz]) w (by simp [hw]))

/-- The ordinary output witness can be forgotten without changing the count.
The only shape-independent hypothesis needed is that input labels are distinct. -/
theorem unique_output {d : Fin k → ℕ} {t u : Board (Site n k)}
    (ht : Valid d t) (hu : Valid d u) (h : project mark t = project mark u)
    (hn : (u.flatten.map Site.input).Nodup) : t = u := by
  have hh (x : Site n k) (hx : x ∈ t.flatten) : x ∈ u.flatten := by
    have hxa : arrow x ∈ arrows x.color t :=
      List.mem_map.mpr ⟨x, mem_visits.mpr ⟨hx, rfl⟩, rfl⟩
    rw [arrows_determined ht hu h x.color] at hxa
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hxa
    obtain ⟨hy', hcol⟩ := mem_visits.mp hy
    have hyx : y = x := by
      cases x; cases y; simp_all [arrow]
    exact hyx ▸ hy'
  apply eq_of_map_eq (List.map mark) h
  intro xs hxs ys hys hxy
  apply eq_of_map_eq mark hxy
  intro x hx y hy he
  apply List.inj_on_of_nodup_map hn (hh x (List.mem_flatten.mpr ⟨xs, hxs, hx⟩))
    (List.mem_flatten.mpr ⟨ys, hys, hy⟩)
  exact congrArg Prod.fst he

/-- A one-site inverse spiral can only fix its input. -/
theorem singleton_fixed (x : Arrow (Fin n)) : Cyclic [x] ↔ x.2 = x.1 := by
  simp [Cyclic, Flows]
  exact eq_comm

end TableauColoring
