import ColoringSemantics

/-! A column transfer for Du Preez et al., Problem 6.9.
Hrishikesh Huilgolkar. -/

namespace TableauColoring

variable {n k : ℕ}

def localArrows (c : Fin k) (col : List (Site n k)) :=
  (col.filter (fun x => decide (x.color = c))).map arrow

theorem arrows_rewrite (c : Fin k) (t : Board (Site n k)) :
    arrows c t = spiral (t.map (localArrows c)) := by
  unfold arrows visits
  rw [← spiral_map]
  simp only [List.map_map, Function.comp_def]
  rfl

theorem arrows_cons (c : Fin k) (col : List (Site n k)) (t : Board (Site n k)) :
    arrows c (col :: t) =
      let p := parts (!(arrows c t).isEmpty) (localArrows c col)
      p.1 ++ arrows c t ++ p.2 := by
  simp only [arrows_rewrite, List.map_cons, spiral]

theorem arrows_length_cons (c : Fin k) (col : List (Site n k)) (t : Board (Site n k)) :
    (arrows c (col :: t)).length = (localArrows c col).length + (arrows c t).length := by
  rw [arrows_cons]
  have hh := (parts_perm (!(arrows c t).isEmpty) (localArrows c col)).length_eq
  simp only [List.length_append] at *
  omega

/-- The interface to the left of a processed suffix. A segment saves just the
two open endpoint labels and the validity of its internal arrow equations. -/
structure Frame (n k : ℕ) where
  nearest : Option (List (Fin n))
  ordered : Bool
  size : Fin k → ℕ
  strand : Fin k → Segment (Fin n)
  deriving DecidableEq

def base (n k : ℕ) : Frame n k := ⟨none, true, fun _ => 0, fun _ => .empty⟩

def advance (col : List (Site n k)) (s : Frame n k) : Frame n k :=
  let out := col.map Site.output
  { nearest := some out
    ordered := decide (out.Pairwise (· < ·)) && s.nearest.all (across out) && s.ordered
    size := fun c => (localArrows c col).length + s.size c
    strand := fun c =>
      let tail := s.strand c
      let p := parts tail.active (localArrows c col)
      ((Segment.ofList p.1).join tail).join (Segment.ofList p.2) }

def summarize (t : Board (Site n k)) : Frame n k :=
  { nearest := (visible t).head?
    ordered := standard (visible t)
    size := fun c => (arrows c t).length
    strand := fun c => Segment.ofList (arrows c t) }

theorem summarize_nil : summarize ([] : Board (Site n k)) = base n k := rfl

theorem summarize_cons (col : List (Site n k)) (t : Board (Site n k)) :
    summarize (col :: t) = advance col (summarize t) := by
  unfold advance summarize
  congr 1
  · funext c
    exact arrows_length_cons c col t
  · funext c
    simp only [arrows_cons, Segment.active_ofList, Segment.ofList_append]

/-- Accept exactly the requested lengths, standardness, and closure at every color. -/
def accept (d : Fin k → ℕ) (s : Frame n k) : Bool :=
  s.ordered && decide (∀ c, s.size c = d c ∧ (s.strand c).closed = true)

theorem accept_iff (d : Fin k → ℕ) (t : Board (Site n k)) :
    accept d (summarize t) = true ↔ Valid d t := by
  unfold accept Valid
  rw [Bool.and_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h c
    obtain ⟨hs, hc⟩ := (of_decide_eq_true h) c
    exact ⟨hs, (Segment.closed_ofList _).mp hc⟩
  · intro h
    apply decide_eq_true
    exact fun c => ⟨(h c).1, (Segment.closed_ofList _).mpr (h c).2⟩

/-- Independent finite witness space for the specification. -/
def tuples {X : Type*} [DecidableEq X] : List (Finset X) → Finset (List X)
  | [] => {[]}
  | s :: ss => s.biUnion (fun x => (tuples ss).image (List.cons x))

private theorem tuples_cons_mem {X : Type*} [DecidableEq X] {s : Finset X}
    {ss : List (Finset X)} {x : X} {xs : List X} :
    x :: xs ∈ tuples (s :: ss) ↔ x ∈ s ∧ xs ∈ tuples ss := by
  simp [tuples]

private theorem sum_tuples_cons {X M : Type*} [DecidableEq X] [AddCommMonoid M]
    (s : Finset X) (ss : List (Finset X)) (w : List X → M) :
    ∑ t ∈ tuples (s :: ss), w t = ∑ x ∈ s, ∑ xs ∈ tuples ss, w (x :: xs) := by
  change ∑ t ∈ s.biUnion (fun x => (tuples ss).image (List.cons x)), w t = _
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    rintro z hz hw
    obtain ⟨xs, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨ys, _, he⟩ := Finset.mem_image.mp hw
    exact hxy (List.cons.inj he).1.symm

def atSite (k : ℕ) (i : Fin n) : Finset (Site n k) :=
  Finset.univ.filter fun x => x.input = i

def columns (k : ℕ) (q : List (Fin n)) : Finset (List (Site n k)) := tuples (q.map (atSite k))

def boards (k : ℕ) (q : Board (Fin n)) : Finset (Board (Site n k)) := tuples (q.map (columns k))

theorem mem_columns {q : List (Fin n)} {col : List (Site n k)} :
    col ∈ columns k q ↔ col.map Site.input = q := by
  induction q generalizing col with
  | nil => cases col <;> simp [columns, tuples]
  | cons i q ih =>
    cases col with
    | nil => simp [columns, tuples]
    | cons x xs =>
      change x :: xs ∈ tuples (atSite k i :: q.map (atSite k)) ↔ _
      rw [tuples_cons_mem]
      simp [atSite, ← ih, columns]

theorem mem_boards {q : Board (Fin n)} {t : Board (Site n k)} :
    t ∈ boards k q ↔ project Site.input t = q := by
  induction q generalizing t with
  | nil => cases t <;> simp [boards, tuples, project]
  | cons col q ih =>
    cases t with
    | nil => simp [boards, tuples, project]
    | cons y ys =>
      change y :: ys ∈ tuples (columns k col :: q.map (columns k)) ↔ _
      rw [tuples_cons_mem, mem_columns]
      change _ ∧ ys ∈ boards k q ↔ _
      simp [ih, project]

/-- Transfer of a terminal weight. Each step ranges only over the next
column; its interface is independent of all other processed columns. -/
def transfer {M : Type*} [AddCommMonoid M] (k : ℕ) :
    Board (Fin n) → (Frame n k → M) → M
  | [], w => w (base n k)
  | col :: q, w => transfer k q (fun s => ∑ a ∈ columns k col, w (advance a s))

theorem transfer_identity {M : Type*} [AddCommMonoid M] (q : Board (Fin n)) (w : Frame n k → M) :
    transfer k q w = ∑ t ∈ boards k q, w (summarize t) := by
  induction q generalizing w with
  | nil => simp [transfer, boards, tuples, summarize_nil]
  | cons col q ih =>
    rw [transfer, ih]
    change _ = ∑ t ∈ tuples (columns k col :: q.map (columns k)), _
    rw [sum_tuples_cons, Finset.sum_comm]
    simp [boards, summarize_cons]

/-- Colorings are color assignments only. The witnessing standard tableau
and auxiliary interface labels are absent from each member of this set. -/
noncomputable def colorings (d : Fin k → ℕ) (q : Board (Fin n)) :
    Finset (Board (Fin n × Fin k)) := by
  classical
  exact ((boards k q).filter (Valid d)).image (project mark)

theorem mem_colorings {q : Board (Fin n)} {d : Fin k → ℕ} {v : Board (Fin n × Fin k)} :
    v ∈ colorings d q ↔ ∃ t : Board (Site n k),
      project Site.input t = q ∧ Valid d t ∧ project mark t = v := by
  classical
  simp [colorings, mem_boards, and_assoc]

/-- The number of named α-colorings of the reflected input is the column
transfer. A bijective tableau has distinct inputs; no restriction on named
lengths or number of columns is used in the proof. -/
theorem coloring_count (d : Fin k → ℕ) (q : Board (Fin n)) (hq : q.flatten.Nodup) :
    (colorings d q).card = transfer k q (fun s => if accept d s then 1 else 0) := by
  classical
  rw [transfer_identity, colorings, Finset.card_image_iff.mpr]
  · simp only [← accept_iff]
    rw [Finset.card_filter]
  · intro t ht u hu h
    obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hu
    have he := mem_boards.mp hb
    have hn : (u.flatten.map Site.input).Nodup := by
      simpa [List.map_flatten, project] using (show (project Site.input u).flatten.Nodup from he ▸ hq)
    exact unique_output (Finset.mem_filter.mp ht).2 hv h hn

theorem reflected_perm {X : Type*} (Q : Board X) : (Q.map List.reverse).flatten.Perm Q.flatten := by
  induction Q with
  | nil => simp
  | cons col cols ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact col.reverse_perm.append ih

/-- Pass an ordinary recording tableau in top-to-bottom column order.
The reversal here is precisely the source's Q↑. -/
theorem problem_6_9 (α : Fin k → ℕ) (Q : Board (Fin n))
    (hQ : Q.flatten.Nodup) :
    (colorings α (Q.map List.reverse)).card =
      transfer k (Q.map List.reverse) (fun s => if accept α s then 1 else 0) :=
  coloring_count α _ ((reflected_perm Q).nodup_iff.mpr hQ)

end TableauColoring

#print axioms TableauColoring.problem_6_9
