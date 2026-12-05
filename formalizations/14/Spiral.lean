import Mathlib

/-! Construction 3.4 of Du Preez et al. Each colored column is in physical
top-to-bottom order; empty columns are allowed between occupied columns.
Hrishikesh Huilgolkar. -/

namespace TableauColoring

/-- Read the highest, lowest, highest, ... remaining site. -/
def zigzag {X : Type*} : List X → List X
  | [] => []
  | x :: xs => x :: zigzag xs.reverse
termination_by xs => xs.length

theorem zigzag_perm {X : Type*} (xs : List X) : (zigzag xs).Perm xs := by
  induction xs using zigzag.induct with
  | case1 => simp [zigzag]
  | case2 x xs ih =>
    rw [zigzag]
    simp only [List.unattach_reverse, List.unattach_attach] at ih
    exact (ih.trans xs.reverse_perm).cons x

theorem zigzag_map {X Y : Type*} (f : X → Y) (xs : List X) :
    zigzag (xs.map f) = (zigzag xs).map f := by
  induction xs using zigzag.induct with
  | case1 => simp [zigzag]
  | case2 x xs ih => simpa [zigzag] using congrArg (List.cons (f x)) ih

/-- The optional return site is the lowest site, if eligible for a slash. -/
def parts {X : Type*} (occupiedToRight : Bool) (xs : List X) : List X × List X :=
  if occupiedToRight && 2 ≤ xs.length then
    (zigzag xs.dropLast, xs.getLast?.toList)
  else (zigzag xs, [])

theorem parts_perm {X : Type*} (b : Bool) (xs : List X) :
    ((parts b xs).1 ++ (parts b xs).2).Perm xs := by
  unfold parts
  split
  · have he : xs.dropLast ++ xs.getLast?.toList = xs := by
      cases xs with
      | nil => rfl
      | cons x xs => simpa [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] using
          (List.dropLast_concat_getLast (List.cons_ne_nil x xs))
    exact ((zigzag_perm xs.dropLast).append_right xs.getLast?.toList).trans (List.Perm.of_eq he)
  · simpa using zigzag_perm xs

theorem parts_map {X Y : Type*} (f : X → Y) (b : Bool) (xs : List X) :
    parts b (xs.map f) = ((parts b xs).1.map f, (parts b xs).2.map f) := by
  simp only [parts, List.length_map]
  split <;> simp [zigzag_map, ← List.map_dropLast, List.getLast?_map, Option.toList_map]

/-- Literal inverse cycle: forward sites, then the suffix cycle before it
closes, then the return site of the current column. -/
def spiral {X : Type*} : List (List X) → List X
  | [] => []
  | xs :: xss =>
    let rest := spiral xss
    let p := parts (!rest.isEmpty) xs
    p.1 ++ rest ++ p.2

theorem spiral_perm {X : Type*} (xss : List (List X)) :
    (spiral xss).Perm xss.flatten := by
  induction xss with
  | nil => simp [spiral]
  | cons xs xss ih =>
    let p := parts (!(spiral xss).isEmpty) xs
    change (p.1 ++ spiral xss ++ p.2).Perm (xs ++ xss.flatten)
    rw [List.append_assoc]
    exact (((List.perm_append_comm.append_left p.1).trans
      (by rw [← List.append_assoc]; exact (parts_perm _ xs).append ih)))

theorem spiral_map {X Y : Type*} (f : X → Y) (xss : List (List X)) :
    spiral (xss.map (List.map f)) = (spiral xss).map f := by
  induction xss with
  | nil => simp [spiral]
  | cons xs xss ih =>
    simp [spiral, ih, parts_map]

/-- What the arrow entering a site must deliver, and what it carries on. -/
abbrev Arrow (α : Type*) := α × α

/-- Linear arrow equations with prescribed incoming and outgoing labels.
An arrow into a site puts the input of the preceding site in its output. -/
def Flows {α : Type*} : α → α → List (Arrow α) → Prop
  | a, b, [] => a = b
  | a, b, x :: xs => x.2 = a ∧ Flows x.1 b xs

def Cyclic {α : Type*} (xs : List (Arrow α)) : Prop :=
  xs = [] ∨ ∃ a, Flows a a xs

inductive Segment (α : Type*) where
  | empty
  | trace (entry exit : α) (ok : Bool)
  deriving DecidableEq

namespace Segment
variable {α : Type*} [DecidableEq α]

def join : Segment α → Segment α → Segment α
  | .empty, t => t
  | s, .empty => s
  | .trace a b p, .trace c d q => .trace a d (p && decide (b = c) && q)

def closed : Segment α → Bool
  | .empty => true
  | .trace a b p => p && decide (a = b)

def active : Segment α → Bool
  | .empty => false
  | .trace .. => true

def accepts : Segment α → α → α → Prop
  | .empty, a, b => a = b
  | .trace i j p, a, b => p = true ∧ i = a ∧ j = b

theorem join_assoc (p q r : Segment α) : (p.join q).join r = p.join (q.join r) := by
  cases p <;> cases q <;> cases r <;> simp [join, Bool.and_assoc]

def ofList : List (Arrow α) → Segment α
  | [] => .empty
  | x :: xs => (.trace x.2 x.1 true : Segment α).join (ofList xs)

theorem ofList_append (xs ys : List (Arrow α)) :
    ofList (xs ++ ys) = (ofList xs).join (ofList ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ofList, ih, join_assoc]

theorem active_ofList (xs : List (Arrow α)) : (ofList xs).active = !xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [ofList]; cases ofList xs <;> rfl

theorem accepts_ofList (xs : List (Arrow α)) (a b : α) :
    (ofList xs).accepts a b ↔ Flows a b xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change ((trace x.2 x.1 true).join (ofList xs)).accepts a b ↔
      x.2 = a ∧ Flows x.1 b xs
    rw [← ih]
    cases ofList xs <;> simp [join, accepts]
    aesop

theorem closed_ofList (xs : List (Arrow α)) : (ofList xs).closed = true ↔ Cyclic xs := by
  cases xs with
  | nil => simp [Cyclic, ofList, closed]
  | cons x xs =>
    simp only [Cyclic, List.cons_ne_nil, false_or, ← accepts_ofList]
    simp only [ofList]
    cases ofList xs <;> simp [join, accepts, closed, and_assoc] <;> aesop

omit [DecidableEq α] in
/-- Once inputs and the incoming label are fixed all outputs are forced. -/
theorem flows_unique {xs ys : List (Arrow α)} {a b c : α} (hx : Flows a b xs)
    (hy : Flows a c ys) (h : xs.map Prod.fst = ys.map Prod.fst) : xs = ys := by
  induction xs generalizing a ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨he, ht⟩ := List.cons.inj h
      obtain ⟨hx₁,hx₂⟩ := hx
      obtain ⟨hy₁,hy₂⟩ := hy
      have hh : x = y := Prod.ext he (hx₁.trans hy₁.symm)
      subst y
      exact congrArg (List.cons x) (ih hx₂ hy₂ ht)

omit [DecidableEq α] in
theorem flows_last {xs : List (Arrow α)} {a b : α} (hx : Flows a b xs) :
    (xs.map Prod.fst).getLast? = some b ∨ xs = [] := by
  induction xs generalizing a with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    obtain ⟨_, ht⟩ := hx
    rcases ih ht with hh | rfl
    · cases xs with
      | nil => simp at hh
      | cons y ys => exact Or.inl (by simpa using hh)
    · exact Or.inl (by simpa [Flows] using ht)

omit [DecidableEq α] in
theorem cyclic_unique {xs ys : List (Arrow α)} (hx : Cyclic xs) (hy : Cyclic ys)
    (h : xs.map Prod.fst = ys.map Prod.fst) : xs = ys := by
  rcases hx with rfl | ⟨a, ha⟩
  · cases ys <;> simp_all
  rcases hy with rfl | ⟨b, hb⟩
  · cases xs <;> simp_all
  rcases flows_last ha with hx | rfl
  · rcases flows_last hb with hy | rfl
    · have hab : a = b := Option.some.inj (hx.symm.trans (h ▸ hy))
      subst b
      exact flows_unique ha hb h
    · cases xs <;> simp_all
  · cases ys <;> simp_all

end Segment
end TableauColoring
