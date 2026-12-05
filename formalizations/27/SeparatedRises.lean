import Mathlib

/-!
# Two separated rises in an actual permutation

Hrishikesh Huilgolkar. The pattern, lowest-ascent-top statistic, and rank-production
rule are due to David Bevan, Gi-Sang Cheon and Sergey Kitaev, Section 3 of
https://doi.org/10.1016/j.ejc.2024.104117 . Ranks here start at zero.
-/

namespace SeparatedRises

open Finset

/-- In backwards reading order, a smaller earlier adjacent rise. -/
def low (b : ℕ) : List ℕ → Prop
  | x :: y :: w => (y < x ∧ x < b) ∨ low b (y :: w)
  | _ => False

/-- A later adjacent rise, with a strictly smaller earlier adjacent rise
in its *disjoint* suffix of the backwards word. -/
def bad : List ℕ → Prop
  | x :: y :: w => (y < x ∧ low y w) ∨ bad (y :: w)
  | _ => False

def backwards {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ :=
  (List.ofFn (fun i => (p i).val)).reverse

def Avoids {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop := ¬bad (backwards p)

noncomputable def count (n : ℕ) : ℕ := Nat.card {p : Equiv.Perm (Fin n) // Avoids p}

/-- The smallest top of an earlier rise, with a sentinel for no rise. -/
def top (d : ℕ) : List ℕ → ℕ
  | x :: y :: w => if y < x then min x (top d (y :: w)) else top d (y :: w)
  | _ => d

private theorem low_iff (d b : ℕ) (hb : b ≤ d) (w : List ℕ) :
    low b w ↔ top d w < b := by
  induction w using List.twoStepInduction with
  | nil => simp [low, top, Nat.not_lt_of_ge hb]
  | singleton => simp [low, top, Nat.not_lt_of_ge hb]
  | cons_cons x y w _ ih =>
    by_cases h : y < x <;> simp [low,top,h,ih]

private theorem low_self (y : ℕ) (w : List ℕ) : low y (y :: w) ↔ low y w := by
  cases w <;> simp [low]

def liftRank (j x : ℕ) := if x < j then x else x+1

private theorem lift_strict (j : ℕ) : StrictMono (liftRank j) := by
  intro a b ab
  dsimp [liftRank]
  split <;> split <;> omega

private theorem lift_min (j x y : ℕ) :
    liftRank j (min x y) = min (liftRank j x) (liftRank j y) :=
  (lift_strict j).monotone.map_min

private theorem low_map (j b : ℕ) (w : List ℕ) :
    low (liftRank j b) (w.map (liftRank j)) ↔ low b w := by
  induction w using List.twoStepInduction with
  | nil => simp [low]
  | singleton => simp [low]
  | cons_cons x y w _ ih =>
    simpa only [List.map_cons,low,(lift_strict j).lt_iff_lt] using
      (or_congr_right (a := y < x ∧ x < b) (ih y))

private theorem bad_map (j : ℕ) (w : List ℕ) :
    bad (w.map (liftRank j)) ↔ bad w := by
  induction w using List.twoStepInduction with
  | nil => simp [bad]
  | singleton => simp [bad]
  | cons_cons x y w _ ih =>
    simpa only [List.map_cons,bad,(lift_strict j).lt_iff_lt,low_map] using
      (or_congr_right (a := y < x ∧ low y w) (ih y))

private theorem top_map (j d : ℕ) (w : List ℕ) :
    top (liftRank j d) (w.map (liftRank j)) = liftRank j (top d w) := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y w _ ih =>
    simp only [List.map_cons, top,(lift_strict j).lt_iff_lt] at ih ⊢
    split <;> simp_all [lift_min]

def canAppend (k s j : ℕ) : Prop := s ≤ k ∨ j ≤ s
instance (k s j : ℕ) : Decidable (canAppend k s j) := by unfold canAppend; infer_instance

def nextTop (k s j : ℕ) := if s < j then min j (liftRank j k) else liftRank j k

theorem step {n j : ℕ} (hj : j ≤ n) (w : List ℕ) (hw : ∀ a ∈ w, a < n) :
    let s := w.headD n
    let k := top n w
    let w' := j :: w.map (liftRank j)
    (¬bad w' ↔ ¬bad w ∧ canAppend k s j) ∧ top (n+1) w' = nextTop k s j := by
  dsimp only
  have hn : liftRank j n = n+1 := if_neg (by omega)
  cases w with
  | nil => simp [top,bad,nextTop,canAppend,liftRank,show ¬n<j by omega]
  | cons y w =>
    have hy := hw y (by simp)
    have up : liftRank j y < j ↔ y < j := by unfold liftRank; split <;> omega
    have hl := low_map j y w
    have hb := bad_map j (y::w)
    have ht := top_map j n (y::w)
    have hl' := (low_self y w).symm.trans (low_iff n y (by omega) (y::w))
    simp only [List.map_cons,List.headD_cons,hn] at hb ht ⊢
    constructor
    · change ¬ ((liftRank j y < j ∧ low (liftRank j y) (List.map (liftRank j) w)) ∨
          bad (liftRank j y :: List.map (liftRank j) w)) ↔ _
      rw [up,hl,hl',hb]
      unfold canAppend
      simp only [not_or,not_and_or,not_lt]
      tauto
    · change (if liftRank j y < j then min j (top (n+1) _) else top (n+1) _) = _
      simp only [up,ht,nextTop]

/-- Insert the specified value at the specified place and relabel the other
positions and values in increasing order. -/
def insertCard {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) where
  toFun := p.insertNth v (fun i => v.succAbove (π i))
  invFun := v.insertNth p (fun i => p.succAbove (π.symm i))
  left_inv i := by
    by_cases hi : i=p
    · subst i
      simp
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      simp
  right_inv i := by
    by_cases hi : i=v
    · subst i
      simp
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      simp

@[simp] theorem insertCard_at {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
    insertCard p v π p=v := by simp [insertCard]

@[simp] theorem insertCard_other {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    insertCard p v π (p.succAbove j)=v.succAbove (π j) := by simp [insertCard]

theorem insertCard_order {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    insertCard p v π (p.succAbove i) < insertCard p v π (p.succAbove j) ↔ π i < π j := by
  simp [Fin.succAbove_lt_succAbove_iff]

theorem insertCard_injective {n : ℕ} (p v : Fin (n+1)) :
    Function.Injective (insertCard p v) := by
  intro π σ he
  apply Equiv.ext
  intro j
  have hh := congrArg (fun g : Equiv.Perm (Fin (n+1)) => g (p.succAbove j)) he
  simpa using hh

theorem exists_unique_delete {n : ℕ} (p : Fin (n+1)) (ρ : Equiv.Perm (Fin (n+1))) :
    ∃! π : Equiv.Perm (Fin n), insertCard p (ρ p) π=ρ := by
  classical
  let v := ρ p
  have other (j : Fin n) : ρ (p.succAbove j) ≠ v :=
    fun he => Fin.succAbove_ne p j (ρ.injective he)
  let lower (j : Fin n) := (Fin.exists_succAbove_eq (other j)).choose
  have lift (j : Fin n) : v.succAbove (lower j)=ρ (p.succAbove j) :=
    (Fin.exists_succAbove_eq (other j)).choose_spec
  have hinj : Function.Injective lower := by
    intro i j he
    have hs := congrArg v.succAbove he
    rw [lift,lift] at hs
    exact p.succAbove_right_injective (ρ.injective hs)
  let π := Equiv.ofBijective lower (Finite.injective_iff_bijective.mp hinj)
  have hex : insertCard p v π=ρ := by
    apply Equiv.ext
    intro i
    by_cases hi : i=p
    · subst i
      exact insertCard_at p v π
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      rw [insertCard_other]
      exact lift j
  exact ⟨π,hex,fun σ hσ => insertCard_injective p v (hσ.trans hex.symm)⟩

private noncomputable def appendEquiv (n : ℕ) :
    (Equiv.Perm (Fin n) × Fin (n+1)) ≃ Equiv.Perm (Fin (n+1)) := by
  apply Equiv.ofBijective (fun pq => insertCard (Fin.last n) pq.2 pq.1)
  constructor
  · rintro ⟨p,i⟩ ⟨q,j⟩ eq
    have same := congrArg (fun t : Equiv.Perm (Fin (n+1)) => t (Fin.last n)) eq
    simp only [insertCard_at] at same
    subst j
    exact Prod.ext (insertCard_injective _ _ eq) rfl
  · intro q
    obtain ⟨p,hp,_⟩ := exists_unique_delete (Fin.last n) q
    exact ⟨(p,q (Fin.last n)),hp⟩

private theorem backwards_append {n : ℕ} (j : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    backwards (insertCard (Fin.last n) j p) = j.val :: (backwards p).map (liftRank j.val) := by
  unfold backwards
  rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,insertCard_at]
  congr 1
  rw [List.map_reverse,List.map_ofFn]
  congr 2
  funext x
  have hx := insertCard_other (Fin.last n) j p x
  rw [Fin.succAbove_last_apply] at hx
  rw [hx]
  unfold Fin.succAbove liftRank
  by_cases h : (p x).val < j.val <;> simp [Fin.lt_def,h]

private theorem backwards_lt {n : ℕ} (p : Equiv.Perm (Fin n)) : ∀ a ∈ backwards p, a<n := by
  intro a ha
  simp only [backwards,List.mem_reverse,List.mem_ofFn] at ha
  obtain ⟨i,rfl⟩ := ha
  exact (p i).isLt

/-- Rank-state production, evaluated against an arbitrary terminal weight.
The recurrence only refers to integer ranks. -/
def production : (n : ℕ) → (ℕ → ℕ → ℕ) → ℕ
  | 0,f => f 0 0
  | n+1,f => production n fun k s => ∑ j : Fin (n+1),
      if canAppend k s j.val then f (nextTop k s j.val) j.val else 0

noncomputable def weight {n : ℕ} (p : Equiv.Perm (Fin n)) (f : ℕ → ℕ → ℕ) : ℕ := by
  classical
  exact if Avoids p then f (top n (backwards p)) ((backwards p).headD n) else 0

theorem production_correct (n : ℕ) (f : ℕ → ℕ → ℕ) :
    production n f = ∑ p : Equiv.Perm (Fin n), weight p f := by
  classical
  induction n generalizing f with
  | zero => simp [production,weight,Avoids,backwards,bad,top]
  | succ n ih =>
    rw [production,ih,← Equiv.sum_comp (appendEquiv n) fun p => weight p f,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    change weight p _ = ∑ j : Fin (n+1), weight (insertCard (Fin.last n) j p) f
    by_cases good : Avoids p
    · simp only [weight,if_pos good]
      apply Finset.sum_congr rfl
      intro j _
      have hs := step (show j.val≤n by omega) (backwards p) (backwards_lt p)
      dsimp only at hs
      simp only [Avoids,backwards_append,hs.1,List.headD_cons,hs.2,show ¬bad (backwards p) from good,
        not_false_eq_true,true_and]
    · rw [weight,if_neg good]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hs := step (show j.val≤n by omega) (backwards p) (backwards_lt p)
      dsimp only at hs
      simp [weight,Avoids,backwards_append,hs.1,show ¬¬bad (backwards p) from good]

/-- The exact rank recurrence counts the required actual permutations at every length. -/
theorem count_eq_production (n : ℕ) : count n = production n (fun _ _ => 1) := by
  classical
  rw [production_correct,count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [weight]

#print axioms count_eq_production

end SeparatedRises
