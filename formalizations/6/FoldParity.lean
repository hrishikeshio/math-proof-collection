import BlockReversal

/-! Folded boundary parity and the exclusion of aligned double cuts for
one-cycle reverse-layered permutations. Mark the fixed sites of the block
reversal directly; there are at most two. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {m : ℕ} (p : Perm (Fin (m+1)))

def boundary (x : ℕ) : Prop := ∀ i, (blockFlip p i).val < x ↔ i.val < x

def markers : Finset (Fin (m+1)) := Finset.univ.filter (fun i => blockFlip p i=i)
def past (x : ℕ) : Finset (Fin (m+1)) := (markers p).filter (fun i => i.val<x)

theorem boundary_at_descent (av : Avoids p) (t : Fin m) :
    boundary p (t.val+1) ↔ t ∉ rises p := by
  constructor
  · intro cut up
    have flip : blockFlip p t.succ < blockFlip p t.castSucc :=
      Fin.rev_lt_rev.mpr ((Finset.mem_filter.mp up).2)
    have left := (cut t.castSucc).mpr (by exact Nat.lt_succ_self _)
    have right := mt (cut t.succ).mp (Nat.lt_irrefl _)
    exact right (lt_trans flip left)
  · intro ht i
    have H := prefix_preserved av t ht i
    change (blockFlip p i).val≤t.val ↔ i.val≤t.val at H
    simpa only [Nat.lt_succ_iff] using H

theorem markers_le_two (h : Eligible p) : (markers p).card ≤ 2 := by
  have H := unmatched_count h
  change _ + (markers p).card = 2 at H
  omega

theorem past_mono {a b : ℕ} (h : a≤b) : past p a ⊆ past p b := by
  intro i hi
  obtain ⟨hm,lt⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm,lt.trans_le h⟩

/-- The number of sites preceding any actual boundary is congruent mod two
to the number of marked sites in that prefix. -/
theorem boundary_parity (av : Avoids p) {x : ℕ} (hn : x ≤ m+1) (cut : boundary p x) :
    x % 2 = (past p x).card % 2 := by
  classical
  let e := Fin.castLEEmb hn
  let f (j : Fin x) : Fin x := ⟨(blockFlip p (e j)).val, (cut _).mpr j.isLt⟩
  have lift (j : Fin x) : e (f j) = blockFlip p (e j) := rfl
  have inv : Function.Involutive f := by
    intro j
    apply e.injective
    rw [lift,lift,blockFlip_involutive av]
  let q : Perm (Fin x) := inv.toPerm _
  have power : q^2=1 := Equiv.ext (fun i => inv i)
  obtain ⟨k,hk⟩ := Perm.two_dvd_card_support power
  have fixed (i : Fin x) : q i=i ↔ blockFlip p (e i)=e i := by
    change f i=i ↔ _
    rw [←lift,e.injective.eq_iff]
  have same : q.supportᶜ.map e = past p x := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      have eq : q j=j := by simpa using hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(fixed j).mp eq⟩,j.isLt⟩
    · intro hi
      obtain ⟨hm,lt⟩ := Finset.mem_filter.mp hi
      let j : Fin x := ⟨i.val,lt⟩
      have ej : e j=i := rfl
      apply Finset.mem_map.mpr
      refine ⟨j,?_,ej⟩
      have eq := (fixed j).mpr (ej ▸ (Finset.mem_filter.mp hm).2)
      simpa using eq
  have cards := congrArg Finset.card same
  rw [Finset.card_map] at cards
  have N := Finset.card_compl_add_card q.support
  rw [Fintype.card_fin] at N
  omega

/-- Two aligned opposite boundaries would isolate the outer sites as a
proper invariant subset of the cyclic permutation. -/
theorem no_opposite_cuts (one : ∀ i j, p.SameCycle i j) {x : ℕ}
    (pos : 0<x) (short : 2*x < m+1) :
    ¬(boundary p x ∧ boundary p (m+1-x)) := by
  rintro ⟨left,right⟩
  let outer (i : Fin (m+1)) := i.val < x ∨ m+1-x ≤ i.val
  have rev (i : Fin (m+1)) : outer i.rev ↔ outer i := by
    change (m+1-(i.val+1)<x ∨ m+1-x ≤ m+1-(i.val+1)) ↔ _
    unfold outer
    omega
  have inner (i : Fin (m+1)) : outer (blockFlip p i) ↔ outer i := by
    unfold outer
    rw [left i,←not_lt,←not_lt (a:=i.val),right i]
  have conserved (i : Fin (m+1)) : outer (p i) ↔ outer i := by
    have e : (blockFlip p i).rev = p i := Fin.rev_rev _
    rw [←e,rev,inner]
  let z : Fin (m+1) := ⟨x,by omega⟩
  have start : outer 0 := Or.inl pos
  have stop : ¬outer z := by dsimp [outer,z]; omega
  obtain ⟨k,hk⟩ := (one 0 z).exists_nat_pow_eq
  have all (n : ℕ) : outer ((p^n) 0) := by
    induction n with
    | zero => exact start
    | succ n ih => rw [pow_succ',Perm.mul_apply]; exact (conserved _).mpr ih
  exact stop (hk ▸ all k)

/-- The number of marks that have already passed either end of a fold. -/
def outside (x : ℕ) : ℕ :=
  (past p x).card + ((markers p).card - (past p (m+1-x)).card)

/-- The two rows of the fold allow cuts at opposite parities of the
fold-coordinate precisely in these positions. -/
def staggered (x : ℕ) : Prop :=
  (past p x).card % 2 ≠ ((past p (m+1-x)).card + (m+1)) % 2

private theorem past_le (x : ℕ) : (past p x).card ≤ (markers p).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem outside_mono : Monotone (outside p) := by
  intro i j ij
  have L := Finset.card_le_card (past_mono p ij)
  have R := Finset.card_le_card (past_mono p (show m+1-j ≤ m+1-i by omega))
  unfold outside
  omega

theorem staggered_iff_one (H : Eligible p) {x : ℕ} (hx : 2*x ≤ m+1) :
    staggered p x ↔ outside p x=1 := by
  have endcut : boundary p (m+1) := fun i => iff_of_true (blockFlip p i).isLt i.isLt
  have allMarks : past p (m+1) = markers p := Finset.filter_true_of_mem (fun i _ => i.isLt)
  have parity := boundary_parity p H.1 le_rfl endcut
  rw [allMarks] at parity
  have size := markers_le_two p H
  have sub := Finset.card_le_card (past_mono p (show x ≤ m+1-x by omega))
  have cap := past_le p (m+1-x)
  unfold staggered outside
  omega

/-- On the folded half of the interval there can be at most one contiguous
run of positions where the two rows permit opposite parities. -/
theorem staggered_interval (H : Eligible p) {x y z : ℕ} (xy : x≤y) (yz : y≤z)
    (hz : 2*z ≤ m+1) (left : staggered p x) (right : staggered p z) : staggered p y := by
  have hx := (staggered_iff_one p H (show 2*x ≤ m+1 by omega)).mp left
  have hZ := (staggered_iff_one p H hz).mp right
  apply (staggered_iff_one p H (by omega)).mpr
  have A := outside_mono p xy
  have B := outside_mono p yz
  omega

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.boundary_parity
#print axioms CyclicEndpoints.Fold.no_opposite_cuts
