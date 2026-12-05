import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Item 10. Counting 312-avoiders whose square avoids 132

All indices use zero-based Fin n. Pattern predicates allow arbitrary i < j < k.
The first component ends at the minimum, and all later components are reversals.
-/
namespace SquareAvoids132

def Avoids312 {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ i j k, i < j → j < k → ¬(p j < p k ∧ p k < p i)

def Avoids132 {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ i j k, i < j → j < k → ¬(p i < p k ∧ p k < p j)

/-- The positions up to and including b contain precisely the same labels. -/
def IsCut {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Fin n) : Prop :=
  ∀ i, p i ≤ b ↔ i ≤ b

/-- Everything before the minimum of a 312-avoider is below everything after it. -/
theorem boundary_order {n : ℕ} [NeZero n] {p : Equiv.Perm (Fin n)}
    (ha : Avoids312 p) {z i j : Fin n} (hz : p z = 0)
    (hi : i ≤ z) (hj : z < j) : p i < p j := by
  have hne : p z ≠ p j := fun h => (ne_of_lt hj) (p.injective h)
  have hpos : p z < p j := lt_of_le_of_ne (by rw [hz]; exact Fin.zero_le _) hne
  rcases lt_or_eq_of_le hi with hi | rfl
  · by_contra! hle
    have hji : p j < p i := lt_of_le_of_ne hle (fun h => (ne_of_gt (hi.trans hj)) (p.injective h))
    exact ha i z j hi hj ⟨hpos, hji⟩
  · exact hpos

/-- For every 312-avoider the first component ends at the minimum.
The equality of the two sides of the cut uses bijectivity of the deck. -/
theorem minimum_is_cut {n : ℕ} [NeZero n] {p : Equiv.Perm (Fin n)}
    (ha : Avoids312 p) {z : Fin n} (hz : p z = 0) : IsCut p z := by
  classical
  let S := Finset.Iic z
  let T := S.image p
  have card : T.card = S.card := Finset.card_image_of_injective S p.injective
  have heq : T = S := by
    by_contra bad
    have ht : ¬T ⊆ S := fun h => bad (Finset.eq_of_subset_of_card_le h card.ge)
    have hs : ¬S ⊆ T := fun h => bad (Finset.eq_of_subset_of_card_le h card.le).symm
    obtain ⟨x, hx, hxs⟩ := Finset.not_subset.mp ht
    obtain ⟨y, hy, hyt⟩ := Finset.not_subset.mp hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hj : z < p.symm y := by
      by_contra! h
      exact hyt (Finset.mem_image.mpr ⟨p.symm y, Finset.mem_Iic.mpr h, p.apply_symm_apply y⟩)
    have sep := boundary_order ha hz (Finset.mem_Iic.mp hi) hj
    rw [p.apply_symm_apply] at sep
    exact hxs (Finset.mem_Iic.mpr (sep.le.trans (Finset.mem_Iic.mp hy)))
  intro i
  calc
    p i ≤ z ↔ p i ∈ S := Finset.mem_Iic.symm
    _ ↔ p i ∈ T := by rw [heq]
    _ ↔ i ∈ S := by
      constructor
      · intro h
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
        exact p.injective hji ▸ hj
      · intro h
        exact Finset.mem_image.mpr ⟨i, h, rfl⟩
    _ ↔ i ≤ z := Finset.mem_Iic

/-- Equivalently, among nonempty prefixes invariant under p, the shortest
one is the prefix through its minimum. -/
theorem minimum_le_every_cut {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    {z b : Fin (n + 1)} (hz : p z = 0) (hb : IsCut p b) : z ≤ b :=
  (hb z).mp (by rw [hz]; exact Fin.zero_le _)

def Indecomposable {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∀ b, IsCut p b → b = Fin.last n

theorem indecomposable_iff_last_zero {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    (ha : Avoids312 p) : Indecomposable p ↔ p (Fin.last n) = 0 := by
  constructor
  · intro hind
    have h := hind (p.symm 0) (minimum_is_cut ha (p.apply_symm_apply 0))
    rw [← h, p.apply_symm_apply]
  · intro h b hb
    exact le_antisymm (Fin.le_last b) (minimum_le_every_cut h hb)

def Good {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  Avoids312 p ∧ Avoids132 (fun i => p (p i))

/-- The ordinary direct sum on successive blocks of indices and values. -/
def directSum {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  (finSumFinEquiv.symm.trans (p.sumCongr q)).trans finSumFinEquiv

@[simp] theorem directSum_left {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (i : Fin m) :
    directSum p q (i.castAdd n) = (p i).castAdd n := by simp [directSum]

@[simp] theorem directSum_right {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (i : Fin n) :
    directSum p q (i.natAdd m) = (q i).natAdd m := by simp [directSum]

private theorem left_lt_right {m n : ℕ} (i : Fin m) (j : Fin n) :
    i.castAdd n < j.natAdd m := by
  change i.val < m + j.val
  omega

private theorem castAdd_lt {m n : ℕ} {i j : Fin m} :
    i.castAdd n < j.castAdd n ↔ i < j := Iff.rfl

abbrev Tail {n : ℕ} (p : Equiv.Perm (Fin n)) := Avoids312 p ∧ ∀ i, p (p i)=i

private theorem tail_good {n : ℕ} {p : Equiv.Perm (Fin n)} (h : Tail p) : Good p := by
  refine ⟨h.1,?_⟩
  intro i j k _ jk bad
  simpa only [h.2, not_lt_of_gt jk] using bad.2

private theorem avoid312_sum {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Avoids312 (directSum p q) ↔ Avoids312 p ∧ Avoids312 q := by
  simp only [Avoids312, Fin.forall_fin_add, directSum_left, directSum_right, castAdd_lt,
    Fin.natAdd_lt_natAdd_iff, left_lt_right, not_lt_of_ge (le_of_lt (left_lt_right _ _))]
  aesop

private theorem join_avoids132 {s t : ℕ} (p : Equiv.Perm (Fin s)) (q : Equiv.Perm (Fin t))
    (pb : Avoids132 (fun i => p (p i))) (qb : ∀ i, q (q i)=i) :
    Avoids132 (fun i => directSum p q (directSum p q i)) := by
  simp only [Avoids132,Fin.forall_fin_add,directSum_left,directSum_right,castAdd_lt,
    Fin.natAdd_lt_natAdd_iff,left_lt_right,not_lt_of_ge (le_of_lt (left_lt_right _ _)),qb]
  unfold Avoids132 at pb
  grind

theorem good_directSum_iff {m n : ℕ} (p : Equiv.Perm (Fin (m+1))) (q : Equiv.Perm (Fin n)) :
    Good (directSum p q) ↔ Good p ∧ Tail q := by
  constructor
  · rintro ⟨ac,bc⟩
    obtain ⟨p0,q0⟩ := (avoid312_sum p q).mp ac
    have left : Good p := ⟨p0,fun i j k ij jk bad => by
      apply bc (i.castAdd n) (j.castAdd n) (k.castAdd n) ij jk
      simpa only [directSum_left,castAdd_lt] using bad⟩
    have mono : StrictMono (fun i => q (q i)) := by
      intro j k jk
      by_contra! neg
      have kj := neg.lt_of_ne (fun e => jk.ne (q.injective (q.injective e)).symm)
      apply bc ((0 : Fin (m+1)).castAdd n) (j.natAdd (m+1)) (k.natAdd (m+1))
        (left_lt_right _ _) ((Fin.natAdd_lt_natAdd_iff _).mpr jk)
      simp only [directSum_left,directSum_right]
      exact ⟨left_lt_right _ _,(Fin.natAdd_lt_natAdd_iff _).mpr kj⟩
    exact ⟨left,q0,fun i => congrFun mono.eq_id i⟩
  · rintro ⟨⟨pa,pb⟩,qa,qb⟩
    exact ⟨(avoid312_sum p q).mpr ⟨pa,qa⟩,join_avoids132 p q pb qb⟩

/-- The low values, including the initial value, occur in descending order. -/
theorem low_values_decrease {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    (ha : Avoids312 p) {i j : Fin (n + 1)} (hij : i < j) (hj : p j ≤ p 0) :
    p j < p i := by
  have hj0 : p j < p 0 := lt_of_le_of_ne hj (fun h =>
    (not_le_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij)) ((p.injective h).le))
  rcases eq_or_lt_of_le (Fin.zero_le i) with hi | hi
  · simpa [← hi] using hj0
  · by_contra! h
    exact ha 0 i j hi hij ⟨lt_of_le_of_ne h (fun e => (ne_of_lt hij) (p.injective e)), hj0⟩

/-! Splitting and counting at a specified component boundary. -/

private def prefixIndices (m n : ℕ) :
    Fin m ≃ {i : Fin (m+n) // i.val < m} where
  toFun i := ⟨i.castAdd n, i.isLt⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def suffixIndices (m n : ℕ) :
    Fin n ≃ {i : Fin (m+n) // m ≤ i.val} where
  toFun i := ⟨i.natAdd m, by change m ≤ m + i.val; omega⟩
  invFun i := ⟨i.val.val - m, by have := i.val.isLt; omega⟩
  left_inv i := Fin.ext (by change m + i.val - m = i.val; omega)
  right_inv i := Subtype.ext (Fin.ext (by change m + (i.val.val - m) = i.val.val; have := i.2; omega))

private def prefixPart {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i, (p i).val < m ↔ i.val < m) : Equiv.Perm (Fin m) :=
  (prefixIndices m n).symm.permCongr (p.subtypeEquiv (fun i => (h i).symm))

private def suffixPart {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i, (p i).val < m ↔ i.val < m) : Equiv.Perm (Fin n) :=
  (suffixIndices m n).symm.permCongr (p.subtypeEquiv (fun i => by
    have := h i
    change m ≤ i.val ↔ m ≤ (p i).val
    omega))

private theorem prefixPart_lift {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i, (p i).val < m ↔ i.val < m) (i : Fin m) :
    (prefixPart p h i).castAdd n = p (i.castAdd n) := Fin.ext rfl

private theorem suffixPart_lift {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i, (p i).val < m ↔ i.val < m) (i : Fin n) :
    (suffixPart p h i).natAdd m = p (i.natAdd m) := by
  apply Fin.ext
  change m + ((p (i.natAdd m)).val - m) = (p (i.natAdd m)).val
  have hh := h (i.natAdd m)
  change (p (i.natAdd m)).val < m ↔ m + i.val < m at hh
  omega

/-- Every invariant initial interval gives a direct sum of two definite
permutations. There are no choices in the two standardized blocks. -/
theorem split_at_boundary {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i, (p i).val < m ↔ i.val < m) :
    ∃! a : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), directSum a.1 a.2 = p := by
  refine ⟨⟨prefixPart p h, suffixPart p h⟩, ?_, ?_⟩
  · apply Equiv.ext
    refine Fin.addCases ?_ ?_
    · intro i
      simpa only [directSum_left] using prefixPart_lift p h i
    · intro i
      simpa only [directSum_right] using suffixPart_lift p h i
  · rintro ⟨a,b⟩ e
    apply Prod.ext
    · apply Equiv.ext
      intro i
      have hi := congrArg (fun v : Equiv.Perm _ => v (i.castAdd n)) e
      have hl := prefixPart_lift p h i
      simp only [directSum_left] at hi
      have e' := congrArg Fin.val (hi.trans hl.symm)
      exact Fin.ext e'
    · apply Equiv.ext
      intro i
      have hi := congrArg (fun v : Equiv.Perm _ => v (i.natAdd m)) e
      have hl := suffixPart_lift p h i
      simp only [directSum_right] at hi
      have e' := congrArg Fin.val (hi.trans hl.symm)
      change m + (b i).val = m + (suffixPart p h i).val at e'
      exact Fin.ext (Nat.add_left_cancel e')

abbrev GoodDeck (n : ℕ) := {p : Equiv.Perm (Fin n) // Good p}

abbrev HeadDeck (m : ℕ) := {p : Equiv.Perm (Fin (m+1)) // Good p ∧ p (Fin.last m) = 0}

abbrev TailDeck (n : ℕ) := {p : Equiv.Perm (Fin n) // Tail p}

/-- A fixed minimum position, expressed with a natural index so that equal
ambient deck lengths can be substituted without any casts of permutations. -/
abbrev MinimumFiber (n m : ℕ) :=
  {p : GoodDeck n // ∃ i : Fin n, i.val = m ∧ (p.val i).val = 0}

private def joinAt (m n : ℕ) (parts : HeadDeck m × TailDeck n) :
    MinimumFiber ((m+1)+n) m :=
  ⟨⟨directSum parts.1.val parts.2.val,
      (good_directSum_iff _ _).mpr ⟨parts.1.property.1, parts.2.property⟩⟩,
      ⟨(Fin.last m).castAdd n, rfl, by simp [parts.1.property.2]⟩⟩

/-- The exact bijection behind the convolution: fixing the minimum position
leaves an indecomposable of the prescribed size and an independent suffix. -/
theorem joinAt_bijective (m n : ℕ) : Function.Bijective (joinAt m n) := by
  classical
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ e
    have eq : directSum a b = directSum c d := congrArg (fun p => p.val.val) e
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      have e' := congrArg (fun p : Equiv.Perm _ => (p (i.castAdd n)).val) eq
      exact Fin.ext (by simpa using e')
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      have e' := congrArg (fun p : Equiv.Perm _ => (p (i.natAdd (m+1))).val) eq
      have ee : (m+1) + (b i).val = (m+1) + (d i).val := by simpa using e'
      exact Fin.ext (Nat.add_left_cancel ee)
  · rintro ⟨⟨p,hp⟩,i,hi,hpi⟩
    let : NeZero ((m+1)+n) := ⟨by omega⟩
    have cut := minimum_is_cut hp.1 (show p i = 0 from Fin.ext hpi)
    have hcut (j : Fin ((m+1)+n)) : (p j).val < m+1 ↔ j.val < m+1 := by
      have h := cut j
      change (p j).val ≤ i.val ↔ j.val ≤ i.val at h
      omega
    obtain ⟨⟨a,b⟩,hab,_⟩ := split_at_boundary p hcut
    change directSum a b = p at hab
    have good := (good_directSum_iff a b).mp (hab ▸ hp)
    have ieq : i = (Fin.last m).castAdd n := Fin.ext hi
    have hz : a (Fin.last m) = 0 := by
      change (p i).val = 0 at hpi
      rw [ieq, ← hab, directSum_left] at hpi
      exact Fin.ext hpi
    exact ⟨⟨⟨a,good.1,hz⟩,⟨b,good.2⟩⟩, Subtype.ext (Subtype.ext hab)⟩

theorem card_minimumFiber (m n : ℕ) :
    Nat.card (MinimumFiber ((m+1)+n) m) =
      Nat.card (HeadDeck m) * Nat.card (TailDeck n) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ (joinAt_bijective m n)).symm

private def minFiberEquiv (n : ℕ) :
    (Σ j : Fin (n+1), MinimumFiber (n+1) j.val) ≃ GoodDeck (n+1) where
  toFun f := f.2.val
  invFun p := ⟨p.val.symm 0, ⟨p, p.val.symm 0, rfl, by simp⟩⟩
  left_inv := by
    rintro ⟨m,⟨p,i,him,hi⟩⟩
    have h0 : p.val i = 0 := Fin.ext hi
    have em : p.val.symm 0 = m := by
      rw [← h0,p.val.symm_apply_apply]
      exact Fin.ext him
    subst m
    rfl
  right_inv _ := rfl

/-- Unconditional convolution for the actual permutation counts. -/
theorem actual_renewal (n : ℕ) :
    Nat.card (GoodDeck (n+1)) = ∑ j : Fin (n+1),
      Nat.card (HeadDeck j.val) * Nat.card (TailDeck (n-j.val)) := by
  classical
  rw [Nat.card_congr (minFiberEquiv n).symm, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  have ee : n+1 = (j.val+1)+(n-j.val) := by have := j.isLt; omega
  calc
    Nat.card (MinimumFiber (n+1) j.val) =
      Nat.card (MinimumFiber ((j.val+1)+(n-j.val)) j.val) :=
        congrArg (fun t => Nat.card (MinimumFiber t j.val)) ee
    _ = _ := card_minimumFiber _ _

theorem actual_empty : Nat.card (GoodDeck 0) = 1 := by
  let p : GoodDeck 0 := ⟨1, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  let : Nonempty (GoodDeck 0) := ⟨p⟩
  apply Nat.card_unique


#print axioms actual_renewal
private theorem tail_directSum_iff {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Tail (directSum p q) ↔ Tail p ∧ Tail q := by
  have sq : (∀ i, directSum p q (directSum p q i)=i) ↔
      (∀ i, p (p i)=i) ∧ (∀ i, q (q i)=i) := by
    simp only [Fin.forall_fin_add,directSum_left,directSum_right,Fin.castAdd_inj,Fin.natAdd_inj]
  unfold Tail
  rw [avoid312_sum,sq]
  tauto

abbrev TailHead (m : ℕ) := {p : Equiv.Perm (Fin (m+1)) // Tail p ∧ p (Fin.last m)=0}

theorem tail_head_unique {m : ℕ} (v : TailHead m) : v.val = Fin.revPerm := by
  let p := v.val
  have first : p 0=Fin.last m := v.property.2 ▸ v.property.1.2 (Fin.last m)
  have anti : StrictAnti p := fun _ j ij => low_values_decrease v.property.1.1 ij
    (show p j ≤ p 0 by rw [first]; exact Fin.le_last _)
  have ids : (Fin.rev ∘ p)=id := (Fin.rev_strictAnti.comp anti).eq_id
  exact Equiv.ext fun i => Fin.rev_inj.mp (by
    simpa only [Fin.rev_rev,Function.comp_apply,id_eq,Fin.revPerm_apply] using congrFun ids i)

private theorem card_tailHead (m : ℕ) : Nat.card (TailHead m)=1 := by
  let : Nonempty (TailHead m) := ⟨⟨Fin.revPerm,⟨(fun i j k _ jk h =>
    (Fin.rev_strictAnti jk).not_gt h.1),Fin.rev_rev⟩,Fin.rev_last m⟩⟩
  let : Subsingleton (TailHead m) := ⟨fun x y => Subtype.ext ((tail_head_unique x).trans
    (tail_head_unique y).symm)⟩
  exact Nat.card_unique

/-- A fixed minimum position, expressed with a natural index so that equal
ambient deck lengths can be substituted without any casts of permutations. -/
abbrev TailFiber (n m : ℕ) :=
  {p : TailDeck n // ∃ i : Fin n, i.val = m ∧ (p.val i).val = 0}

private def joinTailAt (m n : ℕ) (parts : TailHead m × TailDeck n) :
    TailFiber ((m+1)+n) m :=
  ⟨⟨directSum parts.1.val parts.2.val,
      (tail_directSum_iff _ _).mpr ⟨parts.1.property.1, parts.2.property⟩⟩,
      ⟨(Fin.last m).castAdd n, rfl, by simp [parts.1.property.2]⟩⟩

/-- The exact bijection behind the convolution: fixing the minimum position
leaves an indecomposable of the prescribed size and an independent suffix. -/
theorem joinTailAt_bijective (m n : ℕ) : Function.Bijective (joinTailAt m n) := by
  classical
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ e
    have eq : directSum a b = directSum c d := congrArg (fun p => p.val.val) e
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      have e' := congrArg (fun p : Equiv.Perm _ => (p (i.castAdd n)).val) eq
      exact Fin.ext (by simpa using e')
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      have e' := congrArg (fun p : Equiv.Perm _ => (p (i.natAdd (m+1))).val) eq
      have ee : (m+1) + (b i).val = (m+1) + (d i).val := by simpa using e'
      exact Fin.ext (Nat.add_left_cancel ee)
  · rintro ⟨⟨p,hp⟩,i,hi,hpi⟩
    let : NeZero ((m+1)+n) := ⟨by omega⟩
    have cut := minimum_is_cut hp.1 (show p i = 0 from Fin.ext hpi)
    have hcut (j : Fin ((m+1)+n)) : (p j).val < m+1 ↔ j.val < m+1 := by
      have h := cut j
      change (p j).val ≤ i.val ↔ j.val ≤ i.val at h
      omega
    obtain ⟨⟨a,b⟩,hab,_⟩ := split_at_boundary p hcut
    change directSum a b = p at hab
    have good := (tail_directSum_iff a b).mp (hab ▸ hp)
    have ieq : i = (Fin.last m).castAdd n := Fin.ext hi
    have hz : a (Fin.last m) = 0 := by
      change (p i).val = 0 at hpi
      rw [ieq, ← hab, directSum_left] at hpi
      exact Fin.ext hpi
    exact ⟨⟨⟨a,good.1,hz⟩,⟨b,good.2⟩⟩, Subtype.ext (Subtype.ext hab)⟩

theorem card_tailFiber (m n : ℕ) :
    Nat.card (TailFiber ((m+1)+n) m) =
      Nat.card (TailHead m) * Nat.card (TailDeck n) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ (joinTailAt_bijective m n)).symm

private def tailFiberEquiv (n : ℕ) :
    (Σ j : Fin (n+1), TailFiber (n+1) j.val) ≃ TailDeck (n+1) where
  toFun f := f.2.val
  invFun p := ⟨p.val.symm 0, ⟨p, p.val.symm 0, rfl, by simp⟩⟩
  left_inv := by
    rintro ⟨m,⟨p,i,him,hi⟩⟩
    have h0 : p.val i = 0 := Fin.ext hi
    have em : p.val.symm 0 = m := by
      rw [← h0,p.val.symm_apply_apply]
      exact Fin.ext him
    subst m
    rfl
  right_inv _ := rfl

/-- Unconditional convolution for the actual permutation counts. -/
theorem tail_renewal (n : ℕ) :
    Nat.card (TailDeck (n+1)) = ∑ j : Fin (n+1),
      Nat.card (TailHead j.val) * Nat.card (TailDeck (n-j.val)) := by
  classical
  rw [Nat.card_congr (tailFiberEquiv n).symm, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  have ee : n+1 = (j.val+1)+(n-j.val) := by have := j.isLt; omega
  calc
    Nat.card (TailFiber (n+1) j.val) =
      Nat.card (TailFiber ((j.val+1)+(n-j.val)) j.val) :=
        congrArg (fun t => Nat.card (TailFiber t j.val)) ee
    _ = _ := card_tailFiber _ _


private theorem tail_empty : Nat.card (TailDeck 0)=1 := by
  let : Nonempty (TailDeck 0) := ⟨⟨1,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  exact Nat.card_unique

private theorem tail_prefix_sum (n : ℕ) :
    Nat.card (TailDeck (n+1))=∑ j ∈ Finset.range (n+1), Nat.card (TailDeck j) := by
  rw [tail_renewal]
  simp only [card_tailHead,one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => Nat.card (TailDeck (n-j)))]
  exact Finset.sum_range_reflect (fun j => Nat.card (TailDeck j)) (n+1)

theorem tail_count (n : ℕ) : Nat.card (TailDeck (n+1))=2^n := by
  induction n with
  | zero => simp [tail_prefix_sum,tail_empty]
  | succ n ih =>
    rw [tail_prefix_sum,Finset.sum_range_succ,←tail_prefix_sum,ih,pow_succ]
    omega

theorem unrestricted_from_heads (n : ℕ) :
    Nat.card (GoodDeck (n+1)) = ∑ j : Fin (n+1),
      Nat.card (HeadDeck j.val) * (if n=j.val then 1 else 2^(n-j.val-1)) := by
  rw [actual_renewal]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : n=j.val
  · simp [eq,tail_empty]
  · have b := j.isLt
    obtain ⟨t,ht⟩ : ∃ t,n-j.val=t+1 := ⟨n-j.val-1,by omega⟩
    simp [eq,ht,tail_count]

#print axioms tail_count
#print axioms unrestricted_from_heads
/-! The overlap of the low entries with the terminal segment of the square. -/

private theorem initial_set {N : ℕ} (S : Finset (Fin N))
    (lower : ∀ ⦃x y : Fin N⦄, x ≤ y → y ∈ S → x ∈ S) (i : Fin N) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have bound := Finset.card_le_card (show Finset.Iic i ⊆ S from fun _ h => lower (Finset.mem_Iic.mp h) hi)
    rw [Fin.card_Iic] at bound
    omega
  · intro bound
    by_contra bad
    have inc : S ⊆ Finset.Iio i := by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun ge => bad (lower ge hj))
    have small := Finset.card_le_card inc
    rw [Fin.card_Iio] at small
    omega

private theorem filter_perm_card {N : ℕ} (p : Equiv.Perm (Fin N))
    (S T : Finset (Fin N)) (h : ∀ i, i ∈ S ↔ p i ∈ T) : S.card=T.card := by
  classical
  have eq : S.image p=T := by
    ext i
    constructor
    · rintro v
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp v
      exact (h _).mp hu
    · intro hi
      exact Finset.mem_image.mpr ⟨p.symm i,(h _).mpr (by simpa using hi),p.apply_symm_apply _⟩
  rw [←eq,Finset.card_image_of_injective S p.injective]

private theorem crossing_preimage {N : ℕ} {p : Equiv.Perm (Fin N)}
    (avoids : Avoids312 p) {i : Fin N} (low : p i < i) : p.symm i < i := by
  classical
  by_contra! ge
  have strict : i<p.symm i := ge.lt_of_ne (fun e => low.ne ((congrArg p e).trans (p.apply_symm_apply i)))
  let S := Finset.Iic i
  have missing : i ∉ S.image p := by
    rintro mem
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp mem
    have je : j=p.symm i := (p.injective (e.trans (p.apply_symm_apply i).symm))
    exact strict.not_ge (je ▸ Finset.mem_Iic.mp hj)
  have outside : ¬ S.image p ⊆ S := by
    intro sub
    have equal := Finset.eq_of_subset_of_card_le sub
      (by rw [Finset.card_image_of_injective S p.injective])
    apply missing
    rw [equal]
    exact Finset.mem_Iic.mpr (le_refl i)
  obtain ⟨x,hx,edge⟩ := Finset.not_subset.mp outside
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  have hi : i<p j := lt_of_not_ge fun ge => edge (Finset.mem_Iic.mpr ge)
  have ji : j < i := (Finset.mem_Iic.mp hj).lt_of_ne (fun eq => by subst j; exact low.asymm hi)
  exact avoids j i (p.symm i) ji strict (by simpa using And.intro low hi)

private def highSquare {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => p 0 < p (p i)

/-- If the permutation ends in zero, every square value above its final value
comes before every square value below it. -/
theorem square_low_suffix {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (ending : p (Fin.last n)=0) (i : Fin (n+1)) :
    p (p i) ≤ p 0 ↔ n-(p 0).val ≤ i.val := by
  let S := highSquare p
  have mem (j : Fin (n+1)) : j ∈ S ↔ p 0 < p (p j) := by simp [S,highSquare]
  have lower ⦃u v : Fin (n+1)⦄ (uv : u≤v) (hv : v ∈ S) : u ∈ S := by
    have vh := (mem v).mp hv
    by_contra nu
    have uh := le_of_not_gt (fun e => nu ((mem u).mpr e))
    have uv' := uv.lt_of_ne (fun eq => nu (eq ▸ hv))
    have last : v < Fin.last n := (Fin.le_last _).lt_of_ne (fun e => by
      rw [e,ending] at vh; exact vh.false)
    have uh' := uh.lt_of_ne (fun e => by
      have z := p.injective e
      have l := p.injective (z.trans ending.symm)
      exact (uv'.trans last).ne l)
    exact hp.2 u v (Fin.last n) uv' last (by simpa only [ending] using And.intro uh' vh)
  have crd : S.card=n-(p 0).val := by
    have same := filter_perm_card (p.trans p) S (Finset.Ioi (p 0))
      (fun j => (mem j).trans Finset.mem_Ioi.symm)
    rw [same,Fin.card_Ioi]
    have := (p 0).isLt
    omega
  have bound := (mem i).symm.trans (initial_set S lower i)
  rw [crd] at bound
  exact ⟨fun h => le_of_not_gt fun v => h.not_gt (bound.mpr v),
    fun h => le_of_not_gt fun v => h.not_gt (bound.mp v)⟩

#print axioms square_low_suffix
private theorem prefix_card {N k : ℕ} (hk : k≤N) :
    (Finset.univ.filter (fun i : Fin N => i.val<k)).card=k := by
  let S := (Finset.range k).attachFin (fun _ hx => (Finset.mem_range.mp hx).trans_le hk)
  have eq : Finset.univ.filter (fun i : Fin N => i.val<k) = S := by
    ext i
    simp [S,Finset.mem_attachFin]
  rw [eq,Finset.card_attachFin,Finset.card_range]

private def smallHead {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => i ≤ p 0 ∧ p i ≤ p 0

/-- The two readings of the small values give the same overlap. With first
letter a in one-based notation, m high values, and t small values among the
first a positions, this entails a=t+min(t,m). -/
theorem first_entry_overlap {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (ending : p (Fin.last n)=0) :
    let t := (smallHead p).card
    let m := n-(p 0).val
    (p 0).val+1 = t + min t m ∧
      ∀ i : Fin (n+1), (i ≤ p 0 ∧ p i ≤ p 0) ↔ i.val<t := by
  classical
  let S := Finset.univ.filter (fun i => p i ≤ p 0)
  let A := smallHead p
  let m := n-(p 0).val
  let T := Finset.univ.filter (fun i : Fin (n+1) => m ≤ i.val)
  have sm (i : Fin (n+1)) : i ∈ S ↔ p i ≤ p 0 := by simp [S]
  have am (i : Fin (n+1)) : i ∈ A ↔ i ≤ p 0 ∧ p i ≤ p 0 := by simp [A,smallHead]
  have tm (i : Fin (n+1)) : i ∈ T ↔ m ≤ i.val := by simp [T]
  have pre (i : Fin (n+1)) : i ∈ S ↔ p.symm i ∈ T := by
    rw [sm,tm]
    simpa only [p.apply_symm_apply,m] using square_low_suffix hp ending (p.symm i)
  have lower ⦃i j : Fin (n+1)⦄ (ij : i≤j) (hj : j ∈ A) : i ∈ A := by
    obtain ⟨jlow,jmem⟩ := (am j).mp hj
    have back : p.symm j ≤ p.symm i := by
      by_contra! neg
      have same := low_values_decrease hp.1 neg (show p (p.symm j) ≤ p 0 by simpa using jlow)
      simp only [p.apply_symm_apply,not_lt_of_ge ij] at same
    apply (am i).mpr
    refine ⟨ij.trans jlow,(sm i).mp ((pre i).mpr ((tm _).mpr ?_))⟩
    exact le_trans ((tm _).mp ((pre j).mp ((sm j).mpr jmem))) back
  have initial (i : Fin (n+1)) := initial_set A lower i
  have outside (i : Fin (n+1)) (hi : i ∈ S) (hh : p 0 < i) : i ∈ T :=
    (tm i).mpr ((tm _).mp ((pre i).mp hi) |>.trans (crossing_preimage hp.1
      (((sm i).mp hi).trans_lt hh)).le)
  have src : S.card=(p 0).val+1 := by
    rw [filter_perm_card p S (Finset.Iic (p 0)) (fun i => (sm i).trans Finset.mem_Iic.symm),
      Fin.card_Iic]
  have overlap : (S ∩ T).card=A.card := by
    apply filter_perm_card p
    intro i
    rw [Finset.mem_inter,am,sm,tm]
    exact and_congr_right (fun _ => (square_low_suffix hp ending i).symm)
  have diff : S \ T=Finset.univ.filter (fun i : Fin (n+1) => i.val<min A.card m) := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,lt_min_iff]
    constructor
    · rintro ⟨mem,early⟩
      have il : i ≤ p 0 := le_of_not_gt (fun high => early (outside i mem high))
      exact ⟨(initial i).mp ((am i).mpr ⟨il,(sm i).mp mem⟩),lt_of_not_ge (fun e => early ((tm i).mpr e))⟩
    · rintro ⟨ix,iy⟩
      exact ⟨(sm i).mpr ((am i).mp ((initial i).mpr ix)).2,fun tt => iy.not_ge ((tm i).mp tt)⟩
  have split := Finset.card_sdiff_add_card_inter S T
  rw [diff,prefix_card (by have q := (p 0).isLt; dsimp only [m]; omega),overlap,src] at split
  exact ⟨show (p 0).val+1=A.card+min A.card m by omega,fun i => (am i).symm.trans (initial i)⟩

/-- If the one-based first entry is odd, at most half that many larger entries
can occur. In particular an entry of 2b+1 forces size at most 3b+1. -/
theorem odd_first_size_bound {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (ending : p (Fin.last n)=0) (odd : ((p 0).val+1)%2=1) :
    2*(n-(p 0).val) ≤ (p 0).val+1 := by
  have h := (first_entry_overlap hp ending).1
  omega

#print axioms first_entry_overlap
#print axioms odd_first_size_bound
/-- In the high-first range every large entry lies in one middle interval.
The two outside intervals decrease through exactly the remaining labels. -/
theorem high_first_bands {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (ending : p (Fin.last n)=0)
    (rangeBound : 2*(n-(p 0).val) ≤ (p 0).val+1) :
    let a := (p 0).val+1
    let m := n-(p 0).val
    let t := a-m
    (∀ i : Fin (n+1), p i ≤ p 0 ↔ i.val<t ∨ a ≤ i.val) ∧
    (∀ i : Fin (n+1), i.val<t → (p i).val=a-1-i.val) ∧
    (∀ i : Fin (n+1), a ≤ i.val → (p i).val=n-i.val) := by
  classical
  let a := (p 0).val+1
  let m := n-(p 0).val
  let t := a-m
  have size : a+m=n+1 := by have := (p 0).isLt; dsimp [a,m]; omega
  have ma : 2*m≤a := rangeBound
  have ta : t+m=a := by dsimp [t];omega
  obtain ⟨overlap,ord⟩ := first_entry_overlap hp ending
  change a=(smallHead p).card+min (smallHead p).card m at overlap
  have ts : (smallHead p).card=t := by dsimp [t];omega
  rw [ts] at ord
  let S := Finset.univ.filter fun i : Fin (n+1) => p i ≤ p 0
  let R := Finset.univ.filter fun i : Fin (n+1) => i.val<t ∨ a ≤ i.val
  have sm (i : Fin (n+1)) : i ∈ S ↔ p i ≤ p 0 := by simp [S]
  have rm (i : Fin (n+1)) : i ∈ R ↔ i.val<t ∨ a ≤ i.val := by simp [R]
  have smallCard : S.card=a := by
    rw [filter_perm_card p S (Finset.Iic (p 0)) (fun i => (sm i).trans Finset.mem_Iic.symm),Fin.card_Iic]
  have sub : S ⊆ R := by
    intro i hi
    apply (rm i).mpr
    by_cases le : i ≤ p 0
    · exact Or.inl ((ord i).mp ⟨le,(sm i).mp hi⟩)
    · right; change (p 0).val+1 ≤ i.val
      exact lt_of_not_ge le
  have rcard : R.card=a := by
    let A := Finset.univ.filter (fun i : Fin (n+1) => i.val<t)
    let B := Finset.Ioi (p 0)
    have eq : R=A∪B := by ext i; simp only [R,A,B,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_union,Finset.mem_Ioi]; rfl
    have dj : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro i x y
      have hi : i.val<t := by simpa [A] using x
      have hy : p 0 < i := Finset.mem_Ioi.mp y
      change t+m=(p 0).val+1 at ta
      omega
    rw [eq,Finset.card_union_of_disjoint dj,show A.card=t from prefix_card (by omega),
      Fin.card_Ioi]
    change t+(n+1-1-(p 0).val)=a
    dsimp only [m] at ta
    omega
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [smallCard,rcard])
  have band (i : Fin (n+1)) : p i ≤ p 0 ↔ i.val<t ∨ a ≤ i.val :=
    (sm i).symm.trans ((show i ∈ S ↔ i ∈ R by rw [eq]).trans (rm i))
  refine ⟨band,?_,?_⟩
  · intro i hi
    have veryLow := (band i).mpr (Or.inl hi)
    have trueLeft : (Finset.Iio i).card=(Finset.Ioc (p i) (p 0)).card := by
      apply filter_perm_card p
      intro j
      rw [Finset.mem_Iio,Finset.mem_Ioc]
      constructor
      · intro ji
        exact ⟨low_values_decrease hp.1 ji veryLow,(band j).mpr (Or.inl (lt_trans ji hi))⟩
      · rintro ⟨above,lo⟩
        by_contra! bound
        rcases bound.eq_or_lt with e|e
        · subst j; exact above.false
        · exact above.asymm (low_values_decrease hp.1 e lo)
    rw [Fin.card_Iio,Fin.card_Ioc] at trueLeft
    change (p i).val=a-1-i.val
    change (p i).val ≤ (p 0).val at veryLow
    dsimp only [a] at *
    omega
  · intro i hi
    have veryLow := (band i).mpr (Or.inr hi)
    have right : (Finset.Ici i).card=(Finset.Iic (p i)).card := by
      apply filter_perm_card p
      intro j
      rw [Finset.mem_Ici,Finset.mem_Iic]
      constructor
      · intro ij
        rcases ij.eq_or_lt with e|e
        · rw [e]
        · exact (low_values_decrease hp.1 e ((band j).mpr (Or.inr (le_trans hi e.le)))).le
      · intro lo
        by_contra! ji
        exact lo.not_gt (low_values_decrease hp.1 ji veryLow)
    rw [Fin.card_Ici,Fin.card_Iic] at right
    have := i.isLt
    omega

#print axioms high_first_bands
/-! Explicit permutations and their squares in the high-first range. -/

private def bandValue (t m : ℕ) (s : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if i<t then t+m-1-i else if h : i-t<m then t+m+(s ⟨i-t,h⟩).val else t+m+m-1-i

private def bandBack (t m : ℕ) (s : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if i<m then t+m+m-1-i else if i<t+m then t+m-1-i else
    if h : i-(t+m)<m then t+(s.symm ⟨i-(t+m),h⟩).val else 0

def bandPerm (t m : ℕ) (s : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (t+m+m)) where
  toFun i := ⟨bandValue t m s i.val,by have := i.isLt; unfold bandValue;split_ifs <;> omega⟩
  invFun i := ⟨bandBack t m s i.val,by have := i.isLt; unfold bandBack;split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change bandBack t m s (bandValue t m s i.val)=i.val
    have := i.isLt
    unfold bandBack bandValue
    split_ifs <;> first | omega | (simp_all; omega)
  right_inv i := by
    apply Fin.ext
    change bandValue t m s (bandBack t m s i.val)=i.val
    have := i.isLt
    unfold bandBack bandValue
    split_ifs <;> first | omega | (simp_all; omega)

private theorem bandPerm_low (t m : ℕ) (s : Equiv.Perm (Fin m)) (i : Fin (t+m+m)) (h : i.val<t) :
    ((bandPerm t m s) i).val=t+m-1-i.val := by simp [bandPerm,bandValue,h]

private theorem bandPerm_middle (t m : ℕ) (s : Equiv.Perm (Fin m)) (i : Fin (t+m+m))
    (h0 : t ≤ i.val) (h1 : i.val<t+m) :
    ((bandPerm t m s) i).val=t+m+(s ⟨i.val-t,by omega⟩).val := by
  simp [bandPerm,bandValue,not_lt.mpr h0,show i.val-t<m by omega]

private theorem bandPerm_high (t m : ℕ) (s : Equiv.Perm (Fin m)) (i : Fin (t+m+m))
    (h : t+m ≤ i.val) : ((bandPerm t m s) i).val=t+m+m-1-i.val := by
  simp [bandPerm,bandValue,show ¬ i.val<t by omega,show ¬ i.val-t<m by omega]

private theorem band_square_first {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t)
    (i : Fin (t+m+m)) (h : i.val<m) :
    ((bandPerm t m s) ((bandPerm t m s) i)).val=t+m+(s ⟨m-1-i.val,by omega⟩).val := by
  have v := bandPerm_low t m s i (by omega)
  rw [bandPerm_middle t m s _ (by omega) (by omega)]
  have eq : ((⟨((bandPerm t m s) i).val-t,by omega⟩ : Fin m)) = ⟨m-1-i.val,by omega⟩ :=
    Fin.ext (show ((bandPerm t m s) i).val-t=m-1-i.val by omega)
  rw [eq]

private theorem band_square_second {t m : ℕ} (s : Equiv.Perm (Fin m))
    (i : Fin (t+m+m)) (h : m ≤ i.val) (ht : i.val<t) :
    ((bandPerm t m s) ((bandPerm t m s) i)).val=i.val := by
  have v := bandPerm_low t m s i ht
  rw [bandPerm_low t m s _ (by omega)]
  omega

private theorem band_square_third {t m : ℕ} (s : Equiv.Perm (Fin m))
    (i : Fin (t+m+m)) (h0 : t ≤ i.val) (h1 : i.val<t+m) :
    ((bandPerm t m s) ((bandPerm t m s) i)).val=m-1-(s ⟨i.val-t,by omega⟩).val := by
  have v := bandPerm_middle t m s i h0 h1
  rw [bandPerm_high t m s _ (by omega)]
  omega

private theorem band_square_last {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t)
    (i : Fin (t+m+m)) (h : t+m ≤ i.val) :
    ((bandPerm t m s) ((bandPerm t m s) i)).val=i.val-m := by
  have v := bandPerm_high t m s i h
  have := i.isLt
  rw [bandPerm_low t m s _ (by omega)]
  omega

/-- The middle label permutation must avoid both 312 and 231. -/
def Layered {m : ℕ} (s : Equiv.Perm (Fin m)) :=
  Avoids312 s ∧ ∀ i j k, i<j → j<k → ¬ (s k < s i ∧ s i < s j)
private theorem band_cases {t m : ℕ} (s : Equiv.Perm (Fin m)) (i : Fin (t+m+m)) :
    (i.val<t ∧ ((bandPerm t m s) i).val=t+m-1-i.val) ∨
    (∃ u : Fin m, i.val=t+u.val ∧ ((bandPerm t m s) i).val=t+m+(s u).val) ∨
    (t+m ≤ i.val ∧ ((bandPerm t m s) i).val=t+m+m-1-i.val) := by
  by_cases h : i.val<t
  · exact Or.inl ⟨h,bandPerm_low _ _ _ _ h⟩
  by_cases k : i.val<t+m
  · exact Or.inr (Or.inl ⟨⟨i.val-t,by omega⟩,by change i.val=t+(i.val-t);omega,
      bandPerm_middle _ _ _ _ (by omega) k⟩)
  exact Or.inr (Or.inr ⟨by omega,bandPerm_high _ _ _ _ (by omega)⟩)

private theorem square_cases {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t)
    (i : Fin (t+m+m)) :
    (∃ u : Fin m, i.val+u.val+1=m ∧ ((bandPerm t m s) ((bandPerm t m s) i)).val=t+m+(s u).val) ∨
    (m ≤ i.val ∧ i.val<t ∧ ((bandPerm t m s) ((bandPerm t m s) i)).val=i.val) ∨
    (∃ u : Fin m, i.val=t+u.val ∧ ((bandPerm t m s) ((bandPerm t m s) i)).val=m-1-(s u).val) ∨
    (t+m ≤ i.val ∧ ((bandPerm t m s) ((bandPerm t m s) i)).val=i.val-m) := by
  by_cases h : i.val<m
  · exact Or.inl ⟨⟨m-1-i.val,by omega⟩,by change i.val+(m-1-i.val)+1=m;omega,
      band_square_first s mt i h⟩
  by_cases k : i.val<t
  · exact Or.inr (Or.inl ⟨by omega,k,band_square_second _ _ (by omega) k⟩)
  by_cases e : i.val<t+m
  · exact Or.inr (Or.inr (Or.inl ⟨⟨i.val-t,by omega⟩,by change i.val=t+(i.val-t);omega,
      band_square_third _ _ (by omega) e⟩))
  exact Or.inr (Or.inr (Or.inr ⟨by omega,band_square_last _ mt _ (by omega)⟩))

set_option maxHeartbeats 1500000 in
theorem band_good_of_layered {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t) (hs : Layered s) :
    Good (bandPerm t m s) := by
  constructor
  · intro i j k h1 h2 bad
    change ((bandPerm t m s) j).val<((bandPerm t m s) k).val ∧
      ((bandPerm t m s) k).val<((bandPerm t m s) i).val at bad
    change i.val<j.val at h1
    change j.val<k.val at h2
    have := i.isLt; have := j.isLt; have := k.isLt
    rcases band_cases s i with ⟨_,_⟩|⟨u,_,_⟩|⟨_,_⟩ <;>
      rcases band_cases s j with ⟨_,_⟩|⟨v,_,_⟩|⟨_,_⟩ <;>
      rcases band_cases s k with ⟨_,_⟩|⟨w,_,_⟩|⟨_,_⟩ <;>
      first | omega | exact hs.1 u v w (by omega) (by omega) ⟨by omega,by omega⟩
  · intro i j k h1 h2 bad
    let p := bandPerm t m s
    change (p (p i)).val<(p (p k)).val ∧ (p (p k)).val<(p (p j)).val at bad
    dsimp only [p] at bad
    change i.val<j.val at h1
    change j.val<k.val at h2
    have := i.isLt; have := j.isLt; have := k.isLt
    rcases square_cases s mt i with ⟨u,_,_⟩|⟨_,_,_⟩|⟨u,_,_⟩|⟨_,_⟩ <;>
      rcases square_cases s mt j with ⟨v,_,_⟩|⟨_,_,_⟩|⟨v,_,_⟩|⟨_,_⟩ <;>
      rcases square_cases s mt k with ⟨w,_,_⟩|⟨_,_,_⟩|⟨w,_,_⟩|⟨_,_⟩ <;>
      first | omega | exact hs.1 u v w (by omega) (by omega) ⟨by omega,by omega⟩
            | exact hs.2 w v u (by omega) (by omega) ⟨by omega,by omega⟩

private def midIndex (t : ℕ) {m : ℕ} (i : Fin m) : Fin (t+m+m) := ⟨t+i.val,by omega⟩
private def revIndex (t : ℕ) {m : ℕ} (i : Fin m) : Fin (t+m+m) := ⟨m-1-i.val,by omega⟩

private theorem image_mid {t m : ℕ} (s : Equiv.Perm (Fin m)) (i : Fin m) :
    ((bandPerm t m s) (midIndex t i)).val=t+m+(s i).val := by
  rw [bandPerm_middle t m s _ (by change t ≤ t+i.val;omega) (by change t+i.val<t+m;omega)]
  have eq : ((⟨(midIndex t i).val-t,by change t+i.val-t<m;omega⟩ : Fin m))=i :=
    Fin.ext (show t+i.val-t=i.val by omega)
  rw [eq]

private theorem square_rev {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t) (i : Fin m) :
    ((bandPerm t m s) ((bandPerm t m s) (revIndex t i))).val=t+m+(s i).val := by
  rw [band_square_first s mt _ (by change m-1-i.val<m;omega)]
  have eq : ((⟨m-1-(revIndex t i).val,by change m-1-(m-1-i.val)<m;omega⟩ : Fin m))=i :=
    Fin.ext (show m-1-(m-1-i.val)=i.val by omega)
  rw [eq]

theorem band_good_iff {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t) :
    Good (bandPerm t m s) ↔ Layered s := by
  refine ⟨?_,band_good_of_layered s mt⟩
  intro hp
  constructor
  · intro i j k ij jk bad
    apply hp.1 (midIndex t i) (midIndex t j) (midIndex t k)
      (show t+i.val<t+j.val by omega) (show t+j.val<t+k.val by omega)
    change ((bandPerm t m s) _).val<_ ∧ ((bandPerm t m s) _).val<_
    simp only [image_mid]
    omega
  · intro i j k ij jk bad
    apply hp.2 (revIndex t k) (revIndex t j) (revIndex t i)
      (show m-1-k.val<m-1-j.val by omega) (show m-1-j.val<m-1-i.val by omega)
    change ((bandPerm t m s) ((bandPerm t m s) _)).val<_ ∧ ((bandPerm t m s) ((bandPerm t m s) _)).val<_
    simp only [square_rev s mt]
    omega

#print axioms band_good_iff
private theorem layered_directSum_iff {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Layered (directSum p q) ↔ Layered p ∧ Layered q := by
  unfold Layered
  rw [avoid312_sum]
  simp only [Fin.forall_fin_add,directSum_left,directSum_right,castAdd_lt,
    Fin.natAdd_lt_natAdd_iff,left_lt_right,not_lt_of_ge (le_of_lt (left_lt_right _ _))]
  aesop

private theorem layered_last_zero {m : ℕ} (p : Equiv.Perm (Fin (m+1)))
    (hp : Layered p) (hl : p (Fin.last m)=0) : p=Fin.revPerm := by
  have anti : StrictAnti p := by
    intro i j ij
    by_contra! nlt
    have inc := nlt.lt_of_ne fun h => ij.ne (p.injective h)
    have jn : j≠Fin.last m := by
      intro en
      rw [en,hl] at inc
      exact (Fin.zero_le _).not_gt inc
    have nz : 0<p i := (Fin.zero_le _).lt_of_ne (fun e =>
      (ij.trans ((Fin.le_last _).lt_of_ne jn)).ne (p.injective (e.symm.trans hl.symm)))
    exact hp.2 i j (Fin.last m) ij ((Fin.le_last _).lt_of_ne jn) ⟨hl ▸ nz,inc⟩
  have idr := (Fin.rev_strictAnti.comp anti).eq_id
  exact Equiv.ext fun i => Fin.rev_inj.mp (by
    simpa only [Fin.rev_rev,Function.comp_apply,id_eq,Fin.revPerm_apply] using congrFun idr i)

private theorem layered_step (N m t : ℕ) (len : N=m+1+t) (p : Equiv.Perm (Fin N)) (hp : Layered p)
    (j : Fin N) (jm : j.val=m) (jz : (p j).val=0)
    (ih : ∀ q : Equiv.Perm (Fin t), Layered q → Tail q) : Tail p := by
  subst N
  let : NeZero (m+1+t) := ⟨by omega⟩
  have cut := minimum_is_cut hp.1 (show p j=0 from Fin.ext jz)
  have hcut (u : Fin (m+1+t)) : (p u).val<m+1 ↔ u.val<m+1 := by
    have order := cut u
    change (p u).val ≤ j.val ↔ u.val ≤ j.val at order
    omega
  obtain ⟨⟨u,v⟩,join,_⟩ := split_at_boundary p hcut
  change directSum u v=p at join
  rw [←join] at hp ⊢
  obtain ⟨uh,vh⟩ := (layered_directSum_iff u v).mp hp
  have je : j=(Fin.last m).castAdd t := Fin.ext jm
  rw [je,←join,directSum_left] at jz
  have ur := layered_last_zero u uh (Fin.ext jz)
  apply (tail_directSum_iff u v).mpr
  exact ⟨⟨uh.1,fun i => by rw [ur];exact Fin.rev_rev i⟩,ih v vh⟩

theorem layered_iff_involution {N : ℕ} (p : Equiv.Perm (Fin N)) : Layered p ↔ Tail p := by
  constructor
  · intro h
    induction N using Nat.strong_induction_on with
    | h N ih =>
      cases N with
      | zero => exact ⟨h.1,fun i => Fin.elim0 i⟩
      | succ n =>
        let j := p.symm 0
        apply layered_step _ j.val (n-j.val) (by have := j.isLt;omega) p h j rfl
          (show (p (p.symm 0)).val=0 by simp)
        exact ih _ (by omega)
  · rintro ⟨h,inv⟩
    refine ⟨h,?_⟩
    intro i j k ij jk bad
    apply h (p k) (p i) (p j) bad.1 bad.2
    simpa only [inv] using And.intro ij jk

private def firstIndex {N : ℕ} (h : 0<N) : Fin N := ⟨0,h⟩
private def lastIndex {N : ℕ} (h : 0<N) : Fin N := ⟨N-1,by omega⟩

/-- Actual high-first components at a fixed first entry and deck size. The
first and last labels are zero-based in the two value equations. -/
def Corridor (t m : ℕ) (ht : 0<t) := {p : Equiv.Perm (Fin (t+m+m)) //
  Good p ∧ (p (firstIndex (by omega))).val=t+m-1 ∧ (p (lastIndex (by omega))).val=0}

private theorem band_observations (N t m : ℕ) (ht : 0<t) (mt : m≤t) (len : N=t+m+m)
    (p : Equiv.Perm (Fin N)) (hp : Good p) (hf : (p (firstIndex (by omega))).val=t+m-1)
    (hl : (p (lastIndex (by omega))).val=0) :
    (∀ i : Fin N, (p i).val<t+m ↔ i.val<t ∨ t+m ≤ i.val) ∧
    (∀ i : Fin N, i.val<t → (p i).val=t+m-1-i.val) ∧
    (∀ i : Fin N, t+m ≤ i.val → (p i).val=t+m+m-1-i.val) := by
  cases N with
  | zero => omega
  | succ n =>
    change (p 0).val=t+m-1 at hf
    have ending : p (Fin.last n)=0 := Fin.ext hl
    have mval : n-(p 0).val=m := by omega
    have aval : (p 0).val+1=t+m := by omega
    obtain ⟨low,first,last⟩ := high_first_bands hp ending (by omega)
    refine ⟨fun i => ?_,fun i h => ?_,fun i h => ?_⟩
    · have eq := low i
      change ((p i).val ≤ (p 0).val) ↔ _ at eq
      omega
    · have q := first i (by omega)
      omega
    · have q := last i (by omega)
      omega

private noncomputable def intoCorridor {m t : ℕ} (ht : 0<t) (mt : m≤t) (s : TailDeck m) :
    Corridor t m ht := by
  let p := bandPerm t m s.val
  have good := band_good_of_layered s.val mt ((layered_iff_involution _).mpr s.property)
  refine ⟨p,good,?_,?_⟩
  · simpa only [firstIndex,Nat.sub_zero] using bandPerm_low t m s.val (firstIndex (by omega)) ht
  · by_cases no : m=0
    · subst m
      rw [show (p (lastIndex _)).val=t+0-1-(lastIndex (N:=t+0+0) (by omega)).val from
        bandPerm_low _ _ _ _ (by change t+0+0-1<t;omega)]
      change t+0-1-(t+0+0-1)=0
      omega
    · exact (bandPerm_high _ _ _ _ (show t+m ≤ t+m+m-1 by omega)).trans (Nat.sub_self _)

theorem intoCorridor_bijective {m t : ℕ} (ht : 0<t) (mt : m≤t) :
    Function.Bijective (intoCorridor ht mt : TailDeck m → Corridor t m ht) := by
  constructor
  · intro s r eq
    have eqp : bandPerm t m s.val=bandPerm t m r.val :=
      congrArg (fun p : Corridor t m ht => p.val) eq
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have j := congrArg (fun p : Equiv.Perm (Fin (t+m+m)) => (p (midIndex t i)).val) eqp
    simp only [image_mid] at j
    exact Fin.ext (Nat.add_left_cancel j)
  · rintro ⟨p,hp,head,ending⟩
    obtain ⟨bands,first,last⟩ := band_observations _ t m ht mt rfl p hp head ending
    let f (u : Fin m) : Fin m := ⟨(p (midIndex t u)).val-(t+m),by
      have := (p (midIndex t u)).isLt;have := u.isLt;omega⟩
    have ge (i : Fin m) : t+m ≤ (p (midIndex t i)).val := by
      by_contra! lt
      have cut := (bands (midIndex t i)).mp lt
      change t+i.val<t ∨ t+m ≤ t+i.val at cut
      omega
    have inj : Function.Injective f := by
      intro i j e
      have ei := congrArg Fin.val e
      change (p (midIndex t i)).val-(t+m)=(p (midIndex t j)).val-(t+m) at ei
      have a := ge i;have b := ge j
      have eq : midIndex t i=midIndex t j := p.injective (Fin.ext (by omega))
      have ij := congrArg Fin.val eq
      change t+i.val=t+j.val at ij
      exact Fin.ext (by omega)
    let s := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    have eqp : bandPerm t m s=p := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      by_cases hi : i.val<t
      · rw [bandPerm_low _ _ _ _ hi,first i hi]
      by_cases hg : i.val<t+m
      · let u : Fin m := ⟨i.val-t,by omega⟩
        have eqi : midIndex t u=i := Fin.ext (show t+(i.val-t)=i.val by omega)
        rw [←eqi,image_mid]
        change t+m+((p (midIndex t u)).val-(t+m))=(p (midIndex t u)).val
        have := ge u
        omega
      · rw [bandPerm_high _ _ _ _ (by omega),last i (by omega)]
    have sgood := (band_good_iff s mt).mp (eqp ▸ hp)
    exact ⟨⟨s,(layered_iff_involution _).mp sgood⟩,Subtype.ext eqp⟩

theorem corridor_count (t m : ℕ) (ht : 0<t) (mt : m≤t) :
    Nat.card (Corridor t m ht)=2^(m-1) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (intoCorridor_bijective ht mt)).symm]
  cases m with
  | zero => simpa using tail_empty
  | succ k => simpa using tail_count k

#print axioms corridor_count
/-- Fix the first card, in the usual one-based notation, and require the
last card to be one. The two positions exist exactly on a nonempty deck. -/
def FirstClass (N a : ℕ) := {p : Equiv.Perm (Fin N) // Good p ∧ ∃ pos : 0<N,
  (p (lastIndex pos)).val=0 ∧ (p (firstIndex pos)).val+1=a}

private theorem firstClass_eq_corridor {t m : ℕ} (ht : 0<t) :
    FirstClass (t+m+m) (t+m)=Corridor t m ht := by
  unfold FirstClass Corridor
  congr 1
  funext p
  apply propext
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨pos,endp,first⟩
    exact ⟨by omega,endp⟩
  · rintro ⟨first,endp⟩
    exact ⟨by omega,endp,by omega⟩

theorem high_first_count {N a : ℕ} (ha : 0<a) (hn : a≤N) (hi : 2*(N-a)≤a) :
    Nat.card (FirstClass N a)=2^(N-a-1) := by
  let m := N-a
  let t := a-m
  have mt : m≤t := by dsimp [m,t]; omega
  have ht : 0<t := by dsimp [m,t];omega
  have merge : t+m=a := by dsimp [t,m];omega
  have size : t+m+m=N := by dsimp [t,m];omega
  calc
    Nat.card (FirstClass N a)=Nat.card (FirstClass (t+m+m) (t+m)) := by rw [size,merge]
    _=Nat.card (Corridor t m ht) := by rw [firstClass_eq_corridor ht]
    _=_ := corridor_count t m ht mt

/-- Every odd first entry, at every possible deck size, is counted exactly. -/
theorem odd_first_count (b m : ℕ) :
    Nat.card (FirstClass (2*b+1+m) (2*b+1)) =
      if m≤b then 2^(m-1) else 0 := by
  split
  · rename_i pos
    simpa using high_first_count (N:=2*b+1+m) (a:=2*b+1) (by omega) (by omega) (by omega)
  · rename_i neg
    let N := 2*b+1+m
    have empty (N' : ℕ) (len : N'=N) (p : FirstClass N' (2*b+1)) : False := by
      cases N' with
      | zero => obtain ⟨pos,_⟩ := p.property.2;omega
      | succ n =>
        obtain ⟨pos,ending,first⟩ := p.property.2
        change (p.val 0).val+1=2*b+1 at first
        have bound := odd_first_size_bound p.property.1 (show p.val (Fin.last n)=0 from Fin.ext ending)
          (by omega)
        change n+1=2*b+1+m at len
        omega
    let : IsEmpty (FirstClass (2*b+1+m) (2*b+1)) := ⟨empty _ rfl⟩
    exact Nat.card_of_isEmpty

#print axioms high_first_count
#print axioms odd_first_count
private theorem prefix_small_rank {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (hp : Avoids312 p)
    (t : ℕ) (sm : ∀ i : Fin (n+1), i.val<t → p i ≤ p 0) (i : Fin (n+1)) (hi : i.val<t) :
    (p i).val=(p 0).val-i.val := by
  have lo := sm i hi
  have card := filter_perm_card p (Finset.Iio i) (Finset.Ioc (p i) (p 0)) (by
    intro j
    rw [Finset.mem_Iio,Finset.mem_Ioc]
    constructor
    · intro ji
      exact ⟨low_values_decrease hp ji lo,sm j (lt_trans ji hi)⟩
    · rintro ⟨lt,low⟩
      by_contra! ij
      rcases ij.eq_or_lt with e|e
      · subst j;exact lt.false
      · exact lt.asymm (low_values_decrease hp e low))
  rw [Fin.card_Iio,Fin.card_Ioc] at card
  change (p i).val ≤ (p 0).val at lo
  omega

/-- Above the high-first range the first letter is necessarily even. The
first half of the low labels are consecutive at the left. The remaining
low positions are all after the first 2b sites and in the final 2b sites. -/
theorem long_first_geometry {n : ℕ} {p : Equiv.Perm (Fin (n+1))} (hp : Good p)
    (ending : p (Fin.last n)=0) (long : (p 0).val+1 < 2*(n-(p 0).val)) :
    ∃ b : ℕ, 0<b ∧ (p 0).val+1=2*b ∧
      (∀ i : Fin (n+1), i.val<b → (p i).val=2*b-1-i.val) ∧
      (∀ i : Fin (n+1), b ≤ i.val → p i ≤ p 0 → 2*b ≤ i.val ∧ n-(p 0).val ≤ i.val) ∧
      (∀ i : Fin (n+1), p i ≤ p 0 → (b ≤ i.val ↔ (p i).val<b)) := by
  classical
  let b := (smallHead p).card
  obtain ⟨overlap,front⟩ := first_entry_overlap hp ending
  change (p 0).val+1=b+min b (n-(p 0).val) at overlap
  have aval : (p 0).val+1=2*b := by omega
  have bp : 0<b := by omega
  have sm (i : Fin (n+1)) (v : i.val<b) : p i ≤ p 0 := ((front i).mpr v).2
  have head (i : Fin (n+1)) (v : i.val<b) : (p i).val=2*b-1-i.val := by
    have got := prefix_small_rank p hp.1 b sm i v
    omega
  refine ⟨b,bp,aval,head,?_,?_⟩
  · intro i hi lo
    have high : p 0 < i := lt_of_not_ge fun ne => hi.not_gt ((front i).mp ⟨ne,lo⟩)
    have up := crossing_preimage hp.1 (lo.trans_lt high)
    have tail := (square_low_suffix hp ending (p.symm i)).mp (by simpa using lo)
    exact ⟨by change (p 0).val < i.val at high;omega,tail.trans up.le⟩
  · intro i lo
    constructor
    · intro ib
      by_contra! fl
      let j : Fin (n+1) := ⟨2*b-1-(p i).val,by
        have := (p 0).isLt;change (p i).val ≤ (p 0).val at lo;omega⟩
      have jb : j.val<b := by dsimp [j];omega
      have val := head j jb
      have ij : i=j := p.injective (Fin.ext (by
        change (p j).val=2*b-1-(2*b-1-(p i).val) at val
        change (p i).val ≤ (p 0).val at lo
        omega))
      exact ib.not_gt (ij ▸ jb)
    · intro value
      by_contra! small
      have := head i small
      omega

private theorem upper_set {N : ℕ} (S : Finset (Fin N))
    (up : ∀ ⦃x y : Fin N⦄, x ≤ y → x ∈ S → y ∈ S) (i : Fin N) :
    i ∈ S ↔ N-S.card ≤ i.val := by
  classical
  let T := Finset.univ \ S
  have lm ⦃x y : Fin N⦄ (h : x≤y) (hy : y ∈ T) : x ∈ T := by
    simp only [T,Finset.mem_sdiff,Finset.mem_univ,true_and] at *
    exact fun hx => hy (up h hx)
  have test := initial_set T lm i
  have cr : T.card=N-S.card := by simp [T,Finset.card_sdiff_of_subset]
  rw [cr] at test
  simp only [T,Finset.mem_sdiff,Finset.mem_univ,true_and] at test
  exact ⟨fun a => le_of_not_gt (fun b => (test.mpr b) a),
    fun a => by_contra fun b => a.not_gt (test.mp b)⟩

/-- For a low entry, the entries to its right that exceed it are exactly
the largest r labels of the deck, where r is their number. -/
theorem maximum_tail_after_low {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (hp : Avoids312 p)
    (i : Fin (n+1)) (low : p i ≤ p 0) :
    ∃ r : ℕ, i.val+(p i).val+r=n ∧
      ∀ j : Fin (n+1), (i<j ∧ p i<p j) ↔ n+1-r ≤ (p j).val := by
  classical
  let S := Finset.univ.filter fun y : Fin (n+1) => i<p.symm y ∧ p i<y
  have mem (y : Fin (n+1)) : y ∈ S ↔ i<p.symm y ∧ p i<y := by simp [S]
  have up ⦃x y : Fin (n+1)⦄ (xy : x≤y) (hx : x ∈ S) : y ∈ S := by
    obtain ⟨early,above⟩ := (mem x).mp hx
    apply (mem y).mpr
    refine ⟨?_,above.trans_le xy⟩
    rcases xy.eq_or_lt with e|e
    · rwa [←e]
    by_contra! pos
    have lt : p.symm y < i := pos.lt_of_ne (fun eq => by
      have im := congrArg p eq
      simp only [p.apply_symm_apply] at im
      exact (above.trans e).ne im.symm)
    exact hp (p.symm y) i (p.symm x) lt early (by simpa using And.intro above e)
  have threshold (j : Fin (n+1)) : (i<j ∧ p i<p j) ↔ n+1-S.card ≤ (p j).val := by
    have eq := (mem (p j)).symm.trans (upper_set S up (p j))
    simpa only [p.symm_apply_apply] using eq
  refine ⟨S.card,?_,threshold⟩
  let A := Finset.Iio (p i)
  have eq : (Finset.Ioi i).image p=A∪S := by
    ext y
    rw [Finset.mem_image,Finset.mem_union,mem]
    constructor
    · rintro ⟨j,hj,rfl⟩
      by_cases h : p j < p i
      · exact Or.inl (Finset.mem_Iio.mpr h)
      · exact Or.inr ⟨by simpa using (Finset.mem_Ioi.mp hj),
          (le_of_not_gt h).lt_of_ne (fun e => (Finset.mem_Ioi.mp hj).ne (p.injective e))⟩
    · rintro (h|h)
      · have val : p (p.symm y)<p i := by simpa using (Finset.mem_Iio.mp h)
        have ij : i<p.symm y := by
          by_contra! ji
          rcases ji.eq_or_lt with e|e
          · rw [e] at val;exact val.false
          · exact val.asymm (low_values_decrease hp e low)
        exact ⟨_,Finset.mem_Ioi.mpr ij,p.apply_symm_apply _⟩
      · exact ⟨_,Finset.mem_Ioi.mpr h.1,p.apply_symm_apply _⟩
  have dj : Disjoint A S := Finset.disjoint_left.mpr fun _ h k =>
    (Finset.mem_Iio.mp h).asymm ((mem _).mp k).2
  have cr := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ p.injective,Fin.card_Ioi,Finset.card_union_of_disjoint dj] at cr
  change n+1-1-i.val=(Finset.Iio (p i)).card+S.card at cr
  rw [Fin.card_Iio] at cr
  have := i.isLt
  omega

#print axioms long_first_geometry
#print axioms maximum_tail_after_low
/-- In a long component all entries above the first of its remaining b low
cards are either old high labels before that card, or the r new global maxima
after it. The final r positions hold low entries and r<b. -/
theorem shortened_end_geometry {n : ℕ} {p : Equiv.Perm (Fin (n+1))} (hp : Good p)
    (ending : p (Fin.last n)=0) (long : (p 0).val+1 < 2*(n-(p 0).val)) :
    ∃ (b r : ℕ) (i : Fin (n+1)), 0<b ∧ (p 0).val+1=2*b ∧
      (p i).val=b-1 ∧ 2*b ≤ i.val ∧ i.val+b+r=n+1 ∧ r<b ∧
      (∀ j : Fin (n+1), (i<j ∧ b ≤ (p j).val) ↔ i.val+b ≤ (p j).val) ∧
      (∀ k : Fin (n+1), i.val+b ≤ k.val → (p k).val<b) ∧
      (∀ j : Fin (n+1), (p j).val<b → i≤j) := by
  classical
  obtain ⟨b,bp,first,head,positions,lowRanks⟩ := long_first_geometry hp ending long
  let v : Fin (n+1) := ⟨b-1,by have := (p 0).isLt;omega⟩
  let i := p.symm v
  have iv : (p i).val=b-1 := congrArg Fin.val (p.apply_symm_apply v)
  have il : p i ≤ p 0 := by change (p i).val ≤ (p 0).val;omega
  have ib := (lowRanks i il).mpr (show (p i).val<b by omega)
  obtain ⟨iw,it⟩ := positions i ib il
  obtain ⟨r,count,test⟩ := maximum_tail_after_low p hp.1 i il
  have dim : i.val+b+r=n+1 := by omega
  have marks (j : Fin (n+1)) : (i<j ∧ b ≤ (p j).val) ↔ i.val+b ≤ (p j).val := by
    have orig := test j
    change (i.val<j.val ∧ (p i).val<(p j).val) ↔ _ at orig
    change (i.val<j.val ∧ _) ↔ _
    omega
  have last (k : Fin (n+1)) (km : i.val+b ≤ k.val) : (p k).val<b := by
    obtain ⟨ij,_⟩ := (marks (p.symm k)).mpr (by simpa using km)
    have low : p k ≤ p 0 := by
      have q := (square_low_suffix hp ending (p.symm k)).mpr (it.trans ij.le)
      simpa only [p.apply_symm_apply] using q
    exact (lowRanks k low).mp (by omega)
  have small : r<b := by
    by_cases ex : r=0
    · omega
    let k : Fin (n+1) := ⟨i.val+b,by omega⟩
    have sub : (Finset.Ici k).image p ⊆ Finset.Iio (p i) := by
      intro z hz
      obtain ⟨j,ge,rfl⟩ := Finset.mem_image.mp hz
      have cut : k ≤ j := Finset.mem_Ici.mp ge
      change i.val+b ≤ j.val at cut
      have val := last j cut
      have low : p j ≤ p 0 := by change (p j).val ≤ (p 0).val;omega
      exact Finset.mem_Iio.mpr (low_values_decrease hp.1 (show i.val<j.val by omega) low)
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ p.injective,Fin.card_Ici,Fin.card_Iio] at card
    change n+1-(i.val+b) ≤ (p i).val at card
    omega
  refine ⟨b,r,i,bp,first,iv,iw,dim,small,marks,last,?_⟩
  intro j vj
  by_contra! early
  have below := low_values_decrease hp.1 early il
  change (p i).val<(p j).val at below
  omega

/-- The b entries immediately before the shorter ending are precisely the
next b larger labels. They induce the terminal order used by the ending
insertion. This remains true when the deleted maximum set is empty. -/
theorem terminal_order_block {n b r : ℕ} {p : Equiv.Perm (Fin (n+1))} (hp : Good p)
    (ending : p (Fin.last n)=0) (long : (p 0).val+1 < 2*(n-(p 0).val))
    (i : Fin (n+1)) (_bp : 0<b) (first : (p 0).val+1=2*b)
    (iv : (p i).val=b-1) (iw : 2*b ≤ i.val) (dim : i.val+b+r=n+1) (small : r<b)
    (marks : ∀ j : Fin (n+1), (i<j ∧ b ≤ (p j).val) ↔ i.val+b ≤ (p j).val)
    (early : ∀ j : Fin (n+1), (p j).val<b → i≤j) :
    ∀ j : Fin (n+1), i.val ≤ (p j).val ∧ (p j).val< i.val+b ↔ i.val-b ≤ j.val ∧ j< i := by
  classical
  let S := Finset.univ.filter (fun x : Fin (n+1) => x< i ∧ p x< i)
  have mem (x : Fin (n+1)) : x∈S ↔ x< i ∧ p x< i := by simp [S]
  let bi : Fin (n+1) := ⟨b,by omega⟩
  have cr : S.card=i.val-b := by
    rw [filter_perm_card p S (Finset.Ico bi i) ?_,Fin.card_Ico]
    intro x
    rw [mem,Finset.mem_Ico]
    change (x.val< i.val ∧ (p x).val< i.val) ↔ b ≤ (p x).val ∧ (p x).val< i.val
    constructor
    · rintro ⟨before,less⟩
      exact ⟨le_of_not_gt (fun low => (early x low).not_gt before),less⟩
    · rintro ⟨big,less⟩
      have no := (marks x).not.mpr (show ¬ i.val+b ≤ (p x).val by omega)
      have ne : x≠i := by rintro rfl;omega
      exact ⟨lt_of_not_ge (fun ge => no ⟨ge.lt_of_ne (fun e => ne (Fin.ext e.symm)),big⟩),less⟩
  let v := p.symm i
  have earlierPos : v< i := by
    have val : (p v).val=i.val := congrArg Fin.val (p.apply_symm_apply i)
    have no := (marks v).not.mpr (show ¬ i.val+b ≤ (p v).val by omega)
    have noeq : v≠i := by rintro e;rw [e] at val;omega
    exact lt_of_not_ge (fun ge => no ⟨ge.lt_of_ne noeq.symm,by omega⟩)
  have threshold := (square_low_suffix hp ending v).mp (show p (p v) ≤ p 0 by
    rw [show p v=i from p.apply_symm_apply _]; change (p i).val ≤ (p 0).val;omega)
  have lowpos_before (k : Fin (n+1)) (ki : k< i) (pk : p k< i) : k<v := by
    by_contra! before
    have sq : p (p k) ≤ p 0 := (square_low_suffix hp ending k).mpr (threshold.trans before)
    have no : ¬ (p k).val<b := fun yes => ki.not_ge (early k yes)
    obtain ⟨k0,_,kid,_,_,lo⟩ := long_first_geometry hp ending long
    have kk : k0=b := by omega
    have vlow := (lo (p k) sq).mp (show k0 ≤ (p k).val by omega)
    exact pk.not_ge (early _ (by simpa [kk] using vlow))
  have lower ⦃x y : Fin (n+1)⦄ (xy : x≤y) (hy : y∈S) : x∈S := by
    obtain ⟨yi,py⟩ := (mem y).mp hy
    apply (mem x).mpr
    refine ⟨xy.trans_lt yi,?_⟩
    by_contra! bad
    have yy := lowpos_before y yi py
    have xv : x<v := xy.trans_lt yy
    have ne : p x≠i := fun e => xv.ne (p.injective (e.trans (p.apply_symm_apply _).symm))
    have greater := bad.lt_of_ne ne.symm
    have xx := xy.lt_of_ne (fun eq => by subst x;exact py.not_ge bad)
    exact hp.1 x y v xx yy (by simpa [v] using And.intro py greater)
  intro j
  have order := (mem j).symm.trans (initial_set S lower j)
  rw [cr] at order
  have no := marks j
  change (j.val< i.val ∧ (p j).val< i.val) ↔ j.val< i.val-b at order
  change (i.val<j.val ∧ _) ↔ _ at no
  have eq : i.val=j.val → (p j).val=b-1 := fun e => by rw [←(Fin.ext e)];exact iv
  change _ ↔ _ ∧ j.val< i.val
  omega

#print axioms shortened_end_geometry
#print axioms terminal_order_block
/-- The data recovered before re-inserting the r largest labels. All fields
are forced for the long component by its first card and its low-card positions. -/
structure Ending {n : ℕ} (p : Equiv.Perm (Fin (n+1))) where
  b : ℕ
  r : ℕ
  cut : Fin (n+1)
  positive : 0 < b
  first : (p 0).val+1=2*b
  cutValue : (p cut).val=b-1
  cutLarge : 2*b ≤ cut.val
  size_eq : cut.val+b+r=n+1
  short : r<b
  marks : ∀ j : Fin (n+1), (cut<j ∧ b ≤ (p j).val) ↔ cut.val+b ≤ (p j).val
  finalLow : ∀ j : Fin (n+1), cut.val+b ≤ j.val → (p j).val<b
  beforeLow : ∀ j : Fin (n+1), (p j).val<b → cut≤j
  block : ∀ j : Fin (n+1), cut.val ≤ (p j).val ∧ (p j).val<cut.val+b ↔
    cut.val-b ≤ j.val ∧ j<cut

theorem has_ending {n : ℕ} {p : Equiv.Perm (Fin (n+1))} (hp : Good p)
    (ending : p (Fin.last n)=0) (long : (p 0).val+1 < 2*(n-(p 0).val)) : Nonempty (Ending p) := by
  obtain ⟨b,r,i,bp,first,iv,iw,dim,short,marks,last,early⟩ := shortened_end_geometry hp ending long
  exact ⟨⟨b,r,i,bp,first,iv,iw,dim,short,marks,last,early,
    terminal_order_block hp ending long i bp first iv iw dim short marks early⟩⟩

namespace Ending
variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))}

def slot (a : Ending p) (k : Fin a.b) : Fin (n+1) :=
  ⟨a.cut.val-a.b+k.val,by have := a.size_eq; have := a.cutLarge;have := k.isLt;omega⟩

private theorem slot_mem (a : Ending p) (k : Fin a.b) :
    a.cut.val ≤ (p (a.slot k)).val ∧ (p (a.slot k)).val<a.cut.val+a.b := by
  apply (a.block _).mpr
  change _ ≤ a.cut.val-a.b+k.val ∧ a.cut.val-a.b+k.val<a.cut.val
  have := a.cutLarge
  omega

/-- The terminal b labels in the retained prefix, standardized to Fin b. -/
noncomputable def order (a : Ending p) : Equiv.Perm (Fin a.b) := by
  let f (k : Fin a.b) : Fin a.b := ⟨(p (a.slot k)).val-a.cut.val,by have := a.slot_mem k;omega⟩
  have inj : Function.Injective f := by
    intro u v eq
    have vals := congrArg Fin.val eq
    change (p (a.slot u)).val-a.cut.val=(p (a.slot v)).val-a.cut.val at vals
    have := a.slot_mem u; have := a.slot_mem v
    have same : a.slot u=a.slot v := p.injective (Fin.ext (by omega))
    have eqv := congrArg Fin.val same
    change a.cut.val-a.b+u.val=a.cut.val-a.b+v.val at eqv
    exact Fin.ext (by omega)
  exact Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

theorem order_read (a : Ending p) (k : Fin a.b) :
    (p (a.slot k)).val=a.cut.val+(a.order k).val := by
  have := a.slot_mem k
  change (p _).val=a.cut.val+((p _).val-a.cut.val)
  omega

private theorem square_maxima (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0) (j : Fin (n+1)) :
    a.cut.val+a.b ≤ (p (p j)).val ↔ a.cut.val-a.b ≤ j.val ∧ j.val<a.cut.val-a.b+a.r := by
  have large := a.cutLarge;have pos := a.positive;have dim := a.size_eq; have fst := a.first
  have rb := a.short;have cutval := a.cutValue
  have su := square_low_suffix hp hl j
  change (p (p j)).val ≤ (p 0).val ↔ _ at su
  have mm := a.marks (p j)
  change (a.cut.val<(p j).val ∧ _) ↔ _ at mm
  have bl := a.block j
  change (_ ∧ _) ↔ _ ∧ j.val<a.cut.val at bl
  have endLow := a.finalLow (p j)
  have eq : (p j).val=a.cut.val → (p (p j)).val=a.b-1 :=
    fun e => (Fin.ext e : p j=a.cut) ▸ a.cutValue
  omega

def within (a : Ending p) (k : Fin a.r) : Fin a.b := ⟨k.val, k.isLt.trans a.short⟩

/-- The r retained inputs map under the square to the r maxima in increasing
order. This is the actual-value part of the ending insertion formula. -/
theorem square_selected (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0) (k : Fin a.r) :
    (p (p (a.slot (a.within k)))).val=a.cut.val+a.b+k.val := by
  let idx (u : Fin a.r) := a.slot (a.within u)
  have idxv (u : Fin a.r) : (idx u).val=a.cut.val-a.b+u.val := rfl
  have low (u : Fin a.r) : a.cut.val+a.b ≤ (p (p (idx u))).val := by
    apply (a.square_maxima hp hl _).mpr
    rw [idxv];omega
  have zero : (p (p 0)).val < a.cut.val+a.b := by
    have z := (a.square_maxima hp hl 0).not.mpr
    have cut := a.cutLarge;have b := a.positive
    exact lt_of_not_ge (z (by change ¬ (a.cut.val-a.b ≤ 0 ∧ _);omega))
  let f (u : Fin a.r) : Fin a.r := ⟨(p (p (idx u))).val-(a.cut.val+a.b),by
    have := a.size_eq;have := (p (p (idx u))).isLt;have := u.isLt;omega⟩
  have mono : StrictMono f := by
    intro u v uv
    have tij : idx u < idx v := show a.cut.val-a.b+u.val<a.cut.val-a.b+v.val by omega
    have first : 0 < idx u := by change 0<a.cut.val-a.b+u.val;have := a.cutLarge;have := a.positive;omega
    have diff := (p.injective.comp p.injective).ne tij.ne
    have up : p (p (idx u)) < p (p (idx v)) := by
      by_contra! neg
      exact hp.2 0 (idx u) (idx v) first tij
        ⟨show (p (p 0)).val<(p (p (idx v))).val from zero.trans_le (low v),neg.lt_of_ne diff.symm⟩
    have uL := low u;have vL := low v
    change (p (p (idx u))).val-(a.cut.val+a.b)<(p (p (idx v))).val-(a.cut.val+a.b)
    change (p (p (idx u))).val<(p (p (idx v))).val at up
    omega
  have eq := congrArg Fin.val (congrFun mono.eq_id k)
  change (p (p (idx k))).val-(a.cut.val+a.b)=k.val at eq
  have bound := low k
  change (p (p (idx k))).val=a.cut.val+a.b+k.val
  omega

theorem selected_order_nonzero (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0) (k : Fin a.r) :
    0<(a.order (a.within k)).val := by
  have val := a.order_read (a.within k)
  have lim := a.square_selected hp hl k
  have cutv := a.cutValue
  by_contra! hi
  have eq : p (a.slot (a.within k))=a.cut := Fin.ext (by omega)
  rw [eq] at lim
  have := a.positive
  omega

theorem selected_order_avoids231 (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0) :
    ∀ u v w : Fin a.r, u<v → v<w → ¬(a.order (a.within w)<a.order (a.within u) ∧
      a.order (a.within u)<a.order (a.within v)) := by
  intro u v w uv vw bad
  let k (v : Fin a.r) := p (a.slot (a.within v))
  have ix (j : Fin a.r) : (k j).val=a.cut.val+(a.order (a.within j)).val := a.order_read _
  have vx (j : Fin a.r) : (p (k j)).val=a.cut.val+a.b+j.val := a.square_selected hp hl _
  apply hp.1 (k w) (k u) (k v)
  · change (k w).val<(k u).val
    rw [ix,ix]
    exact Nat.add_lt_add_left bad.1 _
  · change (k u).val<(k v).val
    rw [ix,ix]
    exact Nat.add_lt_add_left bad.2 _
  · change (p (k u)).val<(p (k v)).val ∧ (p (k v)).val<(p (k w)).val
    rw [vx,vx,vx]
    omega

end Ending

#print axioms has_ending
#print axioms Ending.square_selected
#print axioms Ending.selected_order_avoids231
private theorem compare_ext {N : ℕ} {p q : Equiv.Perm (Fin N)}
    (h : ∀ i j, p i < p j ↔ q i < q j) : p=q := by
  have mono : StrictMono (fun i => q (p.symm i)) := by
    intro i j ij
    exact (h _ _).mp (by simpa using ij)
  apply Equiv.ext
  intro i
  simpa only [p.symm_apply_apply,id_eq] using (congrFun mono.eq_id (p i)).symm

/-- Once the retained prefix and its ending cut are specified, there is at
most one admissible completion at a specified target length. -/
theorem ending_unique {n : ℕ} {p q : Equiv.Perm (Fin (n+1))}
    (a : Ending p) (b : Ending q) (hp : Good p) (hq : Good q)
    (pe : p (Fin.last n)=0) (qe : q (Fin.last n)=0)
    (cut : a.cut=b.cut) (agree : ∀ j, j<a.cut → p j=q j) : p=q := by
  have positive := a.positive;have long := a.cutLarge
  have z : (0 : Fin (n+1))<a.cut := by change 0<a.cut.val;omega
  have zero := congrArg Fin.val (agree _ z)
  have hb : a.b=b.b := by have := a.first;have := b.first;omega
  have cutv := congrArg Fin.val cut
  have sameR : a.r=b.r := by have := a.size_eq;have := b.size_eq;omega
  have large_eq (j : Fin (n+1)) (large : a.cut.val+a.b ≤ (p j).val) : p j=q j := by
    let k : Fin a.r := ⟨(p j).val-(a.cut.val+a.b),by
      have := a.size_eq;have := (p j).isLt;omega⟩
    let l : Fin b.r := ⟨k.val,by rw [←sameR];exact k.isLt⟩
    let u := a.slot (a.within k)
    let v := b.slot (b.within l)
    have uv : u=v := Fin.ext (show a.cut.val-a.b+k.val=b.cut.val-b.b+k.val by omega)
    have early : u<a.cut := by
      change a.cut.val-a.b+k.val<a.cut.val
      have := a.short;have := k.isLt;omega
    have av := a.square_selected hp pe k
    have bv := b.square_selected hq qe l
    have val : p u=j := p.injective (Fin.ext (by
      change (p (p u)).val=a.cut.val+a.b+((p j).val-(a.cut.val+a.b)) at av
      omega))
    have qv : q v=j := by rw [←uv,←agree _ early,val]
    change (q (q v)).val=b.cut.val+b.b+k.val at bv
    rw [qv] at bv
    apply Fin.ext
    change (q j).val=b.cut.val+b.b+((p j).val-(a.cut.val+a.b)) at bv
    omega
  have keep (j : Fin (n+1)) (h : a.b≤(p j).val) : p j=q j := by
    rcases lt_trichotomy j a.cut with before|same|after
    · exact agree j before
    · subst j;have := a.cutValue;omega
    · exact large_eq j ((a.marks j).mp ⟨after,h⟩)
  have keep' (j : Fin (n+1)) (h : a.b≤(q j).val) : p j=q j := by
    have hit := keep (p.symm (q j)) (by simpa using h)
    have eq : p.symm (q j)=j := q.injective (hit.symm.trans (p.apply_symm_apply _))
    exact (congrArg p eq).symm.trans (p.apply_symm_apply _)
  have small (j : Fin (n+1)) : (p j).val<a.b ↔ (q j).val<a.b := by
    constructor <;> intro small <;> by_contra! high
    · rw [keep' j high] at small;omega
    · rw [←keep j high] at small;omega
  apply compare_ext
  intro i j
  by_cases pi : a.b≤(p i).val
  · have eqi := keep i pi
    by_cases pj : a.b≤(p j).val
    · rw [eqi,keep j pj]
    · have sj := (small j).mp (lt_of_not_ge pj)
      change (p i).val<(p j).val ↔ (q i).val<(q j).val
      rw [←eqi]
      omega
  by_cases pj : a.b≤(p j).val
  · have eqj := keep j pj
    have si := (small i).mp (lt_of_not_ge pi)
    change (p i).val<(p j).val ↔ (q i).val<(q j).val
    rw [←eqj]
    omega
  have si := (small i).mp (lt_of_not_ge pi)
  have sj := (small j).mp (lt_of_not_ge pj)
  have pf := a.first;have qf := b.first
  rcases lt_trichotomy i j with ij|eq|ji
  · have d1 := low_values_decrease hp.1 ij (show (p j).val ≤ (p 0).val by omega)
    have d2 := low_values_decrease hq.1 ij (show (q j).val ≤ (q 0).val by omega)
    exact iff_of_false d1.not_gt d2.not_gt
  · rw [eq];simp
  · exact iff_of_true (low_values_decrease hp.1 ji (show (p i).val ≤ (p 0).val by omega))
      (low_values_decrease hq.1 ji (show (q i).val ≤ (q 0).val by omega))

#print axioms ending_unique
namespace Ending
variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))}

private def embed (a : Ending p) (j : Fin (a.cut.val+a.b)) : Fin (n+1) :=
  ⟨j.val,by have := a.size_eq;omega⟩

private theorem head_range (a : Ending p) {j : Fin (n+1)} (h : j<a.cut) :
    a.b ≤ (p j).val ∧ (p j).val<a.cut.val+a.b := by
  constructor
  · exact le_of_not_gt fun low => h.not_ge (a.beforeLow _ low)
  · exact lt_of_not_ge fun high => h.asymm ((a.marks j).mpr high).1

private def reducedMap (a : Ending p) (j : Fin (a.cut.val+a.b)) : Fin (a.cut.val+a.b) :=
  if e : j.val<a.cut.val then ⟨(p (a.embed j)).val,(a.head_range (show a.embed j<a.cut from e)).2⟩
  else ⟨a.cut.val+a.b-1-j.val,by have := a.positive;omega⟩

/-- Deleting the r maximum values preserves the prefix through the cut and
leaves the final b values in descending order. -/
noncomputable def reduced (a : Ending p) : Equiv.Perm (Fin (a.cut.val+a.b)) := by
  have inj : Function.Injective a.reducedMap := by
    intro i j eq
    have ev := congrArg Fin.val eq
    unfold reducedMap at ev
    have bp := a.positive
    split_ifs at ev with x y y
    · exact Fin.ext (congrArg (fun x : Fin (n+1) => x.val) (p.injective (Fin.ext ev)))
    · have lim := (a.head_range (show a.embed i<a.cut from x)).1
      dsimp only at ev
      omega
    · have lim := (a.head_range (show a.embed j<a.cut from y)).1
      dsimp only at ev
      omega
    · apply Fin.ext
      dsimp only at ev
      have := i.isLt; have := j.isLt
      omega
  exact Equiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩

theorem reduced_head (a : Ending p) (j : Fin (a.cut.val+a.b)) (hj : j.val<a.cut.val) :
    (a.reduced j).val=(p (a.embed j)).val := by
  change (a.reducedMap j).val=_
  simp [reducedMap,hj]

theorem reduced_tail (a : Ending p) (j : Fin (a.cut.val+a.b)) (hj : a.cut.val ≤ j.val) :
    (a.reduced j).val=a.cut.val+a.b-1-j.val := by
  change (a.reducedMap j).val=_
  simp [reducedMap,not_lt.mpr hj]

private noncomputable def liftIndex (a : Ending p) (j : Fin (a.cut.val+a.b)) : Fin (n+1) :=
  if j.val<a.cut.val then a.embed j else p.symm (a.embed (a.reduced j))

private theorem liftImage (a : Ending p) (j : Fin (a.cut.val+a.b)) :
    (p (a.liftIndex j)).val=(a.reduced j).val := by
  unfold liftIndex
  split_ifs with c
  · exact (a.reduced_head j c).symm
  · rw [p.apply_symm_apply]
    rfl

private theorem lift_mono (a : Ending p) (hp : Avoids312 p) : StrictMono a.liftIndex := by
  intro j k jk
  by_cases y : k.val<a.cut.val
  · have x : j.val<a.cut.val := (show j.val<k.val from jk).trans y
    simp only [liftIndex,if_pos x,if_pos y]
    exact jk
  have rk := a.reduced_tail k (le_of_not_gt y)
  have sk : (p (a.liftIndex k)).val<a.b := by
    rw [a.liftImage k,rk];have := a.positive;omega
  by_cases x : j.val<a.cut.val
  · have jj : a.liftIndex j<a.cut := by
      rw [liftIndex,if_pos x]
      exact x
    exact jj.trans_le (a.beforeLow _ sk)
  have rj := a.reduced_tail j (le_of_not_gt x)
  have value : p (a.liftIndex k)<p (a.liftIndex j) := by
    change (p _).val<(p _).val
    rw [a.liftImage,a.liftImage,rk,rj];have := k.isLt;omega
  by_contra! ge
  rcases ge.eq_or_lt with eq|lt
  · rw [eq] at value;exact value.false
  · have small : p (a.liftIndex j) ≤ p 0 := by
      change (p _).val ≤ (p 0).val
      rw [a.liftImage,rj];have := a.first;omega
    exact value.asymm (low_values_decrease hp lt small)

theorem reduced_avoids312 (a : Ending p) (hp : Avoids312 p) : Avoids312 a.reduced := by
  intro i j k ij jk bad
  apply hp (a.liftIndex i) (a.liftIndex j) (a.liftIndex k) (a.lift_mono hp ij) (a.lift_mono hp jk)
  change (p _).val<(p _).val ∧ (p _).val<(p _).val
  rw [a.liftImage,a.liftImage,a.liftImage]
  exact bad

private theorem order_avoids312 (a : Ending p) (hp : Avoids312 p) : Avoids312 a.order := by
  intro i j k ij jk bad
  apply hp (a.slot i) (a.slot j) (a.slot k)
    (show a.cut.val-a.b+i.val<a.cut.val-a.b+j.val by omega)
    (show a.cut.val-a.b+j.val<a.cut.val-a.b+k.val by omega)
  change (p _).val<(p _).val ∧ (p _).val<(p _).val
  rw [a.order_read,a.order_read,a.order_read]
  exact ⟨Nat.add_lt_add_left bad.1 _,Nat.add_lt_add_left bad.2 _⟩

private theorem reduced_square_regions (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0)
    (long : (p 0).val+1 < 2*(n-(p 0).val)) (j : Fin (a.cut.val+a.b)) :
    (j.val<a.cut.val-a.b ∧ (a.reduced (a.reduced j)).val=(p (p (a.embed j))).val ∧
      2*a.b ≤ (a.reduced (a.reduced j)).val) ∨
    (∃ u : Fin a.b, j.val=a.cut.val-a.b+u.val ∧
      (a.reduced (a.reduced j)).val=a.b-1-(a.order u).val) ∨
    (a.cut.val ≤ j.val ∧ (a.reduced (a.reduced j)).val=j.val-a.cut.val+a.b) := by
  have bp := a.positive;have large := a.cutLarge;have len := a.size_eq;have first := a.first
  have bv := a.block (a.embed j)
  change (_ ∧ _) ↔ a.cut.val-a.b ≤ j.val ∧ j.val<a.cut.val at bv
  by_cases early : j.val<a.cut.val-a.b
  · have head : j.val<a.cut.val := by omega
    have range := a.head_range (show a.embed j<a.cut from head)
    have im := a.reduced_head j head
    have low : (p (a.embed j)).val<a.cut.val := by
      by_contra! ge
      exact early.not_ge ((bv.mp ⟨ge,range.2⟩).1)
    have kept := a.reduced_head (a.reduced j) (by omega)
    have eq : a.embed (a.reduced j)=p (a.embed j) := Fin.ext im
    rw [eq] at kept
    have s := square_low_suffix hp hl (a.embed j)
    change (p (p (a.embed j))).val ≤ (p 0).val ↔ n-(p 0).val ≤ j.val at s
    exact Or.inl ⟨early,kept,by omega⟩
  by_cases mid : j.val<a.cut.val
  · let u : Fin a.b := ⟨j.val-(a.cut.val-a.b),by omega⟩
    have pos : j.val=a.cut.val-a.b+u.val := by dsimp [u];omega
    have je : a.embed j=a.slot u := Fin.ext pos
    have im := a.reduced_head j mid
    rw [je,a.order_read] at im
    have ret := a.reduced_tail (a.reduced j) (by omega)
    exact Or.inr (Or.inl ⟨u,pos,by rw [ret,im];omega⟩)
  · have im := a.reduced_tail j (by omega)
    have hj := j.isLt
    have ret := a.reduced_head (a.reduced j) (by omega)
    obtain ⟨b,_,value,front,_,_⟩ := long_first_geometry hp hl long
    have eb : b=a.b := by omega
    have small : (a.embed (a.reduced j)).val<b := show (a.reduced j).val<b by omega
    have old := front _ small
    change (p (a.embed (a.reduced j))).val=2*b-1-(a.reduced j).val at old
    exact Or.inr (Or.inr ⟨by omega,by rw [ret,old];omega⟩)

set_option maxHeartbeats 950000 in
theorem reduced_good (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0)
    (long : (p 0).val+1 < 2*(n-(p 0).val)) : Good a.reduced := by
  refine ⟨a.reduced_avoids312 hp.1,?_⟩
  intro i j k ij jk bad
  have B := a.positive;have H := a.cutLarge;have := i.isLt;have := j.isLt;have := k.isLt
  change i.val<j.val at ij
  change j.val<k.val at jk
  change (a.reduced (a.reduced i)).val<(a.reduced (a.reduced k)).val ∧
    (a.reduced (a.reduced k)).val<(a.reduced (a.reduced j)).val at bad
  rcases a.reduced_square_regions hp hl long i with ⟨_,_,_⟩|⟨u,_,_⟩|⟨_,_⟩ <;>
    rcases a.reduced_square_regions hp hl long j with ⟨_,_,_⟩|⟨v,_,_⟩|⟨_,_⟩ <;>
    rcases a.reduced_square_regions hp hl long k with ⟨_,_,_⟩|⟨w,_,_⟩|⟨_,_⟩ <;>
    first | omega | exact a.order_avoids312 hp.1 u v w (by omega) (by omega) ⟨by omega,by omega⟩
          | exact hp.2 (a.embed i) (a.embed j) (a.embed k) ij jk
              ⟨show (p (p (a.embed i))).val<(p (p (a.embed k))).val by omega,
               show (p (p (a.embed k))).val<(p (p (a.embed j))).val by omega⟩

end Ending

#print axioms Ending.reduced_good

/-- The strictly high first-card class. At size N the omitted boundary
3(N-a)=N belongs to the short-middle family in the published formula. -/
def StrictHigh (n : ℕ) := {p : Equiv.Perm (Fin (n+1)) // Good p ∧
  p (Fin.last n)=0 ∧ 3*(n-(p 0).val)<n+1}

private def strictHighEquiv (n : ℕ) :
    (Σ m : Fin (n/3+1), FirstClass (n+1) (n+1-m.val)) ≃ StrictHigh n where
  toFun v := ⟨v.2.val,v.2.property.1,by
    obtain ⟨pos,hl,ha⟩ := v.2.property.2
    change (v.2.val 0).val+1=n+1-v.1.val at ha
    have := v.1.isLt
    exact ⟨Fin.ext hl,by omega⟩⟩
  invFun v :=
    ⟨⟨n-(v.val 0).val,by have := v.property.2.2;omega⟩,v.val,v.property.1,by omega,
      congrArg Fin.val v.property.2.1,by
        change (v.val 0).val+1=n+1-(n-(v.val 0).val)
        have := (v.val 0).isLt
        omega⟩
  left_inv := by
    rintro ⟨m,⟨p,hp,pos,hl,ha⟩⟩
    change (p 0).val+1=n+1-m.val at ha
    have := m.isLt
    have valEq : n-(p 0).val=m.val := by omega
    cases m with | mk m hm =>
      change n-(p 0).val=m at valEq
      subst m
      rfl
  right_inv _ := rfl

private theorem powers_sum (j : ℕ) : ∑ i ∈ Finset.range (j+1), 2^(i-1)=2^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ,ih,pow_succ];simp;omega

theorem strict_high_count (n : ℕ) : Nat.card (StrictHigh n)=2^(n/3) := by
  classical
  let (m : Fin (n/3+1)) : Finite (FirstClass (n+1) (n+1-m.val)) := by unfold FirstClass;infer_instance
  rw [Nat.card_congr (strictHighEquiv n).symm,Nat.card_sigma]
  calc
    _ = ∑ m : Fin (n/3+1), 2^(m.val-1) := by
      apply Finset.sum_congr rfl
      intro m _
      have := m.isLt
      rw [high_first_count (by omega) (by omega) (by omega)]
      congr 1
      omega
    _ = _ := by rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 2^(j-1))];exact powers_sum _

noncomputable def strictHighSeries : PowerSeries ℤ := PowerSeries.mk fun n =>
  match n with
  | 0 => 0
  | k+1 => (Nat.card (StrictHigh k) : ℤ)

/-- The first rational summand of the indecomposable generating function,
proved from cardinalities of actual permutations. -/
theorem strict_high_generating_function :
    let x : PowerSeries ℤ := PowerSeries.X
    (1-x)*(1-2*x^3)*strictHighSeries=x*(1-x^3) := by
  let x : PowerSeries ℤ := PowerSeries.X
  have coeff_id : (1-2*x^3)*strictHighSeries=x+x^2+x^3 := by
    rw [show (1-2*x^3)*strictHighSeries=strictHighSeries-
      (x^3*strictHighSeries+x^3*strictHighSeries) by ring]
    apply PowerSeries.ext
    intro n
    simp only [map_sub,map_add,x,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X,strictHighSeries,PowerSeries.coeff_mk]
    by_cases small : n<4
    · interval_cases n <;> norm_num [strict_high_count]
    · obtain ⟨k,rfl⟩ : ∃ k,n=(k+3)+1 := ⟨n-4,by omega⟩
      simp only [show 3≤k+3+1 by omega,if_true,show k+3+1-3=k+1 by omega,
        show k+3+1≠1 by omega,show k+3+1≠2 by omega,show k+3+1≠3 by omega,
        if_false,strict_high_count,show (k+3)/3=k/3+1 by omega,pow_succ]
      push_cast
      ring
  change (1-x)*(1-2*x^3)*strictHighSeries=x*(1-x^3)
  rw [mul_assoc,coeff_id]
  ring

#print axioms strict_high_count
#print axioms strict_high_generating_function

/-- The manuscript's generating functions use only nonempty decks, even
though an empty trailing sequence of decreasing blocks is allowed. -/
noncomputable def nonemptySeries : PowerSeries ℤ := PowerSeries.mk fun n =>
  match n with
  | 0 => 0
  | k+1 => (Nat.card (GoodDeck (k+1)) : ℤ)

noncomputable def headSeries : PowerSeries ℤ := PowerSeries.mk fun n =>
  match n with
  | 0 => 0
  | k+1 => (Nat.card (HeadDeck k) : ℤ)

private noncomputable def suffixSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.card (TailDeck n) : ℤ)

private theorem nonempty_factorization : nonemptySeries=headSeries*suffixSeries := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [nonemptySeries,headSeries,suffixSeries,PowerSeries.coeff_mul]
  | succ n =>
    simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      nonemptySeries,headSeries,suffixSeries,PowerSeries.coeff_mk]
    rw [Finset.sum_range_succ']
    simp only [zero_mul,add_zero,Nat.add_sub_add_right]
    rw [actual_renewal,Fin.sum_univ_eq_sum_range (fun j => Nat.card (HeadDeck j)*Nat.card (TailDeck (n-j)))]
    push_cast
    rfl

private theorem suffix_generating_function :
    let x : PowerSeries ℤ := PowerSeries.X
    (1-2*x)*suffixSeries=1-x := by
  let x : PowerSeries ℤ := PowerSeries.X
  change (1-2*x)*suffixSeries=1-x
  rw [show (1-2*x)*suffixSeries=suffixSeries-(x^1*suffixSeries+x^1*suffixSeries) by ring]
  apply PowerSeries.ext
  intro n
  simp only [x,map_sub,map_add,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_one,
    PowerSeries.coeff_X,suffixSeries,PowerSeries.coeff_mk]
  cases n with
  | zero => norm_num [tail_empty]
  | succ n =>
    cases n with
    | zero => norm_num [tail_empty,tail_count]
    | succ n => simp [tail_count,pow_succ]; ring

/-- Unconditional passage from indecomposable cards to all cards. -/
theorem unrestricted_generating_function_from_heads :
    let x : PowerSeries ℤ := PowerSeries.X
    (1-2*x)*nonemptySeries=(1-x)*headSeries := by
  dsimp only
  rw [nonempty_factorization]
  linear_combination headSeries*suffix_generating_function

#print axioms unrestricted_generating_function_from_heads

/-! The precise middle-square test after terminal compression. -/
namespace Middle

private def forward {m : ℕ} (b : ℕ) (s : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if i<b then 2*b-1-i else if h : i-b<m then 2*b+(s ⟨i-b,h⟩).val else b+m+b-1-i

private def backward {m : ℕ} (b : ℕ) (s : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if i<b then b+m+b-1-i else if i<2*b then 2*b-1-i else
    if h : i-2*b<m then b+(s.symm ⟨i-2*b,h⟩).val else 0

/-- Consecutive ending on b letters, with an arbitrary standardized middle. -/
def frame {m : ℕ} (b : ℕ) (s : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (b+m+b)) where
  toFun i := ⟨forward b s i.val,by have := i.isLt;unfold forward;split_ifs <;> omega⟩
  invFun i := ⟨backward b s i.val,by have := i.isLt;unfold backward;split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change backward b s (forward b s i.val)=i.val
    have := i.isLt
    unfold backward forward
    split_ifs <;> first | omega | (simp_all;omega)
  right_inv i := by
    apply Fin.ext
    change forward b s (backward b s i.val)=i.val
    have := i.isLt
    unfold backward forward
    split_ifs <;> first | omega | (simp_all;omega)

private theorem head {m b : ℕ} (s : Equiv.Perm (Fin m)) {i : Fin (b+m+b)} (hi : i.val<b) :
    ((frame b s) i).val=2*b-1-i.val := by simp [frame,forward,hi]

private theorem mid {m b : ℕ} (s : Equiv.Perm (Fin m)) {i : Fin (b+m+b)}
    (lo : b≤ i.val) (hi : i.val<b+m) :
    ((frame b s) i).val=2*b+(s ⟨i.val-b,by omega⟩).val := by
  simp [frame,forward,not_lt.mpr lo,show i.val-b<m by omega]

private theorem ending {m b : ℕ} (s : Equiv.Perm (Fin m)) {i : Fin (b+m+b)} (hi : b+m≤ i.val) :
    ((frame b s) i).val=b+m+b-1-i.val := by
  simp [frame,forward,show ¬ i.val<b by omega,show ¬ i.val-b<m by omega]

private def middleIndex {m : ℕ} (b : ℕ) (i : Fin m) : Fin (b+m+b) := ⟨b+i.val,by omega⟩

private theorem frame_mid_index {m b : ℕ} (s : Equiv.Perm (Fin m)) (i : Fin m) :
    ((frame b s) (middleIndex b i)).val=2*b+(s i).val := by
  rw [mid s (show b≤b+i.val by omega) (show b+i.val<b+m by omega)]
  simp [middleIndex]

private theorem frame_cases {m b : ℕ} (s : Equiv.Perm (Fin m)) (i : Fin (b+m+b)) :
    (i.val<b ∧ ((frame b s) i).val=2*b-1-i.val) ∨
    (∃ k : Fin m, i.val=b+k.val ∧ ((frame b s) i).val=2*b+(s k).val) ∨
    (b+m≤ i.val ∧ ((frame b s) i).val=b+m+b-1-i.val) := by
  by_cases hi : i.val<b
  · exact Or.inl ⟨hi,head s hi⟩
  by_cases mi : i.val<b+m
  · exact Or.inr (Or.inl ⟨⟨i.val-b,by omega⟩,by dsimp;omega,mid s (by omega) mi⟩)
  · exact Or.inr (Or.inr ⟨by omega,ending s (by omega)⟩)

set_option maxHeartbeats 600000 in
theorem frame_avoids_iff {m b : ℕ} (s : Equiv.Perm (Fin m)) :
    Avoids312 (frame b s) ↔ Avoids312 s := by
  constructor
  · intro hs i j k ij jk bad
    apply hs (middleIndex b i) (middleIndex b j) (middleIndex b k)
      (show b+i.val<b+j.val by omega) (show b+j.val<b+k.val by omega)
    change ((frame b s) _).val<((frame b s) _).val ∧ ((frame b s) _).val<((frame b s) _).val
    simp only [frame_mid_index,Nat.add_lt_add_iff_left]
    exact bad
  · intro hs i j k ij jk bad
    change i.val<j.val at ij
    change j.val<k.val at jk
    change ((frame b s) j).val<((frame b s) k).val ∧ ((frame b s) k).val<((frame b s) i).val at bad
    have := i.isLt;have := j.isLt;have := k.isLt
    rcases frame_cases s i with ⟨_,_⟩|⟨u,_,_⟩|⟨_,_⟩ <;>
      rcases frame_cases s j with ⟨_,_⟩|⟨v,_,_⟩|⟨_,_⟩ <;>
      rcases frame_cases s k with ⟨_,_⟩|⟨w,_,_⟩|⟨_,_⟩ <;>
      first | omega | exact hs u v w (by omega) (by omega) ⟨by omega,by omega⟩

/-- Formula (2) of the even-first classification. The first b letters
of the middle are read backwards. The remaining letters are read
by applying the middle at the b-shift of each first-block value. -/
def testWord {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b+u)) : Fin (u+b) :=
  if h : i.val<b then directSum g t ⟨b-1-i.val,by omega⟩
  else directSum g t ⟨b+(g ⟨i.val-b,by have := i.isLt;omega⟩).val,by omega⟩

private theorem inLeft {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (j : Fin (u+b)) (hi : j.val<u) :
    (directSum g t j).val=(g ⟨j.val,hi⟩).val := by
  let k : Fin u := ⟨j.val,hi⟩
  have eq : j=k.castAdd b := rfl
  exact congrArg Fin.val (directSum_left g t k)

private theorem inRight {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (j : Fin (u+b)) (hi : u≤j.val) :
    (directSum g t j).val=u+(t ⟨j.val-u,by have := j.isLt;omega⟩).val := by
  let k : Fin b := ⟨j.val-u,by have := j.isLt;omega⟩
  have e : j=k.natAdd u := Fin.ext (show j.val=u+(j.val-u) by omega)
  calc
    (directSum g t j).val=(directSum g t (k.natAdd u)).val :=
      congrArg (fun x => (directSum g t x).val) e
    _=u+(t k).val := by rw [directSum_right];rfl

private abbrev deck {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) :=
  frame b (directSum g t)
private def squareIndex {u b : ℕ} (i : Fin (b+u)) : Fin (b+(u+b)+b) := ⟨i.val,by omega⟩

private theorem first_square {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b+u)) : (deck g t (deck g t (squareIndex i))).val=2*b+(testWord g t i).val := by
  let j := squareIndex i
  have hj : j.val=i.val := rfl
  change (deck g t (deck g t j)).val=_
  by_cases left : i.val<b
  · have initial := head (directSum g t) (i:=j) (by omega)
    change (deck g t j).val=2*b-1-j.val at initial
    rw [mid (directSum g t) (show b≤(deck g t j).val by omega)
      (show (deck g t j).val<b+(u+b) by omega),testWord,dif_pos left]
    congr 3
    apply Fin.ext
    dsimp only
    omega
  · have ii := i.isLt
    have ceq := mid (directSum g t) (i:=j) (by omega) (by omega)
    rw [inLeft g t _ (show j.val-b<u by omega)] at ceq
    let k : Fin u := ⟨i.val-b,by omega⟩
    change (deck g t j).val=2*b+(g k).val at ceq
    rw [mid (directSum g t) (show b≤(deck g t j).val by omega)
      (show (deck g t j).val<b+(u+b) by omega),testWord,dif_neg left]
    congr 3
    apply Fin.ext
    change (deck g t j).val-b=b+(g k).val
    omega

private theorem square_cases {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b+(u+b)+b)) :
    (∃ j : Fin (b+u), i.val=j.val ∧ (deck g t (deck g t i)).val=2*b+(testWord g t j).val) ∨
    (∃ j : Fin b, i.val=b+u+j.val ∧ (deck g t (deck g t i)).val=b-1-(t j).val) ∨
    (b+(u+b)≤ i.val ∧ (deck g t (deck g t i)).val=i.val-(b+u)) := by
  by_cases early : i.val<b+u
  · let k : Fin (b+u) := ⟨i.val,early⟩
    exact Or.inl ⟨k,rfl,first_square g t k⟩
  by_cases inside : i.val<b+(u+b)
  · let k : Fin b := ⟨i.val-b-u,by omega⟩
    have pos : i.val=b+u+k.val := by dsimp only [k];omega
    have im := mid (directSum g t) (i:=i) (by omega) inside
    rw [inRight g t _ (show u≤ i.val-b by omega)] at im
    change (deck g t i).val=2*b+(u+(t k).val) at im
    have last := ending (directSum g t) (i:=deck g t i) (by omega)
    exact Or.inr (Or.inl ⟨k,pos,by rw [last];omega⟩)
  · have im := ending (directSum g t) (i:=i) (by omega)
    change (deck g t i).val=b+(u+b)+b-1-i.val at im
    have lim := i.isLt
    have first := head (directSum g t) (i:=deck g t i) (by omega)
    exact Or.inr (Or.inr ⟨by omega,by rw [first];omega⟩)

set_option maxHeartbeats 800000 in
/-- The exact middle test of the manuscript. The first two conditions are
ordinary pattern avoidance on the two direct-sum components. The last tests
every triple of positions of the explicit high square word. -/
theorem consecutive_ending_test {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) :
    Good (frame b (directSum g t)) ↔ Avoids312 g ∧ Avoids312 t ∧
      ∀ i j k : Fin (b+u), i<j → j<k →
        ¬(testWord g t i<testWord g t k ∧ testWord g t k<testWord g t j) := by
  constructor
  · intro good
    obtain ⟨ga,ta⟩ := (avoid312_sum _ _).mp ((frame_avoids_iff _).mp good.1)
    refine ⟨ga,ta,?_⟩
    intro i j k ij jk bad
    apply good.2 (squareIndex i) (squareIndex j) (squareIndex k) ij jk
    change (deck g t (deck g t _)).val<(deck g t (deck g t _)).val ∧
      (deck g t (deck g t _)).val<(deck g t (deck g t _)).val
    simp only [first_square,Nat.add_lt_add_iff_left]
    exact bad
  · rintro ⟨ga,ta,sq⟩
    refine ⟨(frame_avoids_iff _).mpr ((avoid312_sum _ _).mpr ⟨ga,ta⟩),?_⟩
    intro i j k ij jk bad
    change i.val<j.val at ij
    change j.val<k.val at jk
    change (deck g t (deck g t i)).val<(deck g t (deck g t k)).val ∧
      (deck g t (deck g t k)).val<(deck g t (deck g t j)).val at bad
    have := i.isLt;have := j.isLt;have := k.isLt
    rcases square_cases g t i with ⟨x,_,_⟩|⟨x,_,_⟩|⟨_,_⟩ <;>
      rcases square_cases g t j with ⟨y,_,_⟩|⟨y,_,_⟩|⟨_,_⟩ <;>
      rcases square_cases g t k with ⟨z,_,_⟩|⟨z,_,_⟩|⟨_,_⟩ <;>
      first | omega | exact sq x y z (by omega) (by omega) ⟨by omega,by omega⟩
            | exact ta x y z (by omega) (by omega) ⟨by omega,by omega⟩

end Middle
#print axioms Middle.consecutive_ending_test

namespace Ending
variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))}

private def corePos (a : Ending p) (s : Fin (a.cut.val-2*a.b)) : Fin (n+1) :=
  ⟨a.b+s.val,by have := a.size_eq;have := a.cutLarge;have := s.isLt;omega⟩

private theorem core_range (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0)
    (long : (p 0).val+1 < 2*(n-(p 0).val)) (s : Fin (a.cut.val-2*a.b)) :
    2*a.b≤(p (a.corePos s)).val ∧ (p (a.corePos s)).val<a.cut.val := by
  have pos : (a.corePos s).val=a.b+s.val := rfl
  have hs := s.isLt;have L := a.cutLarge;have A := a.first;have P := a.positive
  have h := a.head_range (show a.corePos s<a.cut by change (a.corePos s).val<a.cut.val;omega)
  have B := a.block (a.corePos s)
  obtain ⟨v,_,vv,_,_,low⟩ := long_first_geometry hp hl long
  have ev : v=a.b := by omega
  subst v
  constructor
  · by_contra! small
    have lim : p (a.corePos s) ≤ p 0 := by change (p (a.corePos s)).val ≤ (p 0).val;omega
    have under := (low _ lim).mp (by omega)
    omega
  · by_contra! high
    have above := (B.mp ⟨high,h.2⟩).1
    omega

/-- The two genuine permutations in the middle of each shortened long word.
The second is its recovered terminal order. Equality is at each index and
on the original label scale. -/
theorem reduced_middle_form (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0)
    (long : (p 0).val+1 < 2*(n-(p 0).val)) :
    ∃ g : Equiv.Perm (Fin (a.cut.val-2*a.b)), ∀ j : Fin (a.cut.val+a.b),
      (a.reduced j).val=
        (Middle.frame a.b (directSum g a.order)
          ⟨j.val,by have := j.isLt;have := a.cutLarge;omega⟩).val := by
  let f (s : Fin (a.cut.val-2*a.b)) : Fin (a.cut.val-2*a.b) :=
    ⟨(p (a.corePos s)).val-2*a.b,by have := a.core_range hp hl long s;omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have ev := congrArg Fin.val eq
    change (p (a.corePos i)).val-2*a.b=(p (a.corePos j)).val-2*a.b at ev
    have := a.core_range hp hl long i;have := a.core_range hp hl long j
    have ij : a.corePos i=a.corePos j := p.injective (Fin.ext (by omega))
    have vv := congrArg Fin.val ij
    change a.b+i.val=a.b+j.val at vv
    exact Fin.ext (by omega)
  let g := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨g,?_⟩
  intro j
  let k : Fin (a.b+((a.cut.val-2*a.b)+a.b)+a.b) := ⟨j.val,by have := a.cutLarge;have := j.isLt;omega⟩
  have eqk : k.val=j.val := rfl
  change (a.reduced j).val=(Middle.frame a.b (directSum g a.order) k).val
  have H := a.cutLarge
  by_cases fr : j.val<a.b
  · rw [a.reduced_head j (by omega),Middle.head _ (show k.val<a.b by omega)]
    obtain ⟨v,_,vv,front,_,_⟩ := long_first_geometry hp hl long
    have := a.first
    have ev : v=a.b := by omega
    subst v
    exact front _ fr
  by_cases cut : j.val<a.cut.val
  · have mid := Middle.mid (directSum g a.order) (i:=k) (by omega) (by omega)
    rw [a.reduced_head j cut,mid]
    by_cases low : j.val<a.cut.val-a.b
    · rw [Middle.inLeft g a.order _ (show k.val-a.b<a.cut.val-2*a.b by omega)]
      let s : Fin (a.cut.val-2*a.b) := ⟨k.val-a.b,by omega⟩
      have idx : a.embed j=a.corePos s := Fin.ext (show j.val=a.b+(k.val-a.b) by omega)
      rw [idx]
      change (p (a.corePos s)).val=2*a.b+((p (a.corePos s)).val-2*a.b)
      have := a.core_range hp hl long s
      omega
    · rw [Middle.inRight g a.order _ (show a.cut.val-2*a.b≤k.val-a.b by omega)]
      let s : Fin a.b := ⟨k.val-a.b-(a.cut.val-2*a.b),by omega⟩
      have idx : a.embed j=a.slot s := Fin.ext
        (show j.val=a.cut.val-a.b+(k.val-a.b-(a.cut.val-2*a.b)) by omega)
      rw [idx,a.order_read]
      change a.cut.val+(a.order s).val=2*a.b+(a.cut.val-2*a.b+(a.order s).val)
      omega
  · rw [a.reduced_tail j (by omega),Middle.ending _ (show a.b+(a.cut.val-2*a.b+a.b)≤k.val by omega)]
    omega

end Ending
#print axioms Ending.reduced_middle_form

namespace Middle
variable {b u : ℕ}

def suffixSlot (ub : u≤b) (s : Fin u) : Fin b := ⟨b-u+s.val,by omega⟩
private def suffixInput (b : ℕ) (s : Fin u) : Fin (b+u) := ⟨b+s.val,by omega⟩
private def reversedFirst (u : ℕ) (v : Fin b) (_small : v.val<b-u) : Fin (b+u) :=
  ⟨b-u-1-v.val,by omega⟩
private def reversedMiddle (b : ℕ) (v : Fin u) (ub : u≤b) : Fin (b+u) :=
  ⟨b-1-v.val,by omega⟩

private theorem first_short (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (ub : u≤b) (s : Fin b) (sp : s.val<b-u) :
    (testWord g t (reversedFirst u s sp)).val=u+(t s).val := by
  let j := reversedFirst u s sp
  have jv : j.val=b-u-1-s.val := rfl
  change (testWord g t j).val=_
  rw [testWord,dif_pos (show j.val<b by omega),inRight g t _ (show u≤b-1-j.val by omega)]
  congr 3
  apply Fin.ext
  dsimp only
  omega

private theorem second_short (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (ub : u≤b) (s : Fin u) :
    (testWord g t (reversedMiddle b s ub)).val=(g s).val := by
  let j := reversedMiddle b s ub
  have jv : j.val=b-1-s.val := rfl
  change (testWord g t j).val=_
  rw [testWord,dif_pos (show j.val<b by omega),inLeft g t _ (show b-1-j.val<u by omega)]
  congr 2
  apply Fin.ext
  dsimp only
  omega

private theorem third_short (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (ub : u≤b) (s : Fin u) :
    (testWord g t (suffixInput b s)).val=u+(t (suffixSlot ub (g s))).val := by
  rw [testWord,dif_neg (show ¬(suffixInput b s).val<b from by change ¬b+s.val<b;omega)]
  simp only [suffixInput,Nat.add_sub_cancel_left]
  rw [inRight g t _ (show u≤b+(g s).val by omega)]
  congr 3
  apply Fin.ext
  change b+(g s).val-u=b-u+(g s).val
  omega

private theorem short_cases (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (ub : u≤b) (j : Fin (b+u)) :
    (∃ s : Fin b, s.val<b-u ∧ j.val+s.val+1=b-u ∧ (testWord g t j).val=u+(t s).val) ∨
    (∃ s : Fin u, j.val+s.val+1=b ∧ (testWord g t j).val=(g s).val) ∨
    (∃ s : Fin u, j.val=b+s.val ∧ (testWord g t j).val=u+(t (suffixSlot ub (g s))).val) := by
  by_cases early : j.val<b-u
  · let s : Fin b := ⟨b-u-1-j.val,by omega⟩
    have sv : s.val=b-u-1-j.val := rfl
    have sp : s.val<b-u := by omega
    have ix : j=reversedFirst u s sp := Fin.ext (show j.val=b-u-1-s.val by omega)
    exact Or.inl ⟨s,sp,by omega,ix ▸ first_short g t ub s sp⟩
  by_cases midp : j.val<b
  · let s : Fin u := ⟨b-1-j.val,by omega⟩
    have sv : s.val=b-1-j.val := rfl
    have ix : j=reversedMiddle b s ub := Fin.ext (show j.val=b-1-s.val by omega)
    exact Or.inr (Or.inl ⟨s,by omega,ix ▸ second_short g t ub s⟩)
  · let s : Fin u := ⟨j.val-b,by have := j.isLt;omega⟩
    have sv : s.val=j.val-b := rfl
    have ix : j=suffixInput b s := Fin.ext (show j.val=b+s.val by omega)
    exact Or.inr (Or.inr ⟨s,by omega,ix ▸ third_short g t ub s⟩)

def Avoids231Prefix {b : ℕ} (t : Equiv.Perm (Fin b)) (l : ℕ) : Prop :=
  ∀ i j k : Fin b, i<j → j<k → k.val<l → ¬(t k<t i ∧ t i<t j)

set_option maxHeartbeats 1000000 in
private theorem short_test (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (ub : u≤b) :
    Good (frame b (directSum g t)) ↔ Layered g ∧ Avoids312 t ∧ Avoids231Prefix t (b-u) ∧
      StrictMono (fun s => t (suffixSlot ub (g s))) := by
  rw [consecutive_ending_test]
  constructor
  · rintro ⟨ga,ta,sq⟩
    refine ⟨⟨ga,?_⟩,ta,?_,?_⟩
    · intro i j k ij jk bad
      apply sq (reversedMiddle b k ub) (reversedMiddle b j ub) (reversedMiddle b i ub)
        (show b-1-k.val<b-1-j.val by omega) (show b-1-j.val<b-1-i.val by omega)
      change (testWord g t _).val<(testWord g t _).val ∧ (testWord g t _).val<(testWord g t _).val
      simp only [second_short];exact bad
    · intro i j k ij jk lim bad
      apply sq (reversedFirst u k lim) (reversedFirst u j (by omega)) (reversedFirst u i (by omega))
        (show b-u-1-k.val<b-u-1-j.val by omega) (show b-u-1-j.val<b-u-1-i.val by omega)
      change (testWord g t _).val<(testWord g t _).val ∧ (testWord g t _).val<(testWord g t _).val
      simp only [first_short g t ub,Nat.add_lt_add_iff_left];exact bad
    · intro i j ij
      have ne : t (suffixSlot ub (g i))≠t (suffixSlot ub (g j)) := by
        intro eq
        have v := congrArg Fin.val (t.injective eq)
        change b-u+(g i).val=b-u+(g j).val at v
        exact ij.ne (g.injective (Fin.ext (by omega)))
      by_contra! neg
      have down := lt_of_le_of_ne neg ne.symm
      apply sq (reversedMiddle b i ub) (suffixInput b i) (suffixInput b j)
        (show b-1-i.val<b+i.val by omega) (show b+i.val<b+j.val by omega)
      change (testWord g t _).val<(testWord g t _).val ∧ (testWord g t _).val<(testWord g t _).val
      rw [second_short g t ub,third_short g t ub,third_short g t ub]
      exact ⟨by have := (g i).isLt;omega,Nat.add_lt_add_left down _⟩
  · rintro ⟨ga,ta,pa,mono⟩
    refine ⟨ga.1,ta,?_⟩
    intro i j k ij jk bad
    change i.val<j.val at ij
    change j.val<k.val at jk
    change (testWord g t i).val<(testWord g t k).val ∧ (testWord g t k).val<(testWord g t j).val at bad
    rcases short_cases g t ub i with ⟨x,_,_,_⟩|⟨x,_,_⟩|⟨x,_,_⟩ <;>
      rcases short_cases g t ub j with ⟨y,_,_,_⟩|⟨y,_,_⟩|⟨y,_,_⟩ <;>
      rcases short_cases g t ub k with ⟨z,_,_,_⟩|⟨z,_,_⟩|⟨z,_,_⟩ <;>
      first | omega | exact pa z y x (by omega) (by omega) (by omega) ⟨by omega,by omega⟩
            | exact ga.2 z y x (by omega) (by omega) ⟨by omega,by omega⟩
            | exact (mono (show y<z by omega)).not_gt (show (t (suffixSlot ub (g z))).val<
                (t (suffixSlot ub (g y))).val by omega)
            | exact ta y x (suffixSlot ub (g z)) (by omega)
                (show x.val<b-u+(g z).val by omega) ⟨by omega,by omega⟩

/-- The designated suffix of the terminal order must avoid 231 too. -/
def ShortOrder (ub : u≤b) (t : Equiv.Perm (Fin b)) : Prop :=
  Avoids312 t ∧ Avoids231Prefix t (b-u) ∧ ∀ i j k : Fin u, i<j → j<k →
    ¬(t (suffixSlot ub k)<t (suffixSlot ub i) ∧ t (suffixSlot ub i)<t (suffixSlot ub j))

private theorem suffix_mono (ub : u≤b) : StrictMono (suffixSlot ub) := by
  intro i j ij
  exact Nat.add_lt_add_left (show i.val<j.val from ij) _

/-- Short-middle classification in terms of the terminal order and the
relative ranks of its final u values. Those ranks determine g uniquely. -/
theorem short_middle_classification (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (ub : u≤b) :
    Good (frame b (directSum g t)) ↔ ShortOrder ub t ∧
      ∀ i j : Fin u, g i<g j ↔ t (suffixSlot ub i)<t (suffixSlot ub j) := by
  rw [short_test g t ub]
  constructor
  · rintro ⟨ga,ta,pa,mono⟩
    have invol := ((layered_iff_involution g).mp ga).2
    have same (i j : Fin u) : g i<g j ↔ t (suffixSlot ub i)<t (suffixSlot ub j) := by
      have test : t (suffixSlot ub (g (g i)))<t (suffixSlot ub (g (g j))) ↔ g i<g j :=
        mono.lt_iff_lt
      simpa only [invol] using test.symm
    refine ⟨⟨ta,pa,?_⟩,same⟩
    intro i j k ij jk bad
    exact ga.2 i j k ij jk ⟨(same k i).mpr bad.1,(same i j).mpr bad.2⟩
  · rintro ⟨⟨ta,pa,qa⟩,same⟩
    have ga : Layered g := by
      constructor
      · intro i j k ij jk bad
        exact ta _ _ _ (suffix_mono ub ij) (suffix_mono ub jk)
          ⟨(same j k).mp bad.1,(same k i).mp bad.2⟩
      · intro i j k ij jk bad
        exact qa _ _ _ ij jk ⟨(same k i).mp bad.1,(same i j).mp bad.2⟩
    refine ⟨ga,ta,pa,?_⟩
    have invol := ((layered_iff_involution g).mp ga).2
    intro i j ij
    apply (same (g i) (g j)).mp
    simpa only [invol] using ij

private theorem exists_standardization {u b : ℕ} (f : Fin u → Fin b) (hf : Function.Injective f) :
    ∃ g : Equiv.Perm (Fin u), ∀ i j, g i<g j ↔ f i<f j := by
  classical
  let S := Finset.univ.image f
  have card : S.card=u := by simp [S,Finset.card_image_of_injective _ hf]
  let embed (i : Fin u) : S := ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let rank (i : Fin u) := (S.orderIsoOfFin card).symm (embed i)
  have rankInj : Function.Injective rank := by
    intro i j eq
    have h := (S.orderIsoOfFin card).symm.injective eq
    exact hf (congrArg Subtype.val h)
  let g := Equiv.ofBijective rank ⟨rankInj,Finite.surjective_of_injective rankInj⟩
  refine ⟨g,?_⟩
  intro i j
  exact (S.orderIsoOfFin card).symm.lt_iff_lt

/-- Each qualifying short terminal order supplies exactly one retained
middle of the requested size, including an empty first block. -/
theorem short_order_exactly_once (ub : u≤b) (t : Equiv.Perm (Fin b)) :
    (∃! g : Equiv.Perm (Fin u), Good (frame b (directSum g t))) ↔ ShortOrder ub t := by
  constructor
  · rintro ⟨g,good,_⟩
    exact ((short_middle_classification g t ub).mp good).1
  · intro ok
    obtain ⟨g,order⟩ := exists_standardization (fun i => t (suffixSlot ub i))
      (t.injective.comp (suffix_mono ub).injective)
    refine ⟨g,(short_middle_classification _ _ ub).mpr ⟨ok,order⟩,?_⟩
    intro v good
    apply compare_ext
    intro i j
    exact (((short_middle_classification v t ub).mp good).2 i j).trans (order i j).symm

private theorem frame_injective (b : ℕ) {m : ℕ} :
    Function.Injective (fun s : Equiv.Perm (Fin m) => frame b s) := by
  intro s t eq
  apply Equiv.ext
  intro i
  have v := congrArg (fun q : Equiv.Perm (Fin (b+m+b)) => (q (middleIndex b i)).val) eq
  change ((frame b s) _).val=((frame b t) _).val at v
  rw [frame_mid_index,frame_mid_index] at v
  exact Fin.ext (by omega)

private theorem block_injective (g g' : Equiv.Perm (Fin u)) (t t' : Equiv.Perm (Fin b))
    (eq : directSum g t=directSum g' t') : g=g' ∧ t=t' := by
  constructor
  · apply Equiv.ext
    intro i
    have v := congrArg (fun q : Equiv.Perm (Fin (u+b)) => (q (i.castAdd b)).val) eq
    simpa only [directSum_left,Fin.val_castAdd,Fin.val_inj] using v
  · apply Equiv.ext
    intro i
    have v := congrArg (fun q : Equiv.Perm (Fin (u+b)) => (q (i.natAdd u)).val) eq
    simpa only [directSum_right,Fin.val_natAdd,Nat.add_left_cancel_iff,Fin.val_inj] using v

/-- The additional prefix test for r insertions in the manuscript's
s(b,e,r). Zero-based ranks make omission of the smallest letter literal. -/
def Eligible (t : Equiv.Perm (Fin b)) (r : ℕ) : Prop :=
  Avoids231Prefix t r ∧ ∀ i : Fin b, i.val<r → (t i).val≠0

def CountedOrders (ub : u≤b) (r : ℕ) :=
  {t : Equiv.Perm (Fin b) // ShortOrder ub t ∧ Eligible t r}

/-- Actual shorter permutations, with the same marking test. For r=0
the marking imposes no restriction. Each permutation is counted once. -/
def MarkedShortDecks (b u r : ℕ) := {q : Equiv.Perm (Fin (b+(u+b)+b)) //
  Good q ∧ ∃ (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)),
    frame b (directSum g t)=q ∧ Eligible t r}

private noncomputable def realizeShort (ub : u≤b) (r : ℕ) (t : CountedOrders ub r) :
    MarkedShortDecks b u r := by
  let g := ((short_order_exactly_once ub t.val).mpr t.property.1).exists.choose
  have hg : Good (frame b (directSum g t.val)) :=
    ((short_order_exactly_once ub t.val).mpr t.property.1).exists.choose_spec
  exact ⟨_,hg,g,t.val,rfl,t.property.2⟩

/-- The source coefficient s(b,e,r) counts the admissible marked
consecutive-ending cores as actual permutations. -/
theorem short_middle_count (ub : u≤b) (r : ℕ) :
    Nat.card (MarkedShortDecks b u r)=Nat.card (CountedOrders ub r) := by
  classical
  have bij : Function.Bijective (realizeShort ub r) := by
    constructor
    · intro x y eq
      have v := congrArg Subtype.val eq
      change frame b (directSum _ x.val)=frame b (directSum _ y.val) at v
      exact Subtype.ext (block_injective _ _ _ _ (frame_injective b v)).2
    · intro q
      obtain ⟨g,t,eq,mark⟩ := q.property.2
      have hg : Good (frame b (directSum g t)) := eq ▸ q.property.1
      let x : CountedOrders ub r := ⟨t,((short_middle_classification _ _ ub).mp hg).1,mark⟩
      refine ⟨x,Subtype.ext ?_⟩
      let choice := ((short_order_exactly_once ub t).mpr x.property.1).exists.choose
      have chosen := ((short_order_exactly_once ub t).mpr x.property.1).exists.choose_spec
      have cg : choice=g := ((short_order_exactly_once ub t).mpr x.property.1).unique chosen hg
      change frame b (directSum choice t)=q.val
      rw [cg,eq]
  exact Nat.card_congr (Equiv.ofBijective _ bij).symm

end Middle
#print axioms Middle.short_middle_classification
#print axioms Middle.short_order_exactly_once
#print axioms Middle.short_middle_count

namespace Insert
variable {b u r : ℕ}

private def kept (rb : r≤b) (i : Fin r) : Fin b := ⟨i.val,by omega⟩
private def rest (rb : r≤b) (i : Fin (b-r)) : Fin b := ⟨r+i.val,by omega⟩
private theorem rest_mono (rb : r≤b) : StrictMono (rest rb) := by
  intro i j ij
  exact Nat.add_lt_add_left (show i.val<j.val from ij) _

private noncomputable def rank (rb : r≤b) (t : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (b-r)) :=
  (Middle.exists_standardization (fun i => t (rest rb i)) (t.injective.comp (rest_mono rb).injective)).choose

private theorem rank_lt (rb : r≤b) (t : Equiv.Perm (Fin b)) (i j : Fin (b-r)) :
    rank rb t i<rank rb t j ↔ t (rest rb i)<t (rest rb j) :=
  (Middle.exists_standardization (fun i => t (rest rb i)) (t.injective.comp (rest_mono rb).injective)).choose_spec i j

private noncomputable def insertedValue (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (((b+(u+b))+b)+r)) : ℕ :=
  if hi : i.val<(b+(u+b)) then
    (Middle.frame b (directSum g t) ⟨i.val,by omega⟩).val
  else if ti : i.val<((b+(u+b))+b) then
    let z : Fin b := ⟨i.val-(b+(u+b)),by omega⟩
    let v := t.symm z
    if _vi : v.val<r then ((b+(u+b))+b)+v.val
    else b-1-(rank rb t ⟨v.val-r,by have := v.isLt;omega⟩).val
  else r-1-(i.val-((b+(u+b))+b))

private def original (i : Fin ((b+(u+b)))) : Fin (((b+(u+b))+b)+r) := ⟨i.val,by omega⟩
private def extendedOld (i : Fin ((b+(u+b)))) : Fin (((b+(u+b))+b)) := ⟨i.val,by omega⟩
private def markPos (rb : r≤b) (t : Equiv.Perm (Fin b)) (u : ℕ) (i : Fin r) :
    Fin (((b+(u+b))+b)+r) := ⟨(b+(u+b))+(t (kept rb i)).val,by omega⟩
private def blankPos (rb : r≤b) (t : Equiv.Perm (Fin b)) (u : ℕ) (i : Fin (b-r)) :
    Fin (((b+(u+b))+b)+r) := ⟨(b+(u+b))+(t (rest rb i)).val,by omega⟩
private def endPos (b u : ℕ) (i : Fin r) : Fin (((b+(u+b))+b)+r) := ⟨((b+(u+b))+b)+i.val,by omega⟩

private theorem value_head (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin ((b+(u+b)))) :
    insertedValue rb g t (original i)=(Middle.frame b (directSum g t) (extendedOld i)).val := by
  simp [insertedValue,original,i.isLt,extendedOld]

private theorem value_mark (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin r) : insertedValue rb g t (markPos rb t u i)=((b+(u+b))+b)+i.val := by
  simp [insertedValue,markPos,kept,i.isLt]

private theorem value_blank (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b-r)) : insertedValue rb g t (blankPos rb t u i)=b-1-(rank rb t i).val := by
  simp [insertedValue,blankPos,rest]

private theorem value_end (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin r) : insertedValue rb g t (endPos b u i)=r-1-i.val := by
  simp [insertedValue,endPos,show ¬ ((b+(u+b))+b)+i.val<(b+(u+b)) by omega,show ¬ ((b+(u+b))+b)+i.val<((b+(u+b))+b) by omega]

private theorem input_cases (rb : r≤b) (t : Equiv.Perm (Fin b)) (i : Fin (((b+(u+b))+b)+r)) :
    (∃ j : Fin ((b+(u+b))), i=original j) ∨ (∃ j, i=markPos rb t u j) ∨
    (∃ j, i=blankPos rb t u j) ∨ (∃ j : Fin r, i=endPos b u j) := by
  by_cases hi : i.val<(b+(u+b))
  · exact Or.inl ⟨⟨i.val,hi⟩,rfl⟩
  by_cases mi : i.val<((b+(u+b))+b)
  · let z : Fin b := ⟨i.val-(b+(u+b)),by omega⟩
    let v := t.symm z
    have zv : (t v).val=i.val-(b+(u+b)) := congrArg Fin.val (t.apply_symm_apply z)
    by_cases sm : v.val<r
    · let j : Fin r := ⟨v.val,sm⟩
      exact Or.inr (Or.inl ⟨j,Fin.ext (show i.val=(b+(u+b))+(t v).val by omega)⟩)
    · let j : Fin (b-r) := ⟨v.val-r,by have := v.isLt;omega⟩
      have ev : rest rb j=v := Fin.ext (show r+(v.val-r)=v.val by omega)
      refine Or.inr (Or.inr (Or.inl ⟨j,Fin.ext ?_⟩))
      change i.val=(b+(u+b))+(t (rest rb j)).val
      rw [ev];omega
  · let j : Fin r := ⟨i.val-((b+(u+b))+b),by have := i.isLt;omega⟩
    exact Or.inr (Or.inr (Or.inr ⟨j,Fin.ext (show i.val=((b+(u+b))+b)+(i.val-((b+(u+b))+b)) by omega)⟩))

private theorem before_range (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (i : Fin ((b+(u+b)))) :
    b≤(Middle.frame b (directSum g t) (extendedOld i)).val := by
  rcases Middle.frame_cases (directSum g t) (extendedOld i) with ⟨hi,ev⟩|⟨s,_,ev⟩|⟨hi,_⟩
  · omega
  · omega
  · exact False.elim (i.isLt.not_ge hi)

/-- Inserts the r new maximum labels into the first b slots of the old ending,
in the positions specified by the terminal order. -/
noncomputable def extend (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (((b+(u+b))+b)+r)) := by
  let f (i : Fin (((b+(u+b))+b)+r)) : Fin (((b+(u+b))+b)+r) := ⟨insertedValue rb g t i,by
    rcases input_cases rb t i with ⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
    · rw [value_head];have := (Middle.frame b (directSum g t) (extendedOld k)).isLt;omega
    · rw [value_mark];omega
    · rw [value_blank];have := k.isLt;omega
    · rw [value_end];have := k.isLt;omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have v := congrArg Fin.val eq
    change insertedValue rb g t i=insertedValue rb g t j at v
    rcases input_cases rb t i with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases input_cases rb t j with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩ <;>
      simp only [value_head,value_mark,value_blank,value_end] at v
    all_goals try have lowerI := before_range g t i
    all_goals try have lowerJ := before_range g t j
    all_goals try have heightI := (rank rb t i).isLt
    all_goals try have heightJ := (rank rb t j).isLt
    all_goals have boundI := i.isLt; have boundJ := j.isLt
    all_goals first | omega | (congr 1;exact Fin.ext (by omega))
                    | (congr 1;apply (rank rb t).injective;exact Fin.ext (by omega))
                    | (apply Fin.ext;exact congrArg (fun x : Fin (((b+(u+b))+b)) => x.val)
                        ((Middle.frame b (directSum g t)).injective (Fin.ext v)))
  exact Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

private abbrev E (b u : ℕ) := b+(u+b)
private abbrev D (b u : ℕ) := (b+(u+b))+b

private inductive Old (rb : r≤b) (t : Equiv.Perm (Fin b)) (u : ℕ) :
    Fin (D b u+r) → Fin (D b u) → Prop
  | head (i : Fin (E b u)) : Old rb t u (original i) (extendedOld i)
  | blank (i : Fin (b-r)) : Old rb t u (blankPos rb t u i)
      ⟨E b u+(rank rb t i).val,by have := (rank rb t i).isLt;dsimp only [D,E];omega⟩
  | last (i : Fin r) : Old rb t u (endPos b u i)
      ⟨E b u+(b-r)+i.val,by have := i.isLt;dsimp only [D,E];omega⟩

private theorem positions (rb : r≤b) (t : Equiv.Perm (Fin b)) (i : Fin (D b u+r)) :
    (∃ k, Old rb t u i k) ∨ (∃ j, i=markPos rb t u j) := by
  rcases input_cases rb t i with ⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact Or.inl ⟨_,.head k⟩
  · exact Or.inr ⟨k,rfl⟩
  · exact Or.inl ⟨_,.blank k⟩
  · exact Or.inl ⟨_,.last k⟩

private theorem old_value {rb : r≤b} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    {i k} (old : Old rb t u i k) :
    (extend rb g t i).val=(Middle.frame b (directSum g t) k).val := by
  change insertedValue rb g t i=_
  cases old with
  | head i => exact value_head rb g t i
  | blank i =>
    rw [value_blank,Middle.ending _ (show b+(u+b)≤E b u+(rank rb t i).val from by dsimp only [E];omega)]
    dsimp only [E];omega
  | last i =>
    rw [value_end,Middle.ending _ (show b+(u+b)≤E b u+(b-r)+i.val from by dsimp only [E];omega)]
    dsimp only [E];omega

private theorem new_value (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (i : Fin r) :
    (extend rb g t (markPos rb t u i)).val=D b u+i.val := value_mark rb g t i

private theorem old_mono {rb : r≤b} {t : Equiv.Perm (Fin b)} {i j k l}
    (left : Old rb t u i k) (right : Old rb t u j l) (ij : i<j) : k<l := by
  cases left <;> cases right <;> change (Fin.val _)<(Fin.val _) at ij ⊢ <;>
    dsimp only [original,extendedOld,blankPos,endPos,E,D] at ij ⊢ <;>
    first | omega | (apply Nat.add_lt_add_left;apply (rank_lt rb t _ _).mpr;exact Nat.lt_of_add_lt_add_left ij)

private theorem after_new {rb : r≤b} {t : Equiv.Perm (Fin b)} {i k} (old : Old rb t u i k)
    (x : Fin r) (xi : markPos rb t u x< i) : E b u≤k.val := by
  cases old <;> change (Fin.val _)<(Fin.val _) at xi <;>
    dsimp only [original,extendedOld,blankPos,markPos,endPos,E,D] at xi ⊢ <;> omega

private theorem separated {rb : r≤b} (t : Equiv.Perm (Fin b)) (ta : Avoids312 t)
    {i k} (old : Old rb t u i k) (x y : Fin r)
    (lo : markPos rb t u x< i) (hi : i<markPos rb t u y) : x<y := by
  cases old with
  | head j =>
    change b+(u+b)+(t (kept rb x)).val<j.val at lo
    have z : j.val<b+(u+b) := j.isLt
    omega
  | last j =>
    change (b+(u+b))+b+j.val<b+(u+b)+(t (kept rb y)).val at hi
    omega
  | blank j =>
    change b+(u+b)+(t (kept rb x)).val<b+(u+b)+(t (rest rb j)).val at lo
    change b+(u+b)+(t (rest rb j)).val<b+(u+b)+(t (kept rb y)).val at hi
    rcases lt_trichotomy x y with xy|eq|yx
    · exact xy
    · subst y;omega
    · exact False.elim (ta (kept rb y) (kept rb x) (rest rb j) yx
        (show x.val<r+j.val by omega) ⟨by omega,by omega⟩)

/-- The longer, explicitly constructed permutation still avoids 312.
Only the marked prefix's 231 condition is needed for this direction. -/
theorem extend_avoids312 {rb : r≤b} {g : Equiv.Perm (Fin u)} {t : Equiv.Perm (Fin b)}
    (ga : Avoids312 g) (ta : Avoids312 t) (prefixOk : Middle.Avoids231Prefix t r) :
    Avoids312 (extend rb g t) := by
  have oldGood := (Middle.frame_avoids_iff (b:=b) (directSum g t)).mpr ((avoid312_sum _ _).mpr ⟨ga,ta⟩)
  intro i j k ij jk bad
  change (extend rb g t j).val<(extend rb g t k).val ∧ (extend rb g t k).val<(extend rb g t i).val at bad
  rcases positions rb t i with ⟨x,ox⟩|⟨x,rfl⟩
  · rw [old_value g t ox] at bad
    have upper : ((Middle.frame b (directSum g t)) x).val<D b u := ((Middle.frame b (directSum g t)) x).isLt
    rcases positions rb t j with ⟨y,oy⟩|⟨y,rfl⟩
    · rcases positions rb t k with ⟨z,oz⟩|⟨z,rfl⟩
      · rw [old_value g t oy,old_value g t oz] at bad
        exact oldGood x y z (old_mono ox oy ij) (old_mono oy oz jk) bad
      · rw [new_value] at bad;omega
    · rw [new_value] at bad;omega
  · rw [new_value] at bad
    rcases positions rb t j with ⟨y,oy⟩|⟨y,rfl⟩
    · rcases positions rb t k with ⟨z,oz⟩|⟨z,rfl⟩
      · have yz := old_mono oy oz jk
        rw [old_value g t oy,old_value g t oz,Middle.ending _ (after_new oy x ij),
          Middle.ending _ (after_new oz x (ij.trans jk))] at bad
        omega
      · rw [new_value] at bad
        have := separated t ta oy x z ij jk
        omega
    · rw [new_value] at bad
      rcases positions rb t k with ⟨z,oz⟩|⟨z,rfl⟩
      · rw [old_value g t oz] at bad
        have upper : ((Middle.frame b (directSum g t)) z).val<D b u := ((Middle.frame b (directSum g t)) z).isLt
        omega
      · rw [new_value] at bad
        change E b u+(t (kept rb x)).val<E b u+(t (kept rb y)).val at ij
        change E b u+(t (kept rb y)).val<E b u+(t (kept rb z)).val at jk
        exact prefixOk (kept rb y) (kept rb z) (kept rb x) (show y.val<z.val by omega)
          (show z.val<x.val by omega) x.isLt ⟨by omega,by omega⟩

private def upperPosition (b u r : ℕ) (j : Fin (b+u)) : Fin (D b u+r) :=
  ⟨j.val,by have := j.isLt;dsimp [D,E];omega⟩
private def blockPosition (u r : ℕ) (j : Fin b) : Fin (D b u+r) :=
  ⟨b+u+j.val,by have := j.isLt;dsimp [D,E];omega⟩

private theorem in_head (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    {i : Fin (D b u+r)} (hi : i.val<E b u) :
    (extend rb g t i).val=(Middle.frame b (directSum g t) ⟨i.val,by dsimp [D,E] at *;omega⟩).val :=
  value_head rb g t ⟨i.val,hi⟩

private theorem square_top (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b+u)) :
    (extend rb g t (extend rb g t (upperPosition b u r i))).val=2*b+(Middle.testWord g t i).val := by
  let j := upperPosition b u r i
  have upper : j.val<E b u := by change i.val<b+(u+b);omega
  have v := in_head rb g t upper
  let h := Middle.squareIndex i
  change (extend rb g t j).val=(Middle.frame b (directSum g t) h).val at v
  have inside : (Middle.frame b (directSum g t) h).val<E b u := by
    have hv : h.val=i.val := rfl
    have iv := i.isLt
    by_cases inHead : i.val<b
    · rw [Middle.head _ (show h.val<b by omega)];dsimp only [E];omega
    · rw [Middle.mid _ (show b≤h.val by omega) (show h.val<b+(u+b) by omega),
        Middle.inLeft _ _ _ (show h.val-b<u by omega)]
      dsimp only [E];omega
  have outer := in_head rb g t (show (extend rb g t j).val<E b u by omega)
  have ii : (⟨(extend rb g t j).val,by dsimp only [D,E] at *;omega⟩ : Fin (D b u))=
      Middle.frame b (directSum g t) h := Fin.ext v
  rw [ii] at outer
  exact outer.trans (Middle.first_square g t i)

private theorem block_value (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin b) : (extend rb g t (blockPosition u r i)).val=E b u+(t i).val := by
  have initial := in_head rb g t (i:=blockPosition u r i)
    (show b+u+i.val<b+(u+b) by omega)
  rw [initial,Middle.mid _ (show b≤b+u+i.val by omega) (show b+u+i.val<b+(u+b) by omega),
    Middle.inRight _ _ _ (show u≤b+u+i.val-b by omega)]
  have eq : (⟨(blockPosition u r i).val-b-u,by change b+u+i.val-b-u<b;omega⟩ : Fin b)=i :=
    Fin.ext (show b+u+i.val-b-u=i.val by omega)
  rw [eq];dsimp only [E];omega

private theorem square_mark_block (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin r) :
    (extend rb g t (extend rb g t (blockPosition u r (kept rb i)))).val=D b u+i.val := by
  rw [show extend rb g t (blockPosition u r (kept rb i))=markPos rb t u i from Fin.ext (block_value _ _ _ _)]
  exact new_value _ _ _ _

private theorem square_blank_block (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b-r)) :
    (extend rb g t (extend rb g t (blockPosition u r (rest rb i)))).val=b-1-(rank rb t i).val := by
  rw [show extend rb g t (blockPosition u r (rest rb i))=blankPos rb t u i from Fin.ext (block_value _ _ _ _)]
  exact value_blank _ _ _ _

private theorem square_read_low (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    {i : Fin (D b u+r)} (hi : i.val<b) : (extend rb g t i).val=2*b-1-i.val := by
  rw [in_head rb g t (show i.val<E b u from by dsimp only [E];omega),Middle.head _ hi]

private theorem square_new (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin r) : (extend rb g t (extend rb g t (markPos rb t u i))).val=r-1-i.val := by
  rw [show extend rb g t (markPos rb t u i)=endPos b u i from Fin.ext (new_value _ _ _ _)]
  exact value_end _ _ _ _

private theorem square_low {rb : r≤b} {t : Equiv.Perm (Fin b)} (g : Equiv.Perm (Fin u))
    {i k} (old : Old rb t u i k) (lo : E b u≤k.val) :
    (extend rb g t (extend rb g t i)).val=b+(k.val-E b u) := by
  have val := old_value g t old
  rw [Middle.ending _ lo] at val
  have lim : k.val<(b+(u+b))+b := k.isLt
  dsimp only [E] at lo ⊢
  rw [square_read_low _ _ _ (by omega)]
  omega

private theorem square_parts (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (D b u+r)) :
    (∃ j : Fin (b+u), i.val=j.val ∧
      (extend rb g t (extend rb g t i)).val=2*b+(Middle.testWord g t j).val) ∨
    (∃ j : Fin r, i.val=b+u+j.val ∧ (extend rb g t (extend rb g t i)).val=D b u+j.val) ∨
    (∃ j : Fin (b-r), i.val=b+u+(r+j.val) ∧
      (extend rb g t (extend rb g t i)).val=b-1-(rank rb t j).val) ∨
    (∃ k, Old rb t u i k ∧ E b u≤ i.val ∧ E b u≤k.val ∧
      (extend rb g t (extend rb g t i)).val=b+(k.val-E b u)) ∨
    (∃ j : Fin r, i=markPos rb t u j ∧ E b u≤ i.val ∧
      (extend rb g t (extend rb g t i)).val=r-1-j.val) := by
  by_cases front : i.val<b+u
  · let k : Fin (b+u) := ⟨i.val,front⟩
    exact Or.inl ⟨k,rfl,square_top rb g t k⟩
  by_cases midrange : i.val<E b u
  · dsimp only [E] at midrange
    by_cases useMark : i.val<b+u+r
    · let k : Fin r := ⟨i.val-(b+u),by omega⟩
      have pos : i.val=b+u+k.val := by dsimp [k];omega
      exact Or.inr (Or.inl ⟨k,pos,(Fin.ext pos : i=blockPosition u r (kept rb k)) ▸ square_mark_block rb g t k⟩)
    · let k : Fin (b-r) := ⟨i.val-(b+u+r),by omega⟩
      have pos : i.val=b+u+(r+k.val) := by dsimp [k];omega
      exact Or.inr (Or.inr (Or.inl ⟨k,pos,
        (Fin.ext pos : i=blockPosition u r (rest rb k)) ▸ square_blank_block rb g t k⟩))
  · rcases positions rb t i with ⟨k,old⟩|⟨j,rfl⟩
    · have kbig : E b u≤k.val := by
        cases old <;> dsimp only [original,extendedOld,blankPos,endPos,E,D] at midrange ⊢ <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,old,by omega,kbig,square_low g old kbig⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,rfl,by omega,square_new rb g t j⟩)))

private theorem ranked_suffix_avoids {rb : r≤b} (t : Equiv.Perm (Fin b)) (ta : Avoids312 t) :
    Avoids312 (rank rb t) := by
  intro x y z xy yz bad
  exact ta _ _ _ (rest_mono rb xy) (rest_mono rb yz)
    ⟨(rank_lt rb t _ _).mp bad.1,(rank_lt rb t _ _).mp bad.2⟩

private theorem three_new {rb : r≤b} {g : Equiv.Perm (Fin u)} {t : Equiv.Perm (Fin b)}
    (avoid : Avoids312 (extend rb g t)) {i j k : Fin (D b u+r)} (ij : i<j) (jk : j<k)
    {x y z : Fin r} (ix : i=markPos rb t u x) (jy : j=markPos rb t u y) (kz : k=markPos rb t u z)
    (bad : y<z ∧ z<x) : False := by
  subst i;subst j;subst k
  apply avoid _ _ _ ij jk
  change (extend rb g t _).val<(extend rb g t _).val ∧ (extend rb g t _).val<(extend rb g t _).val
  rw [new_value,new_value,new_value]
  exact ⟨Nat.add_lt_add_left bad.1 _,Nat.add_lt_add_left bad.2 _⟩

set_option maxHeartbeats 3500000 in
/-- Sufficiency of the ending insertion on actual permutations. The
no-minimum condition is used to keep the original cut; its 231 condition
alone suffices to preserve both avoidance conditions. -/
theorem extend_good {rb : r≤b} {g : Equiv.Perm (Fin u)} {t : Equiv.Perm (Fin b)}
    (base : Good (Middle.frame b (directSum g t))) (prefixOk : Middle.Avoids231Prefix t r) :
    Good (extend rb g t) := by
  obtain ⟨ga,ta,test⟩ := (Middle.consecutive_ending_test g t).mp base
  have av := extend_avoids312 (rb:=rb) ga ta prefixOk
  refine ⟨av,?_⟩
  intro i j k ij jk bad
  have ib : i.val<j.val := ij
  have jb : j.val<k.val := jk
  change (extend rb g t (extend rb g t i)).val<(extend rb g t (extend rb g t k)).val ∧
    (extend rb g t (extend rb g t k)).val<(extend rb g t (extend rb g t j)).val at bad
  have eH : E b u=b+(u+b) := rfl
  have dH : D b u=E b u+b := rfl
  rcases square_parts rb g t i with ⟨x,ix,vx⟩|⟨x,ix,vx⟩|⟨x,ix,vx⟩|⟨x,ox,ix,hx,vx⟩|⟨x,mx,ix,vx⟩ <;>
    rcases square_parts rb g t j with ⟨y,jy,vy⟩|⟨y,jy,vy⟩|⟨y,jy,vy⟩|⟨y,oy,jy,hy,vy⟩|⟨y,my,jy,vy⟩ <;>
    rcases square_parts rb g t k with ⟨z,kz,vz⟩|⟨z,kz,vz⟩|⟨z,kz,vz⟩|⟨z,oz,kz,hz,vz⟩|⟨z,mz,kz,vz⟩
  all_goals have bx := x.isLt;have by' := y.isLt;have bz := z.isLt
  all_goals try have lx := (Middle.testWord g t x).isLt
  all_goals try have ly := (Middle.testWord g t y).isLt
  all_goals try have lz := (Middle.testWord g t z).isLt
  all_goals try have rx := (rank rb t x).isLt
  all_goals try have ry := (rank rb t y).isLt
  all_goals try have rz := (rank rb t z).isLt
  all_goals first | omega | exact test x y z (by omega) (by omega) ⟨by omega,by omega⟩
                  | exact ranked_suffix_avoids t ta x y z (by omega) (by omega) ⟨by omega,by omega⟩
                  | (have order := old_mono oy oz jk;change y.val<z.val at order;omega)
                  | (have order := separated t ta oy x z (mx ▸ ij) (mz ▸ jk);change x.val<z.val at order;omega)
                  | exact three_new av ij jk mx my mz ⟨by omega,by omega⟩

theorem extend_first {rb : r≤b} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (j : Fin (D b u+r)) (hj : j.val<b) :
    (extend rb g t j).val=2*b-1-j.val := square_read_low rb g t hj

/-- At the first tail slot the largest of the b retained low labels is
preserved precisely by omitting the least terminal rank from the markings. -/
theorem extend_cut {r b u : ℕ} (rb : r<b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (avoidZero : ∀ i : Fin b, i.val<r → (t i).val≠0)
    (j : Fin (D b u+r)) (cut : j.val=E b u) :
    (extend rb.le g t j).val=b-1 := by
  let v := t.symm (⟨0,by omega⟩ : Fin b)
  have tv : (t v).val=0 := congrArg Fin.val (t.apply_symm_apply _)
  have unmarked : r≤v.val := Nat.le_of_not_gt fun m => (avoidZero v m) tv
  let s : Fin (b-r) := ⟨v.val-r,by have := v.isLt;omega⟩
  have sid : rest rb.le s=v := Fin.ext (show r+(v.val-r)=v.val by omega)
  have zero : (rank rb.le t s).val=0 := by
    by_contra! nzero
    let z : Fin (b-r) := ⟨0,by omega⟩
    have lt : rank rb.le t ((rank rb.le t).symm z)<rank rb.le t s := by
      rw [(rank rb.le t).apply_symm_apply]
      exact Nat.pos_of_ne_zero nzero
    have lost := (rank_lt rb.le t _ _).mp lt
    rw [sid] at lost
    exact (Nat.not_lt_zero _) (tv ▸ (show (t _).val<(t v).val from lost))
  have idx : j=blankPos rb.le t u s := by
    apply Fin.ext
    change j.val=E b u+(t (rest rb.le s)).val
    rw [sid,tv,Nat.add_zero,cut]
  rw [idx]
  change insertedValue rb.le g t _=_
  rw [value_blank,zero,Nat.sub_zero]

private theorem zero_rank (t : Equiv.Perm (Fin b)) :
    ∀ i : Fin (b-0), (rank (Nat.zero_le b) t i).val=(t ⟨i.val,by have := i.isLt;omega⟩).val := by
  have eq : rank (Nat.zero_le b) t=t := by
    apply compare_ext
    intro i j
    simpa [rest] using rank_lt (Nat.zero_le b) t i j
  intro i
  rw [eq]
  rfl

theorem extend_zero (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) :
    extend (Nat.zero_le b) g t=Middle.frame b (directSum g t) := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  change insertedValue (Nat.zero_le b) g t i=_
  rcases input_cases (Nat.zero_le b) t i with ⟨k,rfl⟩|⟨k,_⟩|⟨k,rfl⟩|⟨k,_⟩
  · exact value_head _ _ _ _
  · exact Fin.elim0 k
  · rw [value_blank,zero_rank,Middle.ending _ (show b+(u+b)≤b+(u+b)+(t (rest (Nat.zero_le b) k)).val by omega)]
    simp [blankPos,rest]
    omega
  · exact Fin.elim0 k

theorem extend_last {rb : r≤b} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (j : Fin (D b u+r)) (last : j.val+1=D b u+r) :
    (extend rb g t j).val=0 := by
  cases r with
  | zero =>
    rw [extend_zero,Middle.ending _ (show b+(u+b)≤j.val from by dsimp only [D,E] at last;omega)]
    dsimp only [D,E] at last
    omega
  | succ r =>
    let k : Fin (r+1) := Fin.last r
    have e : j=endPos b u k := Fin.ext (show j.val=D b u+r by omega)
    rw [e]
    change insertedValue rb g t (endPos b u k)=0
    rw [value_end]
    change r+1-1-r=0
    omega

end Insert
#print axioms Insert.extend_avoids312
#print axioms Insert.extend_good
#print axioms Insert.extend_cut
#print axioms Insert.extend_last

def castDeck {m n : ℕ} (h : m=n) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) := h ▸ p

private theorem castDeck_val {m n : ℕ} (h : m=n) (p : Equiv.Perm (Fin m)) (j : Fin n) :
    (castDeck h p j).val=(p (Fin.cast h.symm j)).val := by cases h;rfl

private theorem castDeck_good {m n : ℕ} (h : m=n) (p : Equiv.Perm (Fin m)) :
    Good (castDeck h p) ↔ Good p := by cases h;rfl

namespace Ending
variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))}

theorem order_eligible (a : Ending p) (hg : Good p) (hl : p (Fin.last n)=0) :
    Middle.Eligible a.order a.r := by
  constructor
  · intro i j k ij jk kr bad
    let x : Fin a.r := ⟨i.val,by omega⟩
    let y : Fin a.r := ⟨j.val,by omega⟩
    let z : Fin a.r := ⟨k.val,kr⟩
    exact a.selected_order_avoids231 hg hl x y z ij jk bad
  · intro i ir
    exact (a.selected_order_nonzero hg hl ⟨i.val,ir⟩).ne'

/-- Every long even-first permutation equals its explicit extension from
its uniquely located shorter core. Conversely every qualifying core
and prefix produces an admissible extension by Insert.extend_good. -/
theorem reconstruct (a : Ending p) (hg : Good p) (hl : p (Fin.last n)=0)
    (long : (p 0).val+1 < 2*(n-(p 0).val)) :
    ∃ g : Equiv.Perm (Fin (a.cut.val-2*a.b)),
      Good (Middle.frame a.b (directSum g a.order)) ∧ Middle.Eligible a.order a.r ∧
      p=castDeck (show (a.b+((a.cut.val-2*a.b)+a.b)+a.b)+a.r=n+1 from by
        have := a.size_eq;have := a.cutLarge;omega) (Insert.extend a.short.le g a.order) := by
  obtain ⟨g,repr⟩ := a.reduced_middle_form hg hl long
  let u := a.cut.val-2*a.b
  have height : a.b+(u+a.b)=a.cut.val := by dsimp only [u];have := a.cutLarge;omega
  have rc : (a.b+(u+a.b)+a.b)=a.cut.val+a.b := by omega
  have ex : (a.b+(u+a.b)+a.b)+a.r=n+1 := by have := a.size_eq;omega
  let q := castDeck ex (Insert.extend a.short.le g a.order)
  have baseEq : a.reduced=castDeck rc (Middle.frame a.b (directSum g a.order)) := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [castDeck_val]
    exact repr i
  have base : Good (Middle.frame a.b (directSum g a.order)) :=
    (castDeck_good rc _).mp (baseEq ▸ a.reduced_good hg hl long)
  have eligible := a.order_eligible hg hl
  have qgood : Good q := (castDeck_good ex _).mpr (Insert.extend_good base eligible.1)
  have endq : q (Fin.last n)=0 := by
    apply Fin.ext
    rw [show q=castDeck ex (Insert.extend a.short.le g a.order) from rfl,castDeck_val]
    exact Insert.extend_last g a.order a.positive _ (show n+1 = (a.b+(u+a.b)+a.b)+a.r from ex.symm)
  have pre (j : Fin (n+1)) (hj : j<a.cut) : p j=q j := by
    apply Fin.ext
    rw [show q=castDeck ex (Insert.extend a.short.le g a.order) from rfl,castDeck_val]
    have h : j.val<a.cut.val := hj
    let k : Fin (a.cut.val+a.b) := ⟨j.val,by omega⟩
    have eq1 := a.reduced_head k (show j.val<a.cut.val from h)
    have got := repr k
    have newv := Insert.in_head a.short.le g a.order (i:=Fin.cast ex.symm j)
      (show j.val<a.b+(u+a.b) by omega)
    exact eq1.symm.trans (got.trans newv.symm)
  have zero : p 0=q 0 := pre 0 (show 0<a.cut.val by have := a.positive;have := a.cutLarge;omega)
  have qlong : (q 0).val+1<2*(n-(q 0).val) := zero ▸ long
  obtain ⟨z⟩ := has_ending qgood endq qlong
  have eqb : a.b=z.b := by have h := a.first;rw [zero] at h;have := z.first;omega
  have qcut : (q a.cut).val=a.b-1 := by
    rw [show q=castDeck ex (Insert.extend a.short.le g a.order) from rfl,castDeck_val]
    exact Insert.extend_cut a.short g a.order eligible.2 _ height.symm
  have eqcut : a.cut=z.cut := q.injective (Fin.ext (qcut.trans (by rw [eqb];exact z.cutValue.symm)))
  exact ⟨g,base,eligible,ending_unique a z hg qgood hl endq eqcut pre⟩

end Ending
#print axioms Ending.reconstruct

/-- The finite parameters for every component strictly beyond the
high-first corridor. All combinatorial tests involve only g, t and
their explicit middle word, each shorter than the full component. -/
structure LongCode (n : ℕ) where
  b : ℕ
  u : ℕ
  r : ℕ
  g : Equiv.Perm (Fin u)
  t : Equiv.Perm (Fin b)
  b_pos : 0<b
  r_short : r<b
  pastBoundary : 0<u+r
  size_eq : (b+(u+b)+b)+r=n+1
  firstAvoid : Avoids312 g
  terminalAvoid : Avoids312 t
  highAvoid : ∀ i j k : Fin (b+u), i<j → j<k →
    ¬(Middle.testWord g t i<Middle.testWord g t k ∧ Middle.testWord g t k<Middle.testWord g t j)
  eligible : Middle.Eligible t r

namespace LongCode

private theorem basis {n : ℕ} (c : LongCode n) : Good (Middle.frame c.b (directSum c.g c.t)) :=
  (Middle.consecutive_ending_test _ _).mpr ⟨c.firstAvoid,c.terminalAvoid,c.highAvoid⟩

noncomputable def realize {n : ℕ} (c : LongCode n) : HeadDeck n := by
  let p := castDeck c.size_eq (Insert.extend c.r_short.le c.g c.t)
  refine ⟨p,(castDeck_good _ _).mpr (Insert.extend_good c.basis c.eligible.1),Fin.ext ?_⟩
  change (castDeck c.size_eq _ (Fin.last n)).val=0
  rw [castDeck_val]
  exact Insert.extend_last _ _ c.b_pos _ c.size_eq.symm

private def cut {n : ℕ} (c : LongCode n) : Fin (n+1) :=
  ⟨c.b+(c.u+c.b),by have := c.size_eq;have := c.b_pos;omega⟩

private theorem first {n : ℕ} (c : LongCode n) : (c.realize.val 0).val+1=2*c.b := by
  change (castDeck c.size_eq _ 0).val+1=_
  rw [castDeck_val,Insert.extend_first c.g c.t _ c.b_pos]
  change 2*c.b-1-0+1=2*c.b
  have := c.b_pos
  omega

private theorem cut_read {n : ℕ} (c : LongCode n) : (c.realize.val c.cut).val=c.b-1 := by
  change (castDeck c.size_eq _ c.cut).val=_
  rw [castDeck_val]
  exact Insert.extend_cut c.r_short _ _ c.eligible.2 _ rfl

private theorem past {n : ℕ} (c : LongCode n) :
    (c.realize.val 0).val+1<2*(n-(c.realize.val 0).val) := by
  have := c.first;have := c.pastBoundary;have := c.size_eq;omega

private theorem cast_injective {m n : ℕ} (size : m=n) : Function.Injective (castDeck size) := by
  cases size
  exact fun _ _ e => e

private theorem inputs_determine {b u r : ℕ} (rb : r≤b) (g g' : Equiv.Perm (Fin u)) (t t' : Equiv.Perm (Fin b))
    (eq : Insert.extend rb g t=Insert.extend rb g' t') : g=g' ∧ t=t' := by
  apply Middle.block_injective
  apply Equiv.ext
  intro s
  let i : Fin ((b+(u+b)+b)+r) := ⟨b+s.val,by have := s.isLt;omega⟩
  have ht : i.val<Insert.E b u := show b+s.val<b+(u+b) by omega
  have vals := congrArg (fun p : Equiv.Perm (Fin ((b+(u+b)+b)+r)) => (p i).val) eq
  change (Insert.extend rb g t i).val=(Insert.extend rb g' t' i).val at vals
  rw [Insert.in_head _ _ _ ht,Insert.in_head _ _ _ ht] at vals
  change (Middle.frame b (directSum g t) (Middle.middleIndex b s)).val=
    (Middle.frame b (directSum g' t') (Middle.middleIndex b s)).val at vals
  rw [Middle.frame_mid_index,Middle.frame_mid_index] at vals
  exact Fin.ext (Nat.add_left_cancel vals)

theorem realize_injective (n : ℕ) : Function.Injective (realize (n:=n)) := by
  intro x y eq
  have decks := congrArg Subtype.val eq
  have val0 (j : Fin (n+1)) : x.realize.val j=y.realize.val j := by rw [decks]
  have firstX := x.first
  rw [val0] at firstX
  have eb : x.b=y.b := by have := y.first;omega
  have cutx := x.cut_read
  rw [val0] at cutx
  have equalCuts : x.cut=y.cut := y.realize.val.injective
    (Fin.ext (cutx.trans (by rw [eb];exact y.cut_read.symm)))
  have cv := congrArg Fin.val equalCuts
  change x.b+(x.u+x.b)=y.b+(y.u+y.b) at cv
  have eu : x.u=y.u := by omega
  have er : x.r=y.r := by have := x.size_eq;have := y.size_eq;omega
  cases x with
  | mk b u r g t bp rs past len ga ta qa ok =>
    cases y with
    | mk b' u' r' g' t' bp' rs' past' len' ga' ta' qa' ok' =>
      dsimp only at eb eu er
      subst b';subst u';subst r'
      change castDeck len (Insert.extend rs.le g t)=castDeck len (Insert.extend rs.le g' t') at decks
      obtain ⟨rfl,rfl⟩ := inputs_determine rs.le g g' t t' (cast_injective len decks)
      rfl

theorem realize_range {n : ℕ} (p : HeadDeck n) : (∃ c : LongCode n, c.realize=p) ↔
    (p.val 0).val+1<2*(n-(p.val 0).val) := by
  constructor
  · rintro ⟨c,rfl⟩
    exact c.past
  · intro long
    obtain ⟨a⟩ := has_ending p.property.1 p.property.2 long
    obtain ⟨g,base,eligible,eq⟩ := a.reconstruct p.property.1 p.property.2 long
    obtain ⟨ga,ta,qa⟩ := (Middle.consecutive_ending_test _ _).mp base
    have ax := a.first;have len := a.size_eq;have hc := a.cutLarge
    let c : LongCode n := ⟨a.b,a.cut.val-2*a.b,a.r,g,a.order,a.positive,a.short,by omega,
      by omega,ga,ta,qa,eligible⟩
    exact ⟨c,Subtype.ext eq.symm⟩

end LongCode
#print axioms LongCode.realize_injective
#print axioms LongCode.realize_range

def WeakHigh (n : ℕ) := {p : HeadDeck n // 2*(n-(p.val 0).val)≤(p.val 0).val+1}

private def weakHighEquiv (n : ℕ) :
    (Σ m : Fin ((n+1)/3+1), FirstClass (n+1) (n+1-m.val)) ≃ WeakHigh n where
  toFun v := ⟨⟨v.2.val,v.2.property.1,by
      obtain ⟨_,hl,_⟩ := v.2.property.2
      exact Fin.ext hl⟩,by
    obtain ⟨_,_,ha⟩ := v.2.property.2
    change (v.2.val 0).val+1=n+1-v.1.val at ha
    change 2*(n-(v.2.val 0).val)≤(v.2.val 0).val+1
    have := v.1.isLt
    omega⟩
  invFun v := ⟨⟨n-(v.val.val 0).val,by have := v.property;have := (v.val.val 0).isLt;omega⟩,
    v.val.val,v.val.property.1,by omega,congrArg Fin.val v.val.property.2,by
      change (v.val.val 0).val+1=n+1-(n-(v.val.val 0).val)
      have := (v.val.val 0).isLt;omega⟩
  left_inv := by
    rintro ⟨m,⟨p,hp,pos,hl,ha⟩⟩
    change (p 0).val+1=n+1-m.val at ha
    have := m.isLt
    have eq : n-(p 0).val=m.val := by omega
    cases m with | mk m hm =>
      change n-(p 0).val=m at eq
      subst m
      rfl
  right_inv _ := rfl

theorem weak_high_count (n : ℕ) : Nat.card (WeakHigh n)=2^((n+1)/3) := by
  classical
  let (m : Fin ((n+1)/3+1)) : Finite (FirstClass (n+1) (n+1-m.val)) := by unfold FirstClass;infer_instance
  rw [Nat.card_congr (weakHighEquiv n).symm,Nat.card_sigma]
  calc
    _ = ∑ m : Fin ((n+1)/3+1), 2^(m.val-1) := by
      apply Finset.sum_congr rfl
      intro m _
      have := m.isLt
      rw [high_first_count (by omega) (by omega) (by omega)]
      congr 1
      omega
    _ = _ := by rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 2^(j-1))];exact powers_sum _

/-- Exact counting reduction at every component size. The second term
uses the two shorter permutations and the three explicitly bounded lengths. -/
theorem exact_decomposition (n : ℕ) :
    Nat.card (HeadDeck n)=2^((n+1)/3)+Nat.card (LongCode n) := by
  classical
  let P := fun p : HeadDeck n => 2*(n-(p.val 0).val)≤(p.val 0).val+1
  let f (c : LongCode n) : {p : HeadDeck n // ¬P p} := ⟨c.realize,c.past.not_ge⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact LongCode.realize_injective n (congrArg Subtype.val eq)
    · intro p
      obtain ⟨c,eq⟩ := (LongCode.realize_range p.val).mpr (lt_of_not_ge p.property)
      exact ⟨c,Subtype.ext eq⟩
  let : Finite (LongCode n) := Finite.of_injective LongCode.realize (LongCode.realize_injective n)
  let : Finite (WeakHigh n) := by unfold WeakHigh;infer_instance
  let e : WeakHigh n ⊕ LongCode n ≃ HeadDeck n :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective f bij)).trans (Equiv.sumCompl P)
  rw [Nat.card_congr e.symm,Nat.card_sum,weak_high_count]

#print axioms exact_decomposition

/-- Admissible indices for the finite sum. Once b and r are given,
the other middle size is forced by the original deck size. -/
def Parameters (n : ℕ) := {v : (Σ b : Fin (n+1), Fin b.val) //
  3*v.1.val<n+1 ∧ 3*v.1.val+v.2.val≤n+1}

namespace Parameters
def half {n : ℕ} (v : Parameters n) : ℕ := v.val.1.val
def added {n : ℕ} (v : Parameters n) : ℕ := v.val.2.val
def middle {n : ℕ} (v : Parameters n) : ℕ := n+1-3*v.half-v.added
end Parameters

/-- Both permutations in this finite count are strictly shorter than
the original component. Each test is a classical subsequence test. -/
def PassingPairs (b u r : ℕ) := {z : Equiv.Perm (Fin u) × Equiv.Perm (Fin b) //
  Avoids312 z.1 ∧ Avoids312 z.2 ∧
  (∀ i j k : Fin (b+u), i<j → j<k →
    ¬(Middle.testWord z.1 z.2 i<Middle.testWord z.1 z.2 k ∧ Middle.testWord z.1 z.2 k<Middle.testWord z.1 z.2 j)) ∧
  Middle.Eligible z.2 r}

private def codeByParameters (n : ℕ) :
    (Σ v : Parameters n, PassingPairs v.half v.middle v.added) ≃ LongCode n where
  toFun z := by
    let b := z.1.half
    let u := z.1.middle
    let r := z.1.added
    have cut : 3*b<n+1 ∧ 3*b+r≤n+1 := z.1.property
    have rs : r<b := z.1.val.2.isLt
    have uv : u=n+1-3*b-r := rfl
    exact ⟨b,u,r,z.2.val.1,z.2.val.2,by omega,rs,by omega,by omega,z.2.property.1,
      z.2.property.2.1,z.2.property.2.2.1,z.2.property.2.2.2⟩
  invFun c := by
    have len := c.size_eq
    have past := c.pastBoundary
    let v : Parameters n := ⟨⟨⟨c.b,by omega⟩,⟨c.r,c.r_short⟩⟩,by change 3*c.b<n+1 ∧ 3*c.b+c.r≤n+1;omega⟩
    have eq : c.u=v.middle := show c.u=n+1-3*c.b-c.r by omega
    let z : PassingPairs c.b c.u c.r := ⟨(c.g,c.t),c.firstAvoid,c.terminalAvoid,c.highAvoid,c.eligible⟩
    exact ⟨v,eq ▸ z⟩
  left_inv := by
    rintro ⟨⟨⟨⟨b,bl⟩,⟨r,rs⟩⟩,test⟩,z⟩
    rfl
  right_inv := by
    rintro ⟨b,u,r,g,t,bp,rs,positive,len,ga,ta,hi,ok⟩
    have eq : u=n+1-3*b-r := by omega
    subst u
    rfl

instance (n : ℕ) : Fintype (Parameters n) := by unfold Parameters;infer_instance
instance (b u r : ℕ) : Finite (PassingPairs b u r) := by unfold PassingPairs;infer_instance

noncomputable def finiteHeadCount (n : ℕ) : ℕ := by
  classical
  exact 2^((n+1)/3) + ∑ v : Parameters n, Nat.card (PassingPairs v.half v.middle v.added)

theorem finite_head_count_correct (n : ℕ) : Nat.card (HeadDeck n)=finiteHeadCount n := by
  classical
  rw [exact_decomposition,Nat.card_congr (codeByParameters n).symm,Nat.card_sigma]
  rfl

/-- An exact all-size count on shorter pairs. Evaluation of the periodic
and two long-head families is the extra step to the published Lambert form. -/
theorem unrestricted_finite_pair_sum (n : ℕ) :
    Nat.card (GoodDeck (n+1))=∑ j : Fin (n+1),
      finiteHeadCount j.val*(if n=j.val then 1 else 2^(n-j.val-1)) := by
  rw [unrestricted_from_heads]
  simp only [finite_head_count_correct]

#print axioms unrestricted_finite_pair_sum

namespace Middle
variable {u b : ℕ}

private def start (u : ℕ) (i : Fin b) : Fin (u+b) := ⟨i.val,by omega⟩
private def offset (b : ℕ) (i : Fin u) : Fin (u+b) := ⟨b+i.val,by omega⟩
private def reverseSite (u : ℕ) (i : Fin b) : Fin (b+u) := ⟨b-1-i.val,by omega⟩

private theorem early_word (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (i : Fin b) :
    testWord g t (reverseSite u i)=directSum g t (start u i) := by
  rw [testWord,dif_pos (show (reverseSite u i).val<b from by change b-1-i.val<b;omega)]
  congr 1
  exact Fin.ext (show b-1-(b-1-i.val)=i.val by omega)

private theorem late_word (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (i : Fin u) :
    testWord g t (suffixInput b i)=directSum g t (offset b (g i)) := by
  rw [testWord,dif_neg (show ¬(suffixInput b i).val<b from by change ¬b+i.val<b;omega)]
  simp only [suffixInput,Nat.add_sub_cancel_left]
  rfl

private theorem word_cases (i : Fin (b+u)) :
    (∃ j : Fin b, i=reverseSite u j) ∨ (∃ j : Fin u, i=suffixInput b j) := by
  by_cases left : i.val<b
  · let j : Fin b := ⟨b-1-i.val,by omega⟩
    exact Or.inl ⟨j,Fin.ext (show i.val=b-1-(b-1-i.val) by omega)⟩
  · let j : Fin u := ⟨i.val-b,by have := i.isLt;omega⟩
    exact Or.inr ⟨j,Fin.ext (show i.val=b+(i.val-b) by omega)⟩

private theorem mid_zero {g : Equiv.Perm (Fin u)} {t : Equiv.Perm (Fin b)}
    {i : Fin b} (zero : (directSum g t (start u i)).val=0) (j : Fin u) :
    0<(directSum g t (offset b j)).val := by
  by_contra! ez
  have eq : offset b j=start u i := (directSum g t).injective (Fin.ext (by omega))
  have ev := congrArg Fin.val eq
  change b+j.val=i.val at ev
  omega

/-- Condition for the long middle whose first indecomposable block
contains its minimum among the initial b sites. Its two overlapping
standardized subwords coincide, and both components are layered. -/
theorem periodic_middle_test (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (bu : b≤u)
    (zero : ∃ i : Fin b, (directSum g t (start u i)).val=0) :
    Good (frame b (directSum g t)) ↔ Layered g ∧ Layered t ∧
      ∀ i j : Fin u, g i<g j ↔ directSum g t (offset b i)<directSum g t (offset b j) := by
  let s := directSum g t
  obtain ⟨z,z0⟩ := zero
  rw [consecutive_ending_test]
  constructor
  · rintro ⟨ga,ta,sq⟩
    have sm : StrictMono (fun i => s (offset b (g i))) := by
      intro i j ij
      have ne : s (offset b (g i)) ≠ s (offset b (g j)) := by
        intro eq
        have v := congrArg Fin.val (s.injective eq)
        change b+(g i).val=b+(g j).val at v
        exact ij.ne (g.injective (Fin.ext (by omega)))
      by_contra! neg
      apply sq (reverseSite u z) (suffixInput b i) (suffixInput b j)
        (show b-1-z.val<b+i.val by omega) (show b+i.val<b+j.val by omega)
      rw [early_word,late_word,late_word]
      exact ⟨show (directSum g t (start u z)).val<(directSum g t (offset b (g j))).val from
        z0 ▸ mid_zero z0 _,lt_of_le_of_ne neg ne.symm⟩
    have sa := (avoid312_sum g t).mpr ⟨ga,ta⟩
    have gl : Layered g := by
      refine ⟨ga,?_⟩
      intro i j k ij jk bad
      exact sa (offset b (g k)) (offset b (g i)) (offset b (g j))
        (Nat.add_lt_add_left (show (g k).val<(g i).val from bad.1) b)
        (Nat.add_lt_add_left (show (g i).val<(g j).val from bad.2) b)
        ⟨sm ij,sm jk⟩
    have invol := ((layered_iff_involution g).mp gl).2
    have matchOrder (i j : Fin u) : g i<g j ↔ s (offset b i)<s (offset b j) := by
      have e : s (offset b (g (g i)))<s (offset b (g (g j))) ↔ g i<g j := sm.lt_iff_lt
      simpa only [invol] using e.symm
    refine ⟨gl,⟨ta,?_⟩,matchOrder⟩
    intro i j k ij jk bad
    let lift (v : Fin b) : Fin u := ⟨u-b+v.val,by omega⟩
    have lv (v : Fin b) : s (offset b (lift v))=(t v).natAdd u := by
      have eq : offset b (lift v)=v.natAdd u := Fin.ext (show b+(u-b+v.val)=u+v.val by omega)
      rw [eq];exact directSum_right _ _ _
    have mt (v w : Fin b) : g (lift v)<g (lift w) ↔ t v<t w := by
      rw [matchOrder,lv,lv,Fin.natAdd_lt_natAdd_iff]
    exact gl.2 (lift i) (lift j) (lift k) (Nat.add_lt_add_left (show i.val<j.val from ij) _)
      (Nat.add_lt_add_left (show j.val<k.val from jk) _) ⟨(mt k i).mpr bad.1,(mt i j).mpr bad.2⟩
  · rintro ⟨gl,tl,matchOrder⟩
    have sa := (avoid312_sum g t).mpr ⟨gl.1,tl.1⟩
    have invol := ((layered_iff_involution g).mp gl).2
    have sm : StrictMono (fun i => directSum g t (offset b (g i))) := by
      intro i j ij
      apply (matchOrder (g i) (g j)).mp
      simpa only [invol] using ij
    have read (v : Fin b) : (directSum g t (start u v)).val=(g ⟨v.val,by omega⟩).val :=
      inLeft _ _ _ (show v.val<u by omega)
    refine ⟨gl.1,tl.1,?_⟩
    intro i j k ij jk bad
    rcases word_cases i with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases word_cases j with ⟨y,rfl⟩|⟨y,rfl⟩ <;>
      rcases word_cases k with ⟨z,rfl⟩|⟨z,rfl⟩ <;>
      simp only [early_word,late_word] at bad <;>
      change (Fin.val _)<(Fin.val _) at ij jk <;>
      dsimp only [reverseSite,suffixInput] at ij jk <;>
      first | omega | exact (sm (show y<z by omega)).not_gt bad.2
            | exact sa (start u y) (start u x) (offset b (g z)) (show y.val<x.val by omega)
                (show x.val<b+(g z).val by omega) bad
            | (change (directSum g t _).val<(directSum g t _).val ∧ (directSum g t _).val<(directSum g t _).val at bad;
               rw [read,read,read] at bad;
               exact gl.2 ⟨z.val,by omega⟩ ⟨y.val,by omega⟩ ⟨x.val,by omega⟩
                 (show z.val<y.val by omega) (show y.val<x.val by omega) bad)

end Middle
#print axioms Middle.periodic_middle_test
end SquareAvoids132
