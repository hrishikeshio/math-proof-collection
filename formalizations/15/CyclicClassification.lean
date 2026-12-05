import CyclicDescents
import CycleCoordinates

/-! Rotation of Cellini's cyclic descent sets. The permutation class is the
actual conjugacy class in the symmetric group. -/
noncomputable section
namespace CyclicDescents
open Equiv Equiv.Perm Finset

def next {k : ℕ} (i : Fin (k+1)) : Fin (k+1) :=
  if h : i.val+1 < k+1 then ⟨i.val+1,h⟩ else 0
@[simp] theorem next_last (k : ℕ) : next (Fin.last k)=0 := by simp [next]
theorem next_val {k : ℕ} {i : Fin (k+1)} (h : i.val < k) :
    (next i).val=i.val+1 := by simp [next,show i.val+1 < k+1 by omega]
theorem next_ne {k : ℕ} (hk : 0 < k) (i : Fin (k+1)) : next i≠i := by
  by_cases h : i.val < k
  · intro he; have := next_val h; rw [he] at this; omega
  · have he : i=Fin.last k := Fin.ext (by simp; omega)
    rw [he,next_last]; intro h'; have := congrArg Fin.val h'; simp at this; omega

def cdes {k : ℕ} (p : Perm (Fin (k+1))) : Finset (Fin (k+1)) :=
  univ.filter fun i => p (next i) < p i
@[simp] theorem mem_cdes {k : ℕ} (p : Perm (Fin (k+1))) (i : Fin (k+1)) :
    i∈cdes p ↔ p (next i) < p i := by simp [cdes]

/-- Shifting every descent of any representative one place clockwise produces
the descents of another representative of the same conjugacy class. -/
def rotationsClosed {k : ℕ} (p : Perm (Fin (k+1))) : Prop :=
  ∀ q, IsConj p q → ∃ t, IsConj p t ∧ ∀ i, next i∈cdes t ↔ i∈cdes q

private theorem transfer {k : ℕ} (hk : 0 < k) {q t : Perm (Fin (k+1))}
    (hh : ∀ i, next i∈cdes t ↔ i∈cdes q) {i : Fin (k+1)} (hi : q i < q (next i)) :
    t (next i) < t (next (next i)) := by
  have hn : ¬t (next (next i)) < t (next i) := by
    intro he
    exact hi.not_gt ((mem_cdes _ _).mp ((hh _).mp ((mem_cdes _ _).mpr he)))
  exact lt_of_le_of_ne (le_of_not_gt hn) (fun h => next_ne hk _ (t.injective h.symm))

private theorem interval_rise {k a b : ℕ} (p : Perm (Fin (k+1)))
    (hs : ∀ i : Fin (k+1), a ≤ i.val → i.val+1 < b → i.val < k → p i < p (next i))
    (x y : Fin (k+1)) (hxy : x.val < y.val) (ha : a ≤ x.val) (hb : y.val < b) :
    p x < p y := by
  let z : Fin (k+1) := ⟨y.val-1,by omega⟩
  have hzy : z.val+1=y.val := by dsimp [z]; omega
  have hzk : z.val < k := by omega
  have hz : next z=y := Fin.ext ((next_val hzk).trans hzy)
  have hstep := hs z (by omega) (by omega) hzk
  rw [hz] at hstep
  by_cases he : x=z
  · simpa only [he] using hstep
  · exact (interval_rise p hs x z (by have := Fin.val_ne_of_ne he; omega) ha (by omega)).trans hstep
termination_by y.val
decreasing_by omega

private theorem same_cycle_count {n : ℕ} {p t : Perm (Fin n)} (h : IsConj p t) :
    p.cycleFactorsFinset.card=t.cycleFactorsFinset.card := by
  have he := congrArg Multiset.card (isConj_iff_cycleType_eq.mp h)
  simpa only [Finset.card,cycleType_def,Multiset.card_map] using he

private theorem move_exists {k : ℕ} (p : Perm (Fin (k+1))) (hf : ∀ x, p x≠x) :
    0 < p.cycleFactorsFinset.card := Finset.card_pos.mpr ⟨_,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (hf 0))⟩

/-- For every fixed-point-free cycle type, one rotation of the canonical
representative would force a longer increasing subsequence than its cycles allow. -/
theorem not_closed_without_fixed_points {k : ℕ} (hk : 0 < k) (p : Perm (Fin (k+1)))
    (hf : ∀ x, p x≠x) : ¬rotationsClosed p := by
  intro h
  let q := canonical p false
  obtain ⟨t,ht,hh⟩ := h q (canonical_conjugate _ _)
  let L := k+1-p.cycleFactorsFinset.card
  have hc := move_exists p hf
  have hcard : p.cycleFactorsFinset.card ≤ k+1 := by
    rw [←card_marks]; simpa using Finset.card_le_univ (marks p)
  have hL : L ≤ k := by dsimp [L]; omega
  let last : Fin (k+1) := ⟨L,by omega⟩
  have hstep (i : Fin (k+1)) (_ : 0 ≤ i.val) (his : i.val+1 < L+1) (hik : i.val < k) :
      t i < t (next i) := by
    by_cases hi : i=0
    · subst i
      simpa only [next_last] using transfer hk hh (i:=Fin.last k) (by simpa [q] using canonical_seam p hf)
    · let z : Fin (k+1) := ⟨i.val-1,by omega⟩
      have hip : i.val≠0 := fun he => hi (Fin.ext he)
      have hz : z.val+1=i.val := by dsimp [z]; omega
      have he : next z=i := Fin.ext ((next_val (by omega)).trans hz)
      have hu : q z < q (next z) := by
        rw [he]
        exact canonical_prefix p false (show z.val < L by omega) (show i.val < L by omega)
          (show z.val < i.val by omega)
      simpa only [he] using transfer hk hh hu
  have hinc : StrictMonoOn t (Finset.Iic last) := by
    intro x hx y hy hxy
    have hy' : y.val ≤ L := (Finset.mem_Iic.mp hy : y ≤ last)
    exact interval_rise t hstep x y hxy (Nat.zero_le _) (by omega)
  have hb := increasing_length_bound hinc
  rw [Fin.card_Iic,Fintype.card_fin,←same_cycle_count ht] at hb
  change L+1+p.cycleFactorsFinset.card ≤ k+1 at hb
  dsimp [L] at hb; omega

#print axioms not_closed_without_fixed_points

private theorem conj_fixed {n : ℕ} {p t : Perm (Fin n)} (h : IsConj p t) {w : Fin n}
    (hw : p w=w) : ∃ j, t j=j := by
  obtain ⟨e,rfl⟩ := isConj_iff.mp h
  exact ⟨e w,by simp [mul_apply,hw]⟩

/-- With at least two moving cycles, rotating the canonical representative
would require an ascent across a fixed point that separates every cycle. -/
theorem not_closed_with_fixed_point_and_two_cycles {k : ℕ} (hk : 0 < k)
    (p : Perm (Fin (k+1))) {w : Fin (k+1)} (hw : p w=w)
    (hcycles : 2 ≤ p.cycleFactorsFinset.card) : ¬rotationsClosed p := by
  intro H
  let q := canonical p true
  obtain ⟨t,ht,hh⟩ := H q (canonical_conjugate _ _)
  obtain ⟨j,hj⟩ := conj_fixed ht hw
  have hmw : w∉marks p := fun h => (mem_marks.mp h).1 hw
  have hproper : marks p ⊂ univ := Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.2 ⟨w,mem_univ _,hmw⟩
  have hcard := Finset.card_lt_card hproper
  rw [card_marks,card_univ,Fintype.card_fin] at hcard
  let L := k+1-p.cycleFactorsFinset.card
  have hL : 1 ≤ L ∧ L < k := by dsimp [L]; omega
  let lo : Fin (k+1) := ⟨1,by omega⟩
  let hi : Fin (k+1) := ⟨L,by omega⟩
  let S := Finset.Icc lo hi
  have hcardS : S.card+t.cycleFactorsFinset.card=Fintype.card (Fin (k+1)) := by
    simp only [S,Fin.card_Icc,lo,hi,Fintype.card_fin,←same_cycle_count ht]; dsimp [L]; omega
  have hstep (i : Fin (k+1)) (hil : 1 ≤ i.val) (hih : i.val+1 < L+1) (hik : i.val < k) :
      t i<t (next i) := by
    let z : Fin (k+1) := ⟨i.val-1,by omega⟩
    have hz : z.val+1=i.val := by dsimp [z]; omega
    have he : next z=i := Fin.ext ((next_val (by omega)).trans hz)
    have hu : q z<q (next z) := by
      rw [he]
      exact canonical_prefix p true (show z.val < L by omega) (show i.val < L by omega)
        (show z.val < i.val by omega)
    simpa only [he] using transfer hk hh hu
  have hinc : StrictMonoOn t S := by
    intro x hx y hy hxy
    have ha : lo ≤ x := (Finset.mem_Icc.mp hx).1
    have hb : y ≤ hi := (Finset.mem_Icc.mp hy).2
    exact interval_rise (a:=1) (b:=L+1) t hstep x y hxy (show 1 ≤ x.val from ha)
      (by change y.val ≤ L at hb; omega)
  have hjS := fixed_in_maximum hinc hcardS hj
  obtain ⟨jlo,jhi⟩ := Finset.mem_Icc.mp hjS
  change 1 ≤ j.val at jlo
  change j.val ≤ L at jhi
  have hz : (0 : Fin (k+1)) < j := by change 0 < j.val; omega
  have hl : ¬Fin.last k < j := (Fin.le_last _).not_gt
  have h₁ := (fixed_point_separates hinc hcardS hj 0).2 hz
  have h₂ : ¬t (Fin.last k) < j := fun h => hl ((fixed_point_separates hinc hcardS hj _).1 h)
  let a : Fin (k+1) := ⟨k-1,by omega⟩
  have hav : a.val=k-1 := rfl
  have hal : next a=Fin.last k := Fin.ext (by rw [next_val (by omega),hav]; simp; omega)
  have hbefore : q a < q (next a) := by
    rw [hal]
    exact canonical_suffix p (show L ≤ a.val by omega) (show L ≤ k by omega)
      (show a.val < k by omega)
  have hseam := transfer hk hh hbefore
  rw [hal,next_last] at hseam
  exact h₂ (hseam.trans h₁)

theorem not_closed_two_cycles {k : ℕ} (hk : 0 < k) (p : Perm (Fin (k+1)))
    (hcycles : 2 ≤ p.cycleFactorsFinset.card) : ¬rotationsClosed p := by
  by_cases h : ∃ w, p w=w
  · obtain ⟨w,hw⟩ := h
    exact not_closed_with_fixed_point_and_two_cycles hk p hw hcycles
  · exact not_closed_without_fixed_points hk p (fun w hw => h ⟨w,hw⟩)

#print axioms not_closed_two_cycles

theorem identity_not_closed {k : ℕ} (hk : 0 < k) :
    ¬rotationsClosed (1 : Perm (Fin (k+1))) := by
  intro H
  obtain ⟨t,ht,hh⟩ := H 1 (IsConj.refl 1)
  obtain ⟨e,he⟩ := isConj_iff.mp ht
  have he' : t=1 := by simpa using he.symm
  rw [he'] at hh
  have hlast : Fin.last k ∈ cdes (1 : Perm (Fin (k+1))) := by
    rw [mem_cdes,next_last]; exact hk
  have hz := (hh (Fin.last k)).2 hlast
  rw [next_last,mem_cdes] at hz
  exact (Fin.not_lt_zero _ hz)

private theorem fixed_pair_conjugate {k : ℕ} {p t : Perm (Fin (k+1))} (ht : IsConj p t)
    {x y : Fin (k+1)} (hx : p x=x) (hy : p y=y) (hne : x≠y) :
    ∃ u v, t u=u ∧ t v=v ∧ u≠v := by
  obtain ⟨e,rfl⟩ := isConj_iff.mp ht
  exact ⟨e x,e y,by simp [mul_apply,hx],by simp [mul_apply,hy],e.injective.ne hne⟩

/-- The previously known single moving cycle case with at least two fixed points.
The rotated increasing tail cannot keep more than one position fixed. -/
theorem one_cycle_two_fixed {k : ℕ} (hk : 2 ≤ k) (p : Perm (Fin (k+1)))
    (hcount : p.cycleFactorsFinset.card=1) {x y : Fin (k+1)} (hx : p x=x) (hy : p y=y)
    (hne : x≠y) : ¬rotationsClosed p := by
  intro H
  let q := canonical p true
  obtain ⟨t,ht,h₁⟩ := H q (canonical_conjugate _ _)
  obtain ⟨u,hu,h₂⟩ := H t ht
  have hk' : 0 < k := by omega
  have step (i : Fin (k+1)) (hi : 2 ≤ i.val) : u i<u (next i) := by
    let a : Fin (k+1) := ⟨i.val-2,by omega⟩
    have hav : a.val+2=i.val := by dsimp [a]; omega
    have hak : a.val < k := by omega
    have hbv := next_val hak
    have hbk : (next a).val < k := by omega
    have he : next (next a)=i := Fin.ext ((next_val hbk).trans (by omega))
    have hh : q a < q (next a) := by
      apply canonical_prefix p true
      · change a.val < k+1-p.cycleFactorsFinset.card; omega
      · change (next a).val < k+1-p.cycleFactorsFinset.card; omega
      · change a.val < (next a).val; omega
    simpa only [he] using transfer hk' h₂ (transfer hk' h₁ hh)
  have hseam : u (Fin.last k) < u 0 := by simpa using step (Fin.last k) hk
  have only (z : Fin (k+1)) (hz : u z=z) : z.val=1 := by
    by_cases h0 : z=0
    · subst z; rw [hz] at hseam; exact (Fin.not_lt_zero _ hseam).elim
    by_contra hn
    have h1 : 2 ≤ z.val := by
      have hn0 : z.val ≠ 0 := fun he => h0 (Fin.ext he)
      omega
    let S := Finset.Ici z
    have hmon : MonotoneOn u S := by
      apply StrictMonoOn.monotoneOn
      intro a ha b hb hab
      have hza : z ≤ a := Finset.mem_Ici.mp ha
      exact interval_rise (a:=2) (b:=k+1) u (fun i hi _ _ => step i hi) a b hab
        (by change z.val ≤ a.val at hza; omega) b.isLt
    have hzS : z∈S := Finset.mem_Ici.mpr le_rfl
    have imageS (w : S) : u w∈S := Finset.mem_Ici.mpr (by
      rw [←hz]; exact hmon hzS w.prop (Finset.mem_Ici.mp w.prop))
    let f : S → S := fun w => ⟨u w,imageS w⟩
    have hsurj := Finite.surjective_of_injective
      (show Function.Injective f from fun a b he => Subtype.ext (u.injective (congrArg Subtype.val he)))
    have hlS : Fin.last k∈S := Finset.mem_Ici.mpr (Fin.le_last _)
    have hmem : u 0∈S := Finset.mem_Ici.mpr ((Finset.mem_Ici.mp (imageS ⟨_,hlS⟩)).trans hseam.le)
    obtain ⟨w,hw⟩ := hsurj ⟨u 0,hmem⟩
    have hw0 : (w:Fin (k+1))=0 := u.injective (congrArg Subtype.val hw)
    have hw' : z ≤ (w:Fin (k+1)) := Finset.mem_Ici.mp w.prop
    rw [hw0] at hw'; change z.val ≤ 0 at hw'; omega
  obtain ⟨a,b,ha,hb,hab⟩ := fixed_pair_conjugate hu hx hy hne
  exact hab (Fin.ext ((only _ ha).trans (only _ hb).symm))

#print axioms one_cycle_two_fixed
end CyclicDescents
