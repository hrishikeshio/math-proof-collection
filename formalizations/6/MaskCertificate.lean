import FiniteMaskBridge
import BitBlockReversal

/-! A proof-producing checker for the already reported finite coefficients.
Each certificate block contains distinct increasing binary mask identifiers.
Only positive witness orbits are used, so an incomplete certificate still
gives a true lower bound. -/

namespace CyclicEndpoints.Fold.Certificate
open Equiv CutBlocks

def next (t u v i : ℕ) : ℕ :=
  let j := mirror t u (mirror t v i)
  if j=t then 0 else j+1

def visited (t u v : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | r+1,i => 2^i ||| visited t u v r (next t u v i)

abbrev step (t u v : ℕ) := finRotate (t+1) * perm (cutMask t u) * perm (cutMask t v)

theorem next_spec (t u v : ℕ) (i : Fin (t+1)) : next t u v i.val = (step t u v i).val := by
  unfold next
  rw [mirror_spec t v i,mirror_spec t u]
  change (if _ then _ else _) = (finRotate (t+1) _).val
  rw [coe_finRotate]
  congr 1
  apply propext
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

theorem visited_sound (t u v r : ℕ) (i j : Fin (t+1))
    (hit : (visited t u v r i.val).testBit j.val) : (step t u v).SameCycle i j := by
  induction r generalizing i with
  | zero => simp [visited] at hit
  | succ r ih =>
    simp only [visited,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hit
    rcases hit with h|h
    · exact (Fin.ext h).sameCycle _
    · rw [next_spec] at h
      exact (ih _ h).of_apply_left

def accepted (t code : ℕ) : Bool :=
  let u := code / 2^t
  let v := code % 2^t
  decide (u < 2^t) && (u &&& v == 0) && (visited t u v (t+1) 0 == 2^(t+1)-1)

def accepted_diagram (t id : ℕ) (good : accepted t id=true) : MaskDiagram t := by
  let u := id/2^t
  let v := id%2^t
  have conditions : (u < 2^t ∧ u &&& v=0) ∧ visited t u v (t+1) 0=2^(t+1)-1 := by
    simpa [accepted,u,v] using good
  refine ⟨⟨cutMask t u,cutMask t v⟩,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro d hu hv
    have U := (Finset.mem_filter.mp hu).2
    have V := (Finset.mem_filter.mp hv).2
    have bad := congrArg (fun x : ℕ => x.testBit d.val) conditions.1.2
    simp [Nat.testBit_and,U,V] at bad
  · have all (j : Fin (t+1)) : (step t u v).SameCycle 0 j := by
      apply visited_sound (r:=t+1)
      change (visited t u v (t+1) 0).testBit j.val=true
      rw [conditions.2]
      simp [Nat.testBit_two_pow_sub_one,j.isLt]
    exact fun i j => (all i).symm.trans (all j)

def goodSet (t bound : ℕ) := (Finset.range bound).filter (fun id => accepted t id=true)
def count (t bound : ℕ) := (goodSet t bound).card

theorem count_le (t b : ℕ) : count t b ≤ Fintype.card (MaskDiagram t) := by
  let f (z : ↥(goodSet t b)) := accepted_diagram t z.val (Finset.mem_filter.mp z.property).2
  have inj : Function.Injective f := by
    intro i j eq
    have bound (z : ↥(goodSet t b)) : z.val/2^t < 2^t := by
      have g := (Finset.mem_filter.mp z.property).2
      simp [accepted] at g
      exact g.1.1
    have hu := congrArg (fun h : MaskDiagram t => h.val.1) eq
    have hv := congrArg (fun h : MaskDiagram t => h.val.2) eq
    have a := mask_injective (bound i) (bound j) hu
    have b' := mask_injective (Nat.mod_lt i.val (by positivity : 0<2^t))
      (Nat.mod_lt j.val (by positivity : 0<2^t)) hv
    apply Subtype.ext
    have fi := Nat.mod_add_div i.val (2^t)
    have fj := Nat.mod_add_div j.val (2^t)
    rw [a,b',fj] at fi
    exact fi.symm
  simpa [count] using Fintype.card_le_of_injective _ inj

theorem count_mono (t : ℕ) : Monotone (count t) := by
  intro i j ij
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono ij))

private theorem count_step (t id : ℕ) (g : accepted t id=true) :
    count t (id+1) = count t id+1 := by
  unfold count goodSet
  simp [Finset.range_add_one,Finset.filter_insert,g]

/-- The integers packed into one natural number use exactly 2t binary bits
per entry. Their strict order proves distinctness across every accepted pair. -/
def checkChunk (t bound : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,lo,_ => decide (lo≤bound)
  | n+1,lo,data =>
    let code := data % (2^(2*t))
    decide (lo ≤ code) && accepted t code && checkChunk t bound n (code+1) (data / 2^(2*t))

theorem chunk_sound {t bound n lo data : ℕ} (check : checkChunk t bound n lo data=true) :
    count t lo+n ≤ count t bound := by
  induction n generalizing lo data with
  | zero => exact (Nat.add_zero _ ▸ count_mono t (of_decide_eq_true check))
  | succ n ih =>
    let code := data%(2^(2*t))
    have c : (lo ≤ code ∧ accepted t code=true) ∧
        checkChunk t bound n (code+1) (data/2^(2*t))=true := by simpa [checkChunk,code] using check
    have h := ih c.2
    have a := count_mono t c.1.1
    have stepN := count_step t code c.1.2
    omega

theorem append_bounds {a b c m n : ℕ} (l : a+m≤b) (r : b+n≤c) : a+(m+n)≤c := by omega

theorem final_bound {t hi n : ℕ} (g : count t 0+n≤count t hi) : n ≤ h (t+1) := by
  have lo := (count_le t hi).trans (mask_card_le t)
  omega

end CyclicEndpoints.Fold.Certificate

#print axioms CyclicEndpoints.Fold.Certificate.final_bound
