import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! # Interior peaks in two shuffles of a specified cycle

Author: Hrishikesh Huilgolkar.

This is a partial formalization. It proves the peak-set specialization of the
two-copy descent formula in Adin, Elizalde, Gessel and Roichman,
“Shuffles of permutations in cycle form”, Lemma 4.1,
https://arxiv.org/html/2611.15723v1#S4 .
The published descent formula is an explicit hypothesis in the final theorem.
An index of a descent or peak is one-based. Reproduce inside the pinned
Mathlib project with `lake env lean /path/to/CycleShufflePeaks.lean`. -/

namespace CycleShufflePeaks

open Finset

/-- A set of one-based descent positions determines its interior peaks. -/
def peaks (t : Finset ℕ) := t.filter (fun i => 1 < i ∧ i - 1 ∉ t)

/-- The exact-descent coefficients of the doubled-alphabet correction. -/
def correction (e a t : Finset ℕ) : ℤ :=
  if t ∩ e = a then (-1 : ℤ) ^ (t \ e).card else 0

private theorem corr_insert {e a t : Finset ℕ} {j : ℕ}
    (he : j ∉ e) (ht : j ∉ t) :
    correction e a (insert j t) = -correction e a t := by
  have hi : insert j t ∩ e = t ∩ e := by ext; simp; grind
  have hs : insert j t \ e = insert j (t \ e) := by ext; simp; grind
  have hj : j ∉ t \ e := by simp [ht]
  unfold correction
  rw [hi, hs, card_insert_of_notMem hj, pow_succ]
  split <;> simp

private theorem sum_cancel_insert (s : Finset ℕ) (f : Finset ℕ → ℤ) (j : ℕ)
    (hj : j ∈ s) (hp : ∀ t ⊆ s.erase j, f (insert j t) = -f t) :
    ∑ t ∈ s.powerset, f t = 0 := by
  conv_lhs => rw [← insert_erase hj]
  rw [sum_powerset_insert (notMem_erase j s), ← sum_add_distrib]
  apply sum_eq_zero
  intro t ht
  rw [hp t (mem_powerset.mp ht), add_neg_cancel]

/-- In the monomial basis these signed coefficients give precisely the
indicator of the cuts which include all required even cuts and have no odd cuts. -/
theorem correction_zeta (e a s : Finset ℕ) :
    ∑ t ∈ s.powerset, correction e a t = if a ⊆ s ∧ s ⊆ e then 1 else 0 := by
  by_cases h : s ⊆ e
  · have ht (t : Finset ℕ) (h' : t ∈ s.powerset) :
        correction e a t = if t = a then 1 else 0 := by
      have hte := (mem_powerset.mp h').trans h
      simp [correction, inter_eq_left.mpr hte, sdiff_eq_empty_iff_subset.mpr hte]
    rw [sum_congr rfl ht]
    simp [h, mem_powerset]
  · obtain ⟨j,hj,hje⟩ := not_subset.mp h
    simp only [h, and_false, if_false]
    exact sum_cancel_insert s _ j hj fun t ht =>
      corr_insert hje (fun htj => notMem_erase j s (ht htj))

private theorem eq_of_zeta (u : Finset ℕ) (v w : Finset ℕ → ℤ)
    (hz : ∀ s ⊆ u, ∑ t ∈ s.powerset, v t = ∑ t ∈ s.powerset, w t)
    (s : Finset ℕ) (hs : s ⊆ u) : v s = w s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hm : s ∈ s.powerset := mem_powerset.mpr (Subset.rfl)
    have he : ∑ t ∈ s.powerset.erase s, v t = ∑ t ∈ s.powerset.erase s, w t := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hne, ht⟩ := mem_erase.mp ht
      have ht' := mem_powerset.mp ht
      exact ih t (lt_of_le_of_ne ht' hne) (ht'.trans hs)
    have ha := hz s hs
    rw [← sum_erase_add _ _ hm, ← sum_erase_add _ _ hm, he] at ha
    exact add_left_cancel ha

private theorem peaks_insert {t : Finset ℕ} {j : ℕ}
    (hleft : j ≤ 1 ∨ j-1 ∈ t) (hright : j+1 ∉ t) :
    peaks (insert j t) = peaks t := by
  ext i
  simp only [peaks, mem_filter, mem_insert]
  by_cases h : i = j
  · subst i
    rcases hleft with h | h
    · have : ¬ 1 < j := by omega
      simp [this]
    · simp [h]
  · by_cases h' : i-1 = j
    · by_cases hi : 1 < i
      · have hij : i = j+1 := by omega
        simp [hij, hright]
      · simp [h, hi]
    · simp [h, h']

/-- A correction cancels on each individual peak set. The odd cut after
the final prescribed even descent can be toggled. -/
theorem correction_peak_sum (u e a p : Finset ℕ) (j : ℕ) (hu : j ∈ u)
    (he : j ∉ e) (hl : j ≤ 1 ∨ j-1 ∈ a)
    (hr : j+1 ∈ e ∨ j+1 ∉ u) (ha : j+1 ∉ a) :
    (∑ t ∈ u.powerset, if peaks t = p then correction e a t else 0) = 0 := by
  apply sum_cancel_insert u _ j hu
  intro t ht
  have htu := ht.trans (erase_subset j u)
  have htj : j ∉ t := fun h => notMem_erase j u (ht h)
  have hc := corr_insert (a := a) he htj
  by_cases hta : t ∩ e = a
  · have hl' : j ≤ 1 ∨ j-1 ∈ t := hl.imp_right fun hx =>
      mem_of_mem_inter_left (hta ▸ hx)
    have hr' : j+1 ∉ t := by
      intro hx
      rcases hr with h | h
      · exact ha (hta ▸ mem_inter.mpr ⟨hx,h⟩)
      · exact h (htu hx)
    rw [peaks_insert hl' hr', hc]
    split <;> simp
  · have hz : correction e a t = 0 := by simp [correction, hta]
    simp [hc, hz]

def cuts (n : ℕ) := Finset.Ico 1 n
def evenCuts (n : ℕ) := (cuts (2*n)).filter (fun j => j % 2 = 0)

/-- The half-count consequence, stated for the exact descent distributions.
The hypothesis is the monomial-coefficient statement of AEGR Lemma 4.1. -/
theorem peak_distribution (n : ℕ) (hn : 0 < n) (a p : Finset ℕ)
    (ha : a ⊆ evenCuts n) (cyc ord : Finset ℕ → ℤ)
    (hAEGR : ∀ s ⊆ cuts (2*n),
      ∑ t ∈ s.powerset, (2 * cyc t - ord t) =
      if a ⊆ s ∧ s ⊆ evenCuts n then 1 else 0) :
    2 * (∑ t ∈ (cuts (2*n)).powerset, if peaks t = p then cyc t else 0) =
        ∑ t ∈ (cuts (2*n)).powerset, if peaks t = p then ord t else 0 := by
  classical
  let m := (insert 0 a).max' (by simp)
  have hm : m = 0 ∨ m ∈ a := mem_insert.mp (max'_mem _ _)
  have hm' : m < 2*n ∧ m%2 = 0 := by
    rcases hm with h | h
    · simp [h]; omega
    · have hh := mem_filter.mp (ha h)
      exact ⟨(mem_Ico.mp hh.1).2, hh.2⟩
  have hmax : ∀ i ∈ a, i ≤ m := fun i hi => le_max' _ _ (mem_insert_of_mem hi)
  have hmem : m+1 ∈ cuts (2*n) := mem_Ico.mpr (by omega)
  have he : m+1 ∉ evenCuts n := by
    intro h
    have := (mem_filter.mp h).2
    omega
  have hl : m+1 ≤ 1 ∨ m+1-1 ∈ a := by simpa using hm
  have hr : m+1+1 ∈ evenCuts n ∨ m+1+1 ∉ cuts (2*n) := by
    by_cases h : m+1+1 ∈ cuts (2*n)
    · exact Or.inl (mem_filter.mpr ⟨h, by omega⟩)
    · exact Or.inr h
  have hafter : m+1+1 ∉ a := by
    intro h
    have := hmax _ h
    omega
  have hcorr (t : Finset ℕ) (ht : t ⊆ cuts (2*n)) :
      2 * cyc t - ord t = correction (evenCuts n) a t :=
    eq_of_zeta (cuts (2*n)) _ _ (fun s hs => (hAEGR s hs).trans
      (correction_zeta _ _ s).symm) t ht
  have hzero := correction_peak_sum (cuts (2*n)) (evenCuts n) a p (m+1)
    hmem he hl hr hafter
  rw [← sub_eq_zero, mul_sum, ← sum_sub_distrib]
  convert hzero using 1
  apply sum_congr rfl
  intro t ht
  split_ifs <;> simp [hcorr t (mem_powerset.mp ht)]

open Equiv
open scoped Classical

def entry {n : ℕ} (π : Perm (Fin n)) (k : ℕ) : ℕ := if h : k < n then π ⟨k,h⟩ else 0
def descents {n : ℕ} (π : Perm (Fin n)) :=
  (cuts n).filter (fun i => entry π i < entry π (i-1))

/-- Identity shuffles have increasing positions for the labels of each block. -/
def isShuffle {n : ℕ} (u : Perm (Fin (n+n))) : Prop :=
  StrictMono (fun i : Fin n => u.symm (i.castAdd n)) ∧
  StrictMono (fun i : Fin n => u.symm (i.natAdd n))

def twoBlocks {n : ℕ} (σ : Perm (Fin n)) : Perm (Fin (n+n)) :=
  (finSumFinEquiv.symm.trans (σ.sumCongr σ)).trans finSumFinEquiv

noncomputable def ordinary {n : ℕ} (σ : Perm (Fin n)) : Finset (Perm (Fin (n+n))) :=
  (univ.filter isShuffle).image fun u => u.trans (twoBlocks σ)

noncomputable def byCycle {n : ℕ} (σ : Perm (Fin n)) : Finset (Perm (Fin (n+n))) :=
  (univ.filter isShuffle).image fun u => (u.trans (twoBlocks σ)).trans u.symm

def doubledDescents {n : ℕ} (σ : Perm (Fin n)) := (descents σ).image (fun i => 2*i)

private theorem doubles_even {n : ℕ} (σ : Perm (Fin n)) : doubledDescents σ ⊆ evenCuts n := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨hlt,hgt⟩ := mem_Ico.mp (mem_filter.mp hi).1
  exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), by omega⟩

private theorem sum_descent_fibers {n : ℕ} (x : Finset (Perm (Fin n))) (u : Finset ℕ)
    (hu : ∀ π ∈ x, descents π ⊆ u) (P : Finset ℕ → Prop) [DecidablePred P] :
    (∑ t ∈ u.powerset, if P t then ((x.filter (fun π => descents π = t)).card : ℤ) else 0)
     = ((x.filter (fun π => P (descents π))).card : ℤ) := by
  classical
  have hf (t : Finset ℕ) :
      (if P t then ((x.filter (fun π => descents π = t)).card : ℤ) else 0)
       = ∑ π ∈ x, if descents π = t ∧ P t then (1:ℤ) else 0 := by
    by_cases h : P t
    · simp [h]
    · simp [h]
  simp_rw [hf]
  rw [sum_comm]
  have hs (π : Perm (Fin n)) (hπ : π ∈ x) :
      (∑ t ∈ u.powerset, if descents π = t ∧ P t then (1:ℤ) else 0) =
       if P (descents π) then 1 else 0 := by
    rw [sum_eq_single (descents π)]
    · simp
    · intro s hs hne
      simp [Ne.symm hne]
    · intro hn
      exact False.elim (hn (mem_powerset.mpr (hu π hπ)))
  rw [sum_congr rfl hs]
  simp

/-- The monomial-coefficient form of Lemma 4.1 of AEGR. The source proves
this when σ is an n-cycle. It is stated only in terms of actual permutations. -/
def SourceDescentIdentity {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ s ⊆ cuts (2*n),
    2 * (((byCycle σ).filter (fun π => descents π ⊆ s)).card : ℤ) -
        (((ordinary σ).filter (fun π => descents π ⊆ s)).card : ℤ)
      = if doubledDescents σ ⊆ s ∧ s ⊆ evenCuts n then 1 else 0

private theorem count_below {n : ℕ} (x : Finset (Perm (Fin n))) (s : Finset ℕ) :
    (∑ t ∈ s.powerset, ((x.filter (fun π => descents π = t)).card : ℤ)) =
    ((x.filter (fun π => descents π ⊆ s)).card : ℤ) := by
  let y := x.filter (fun π => descents π ⊆ s)
  have hp : ∀ π ∈ y, descents π ⊆ s := fun π h => (mem_filter.mp h).2
  have hs (t : Finset ℕ) (ht : t ∈ s.powerset) :
      x.filter (fun π => descents π = t) = y.filter (fun π => descents π = t) := by
    ext π
    simp only [y, mem_filter]
    constructor
    · rintro ⟨hm, rfl⟩
      exact ⟨⟨hm, mem_powerset.mp ht⟩, rfl⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  have h := sum_descent_fibers y s hp (fun _ => True)
  simpa [y, sum_congr rfl (fun t ht => congrArg (fun l : Finset (Perm (Fin n)) => (l.card : ℤ))
    (hs t ht))] using h

/-- Every prescribed interior peak set has twice as many ordinary shuffled
permutations as shuffled-by-cycle ones, given AEGR's published descent identity. -/
theorem half_count_of_source {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n))
    (hAEGR : SourceDescentIdentity σ) (p : Finset ℕ) :
    2 * ((byCycle σ).filter (fun π => peaks (descents π) = p)).card =
        ((ordinary σ).filter (fun π => peaks (descents π) = p)).card := by
  classical
  let c := fun t => (((byCycle σ).filter (fun π => descents π = t)).card : ℤ)
  let o := fun t => (((ordinary σ).filter (fun π => descents π = t)).card : ℤ)
  have hd (s : Finset ℕ) (hs : s ⊆ cuts (2*n)) :
      (∑ t ∈ s.powerset, (2*c t - o t)) =
      if doubledDescents σ ⊆ s ∧ s ⊆ evenCuts n then 1 else 0 := by
    simp only [c, o, sum_sub_distrib, ← mul_sum, count_below]
    exact hAEGR s hs
  have hu (π : Perm (Fin (n+n))) : descents π ⊆ cuts (2*n) := by
    rw [two_mul]
    exact filter_subset _ _
  have h := peak_distribution n hn (doubledDescents σ) p (doubles_even σ) c o hd
  have h' := (congrArg (fun z : ℤ => 2*z)
    (sum_descent_fibers (byCycle σ) _ (fun π _ => hu π) (fun t => peaks t = p))).symm.trans
    (h.trans (sum_descent_fibers (ordinary σ) _ (fun π _ => hu π) (fun t => peaks t = p)))
  exact_mod_cast h'

end CycleShufflePeaks

#print axioms CycleShufflePeaks.half_count_of_source
