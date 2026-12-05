import PermutationBridge
import CompositionMachine
import RationalTransfer

/-! An effective rational generating series for arbitrary finite lists of
classical-pattern tests on positive powers of all 312/321-avoiding permutations.
Hrishikesh Huilgolkar. -/

namespace PatternChains
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
open scoped BigOperators Matrix Polynomial PowerSeries

structure Test where
  length : ℕ
  power : ℕ
  pattern : Equiv.Perm (Fin length)

abbrev Tests (t : ℕ) := Fin t → Test
variable {t : ℕ} (T : Tests t)

def Passed {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ j, ¬ Contains (T j).pattern (π^(T j).power)

noncomputable def permutations (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter fun π => AB.Avoids312 π ∧ AB.Avoids321 π ∧ Passed T π

noncomputable def compositions (n : ℕ) : Finset (Composition n) := by
  classical exact Finset.univ.filter fun c => Passed T (AB.rotationSumComposition c)

theorem permutation_bijection (n : ℕ) : (permutations T n).card = (compositions T n).card := by
  classical
  have he : permutations T n = (compositions T n).image AB.rotationSumComposition := by
    ext π
    simp only [permutations, compositions, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨h₁,h₂,h⟩
      obtain ⟨c,rfl⟩ := (AB.avoids_312_321_iff_exists_rotationSumComposition π).mp ⟨h₁,h₂⟩
      exact ⟨c,h,rfl⟩
    · rintro ⟨c,h,rfl⟩
      obtain ⟨h₁,h₂⟩ := (AB.avoids_312_321_iff_exists_rotationSumComposition _).mpr ⟨c,rfl⟩
      exact ⟨h₁,h₂,h⟩
  rw [he, Finset.card_image_of_injective _ AB.rotationSumComposition_injective]

/-- A common saturation threshold. A sum makes it valid for the empty test family too. -/
def cutoff := 1 + ∑ j, ((T j).power + (T j).length)

private theorem below (j : Fin t) : (T j).power + (T j).length < cutoff T := by
  have h := Finset.single_le_sum (f := fun j : Fin t => (T j).power + (T j).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold cutoff
  omega

abbrev Profiles := (j : Fin t) → Profile (T j).length
abbrev State := CompositionMachine.MachineState (Profiles T) (cutoff T)

def step (b : Fin (cutoff T + 1)) (s : Profiles T) : Profiles T := fun j =>
  merge (T j).pattern false (rotationProfile (T j).pattern b.val (T j).power) (s j)

def baseProfile : Profiles T := fun j => increasingProfile (T j).pattern 0

def finish (s : Profiles T) : Bool := decide (∀ j, Finset.univ ∉ s j)
def start : State T := (baseProfile T, CompositionMachine.cap (cutoff T) 0)

private theorem clipped (j : Fin t) (d : ℕ) :
    rotationProfile (T j).pattern (min d (cutoff T)) (T j).power =
      rotationProfile (T j).pattern d (T j).power := by
  rcases le_total d (cutoff T) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have hh := below T j
    apply rotationProfile_stable <;> omega

theorem read_reverse (ds : List ℕ) (j : Fin t) :
    CompositionMachine.read (step T) (baseProfile T) ds.reverse j =
      runBlocks (T j).pattern (T j).power ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [CompositionMachine.read, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change merge _ false (rotationProfile _ (min d (cutoff T)) _) _ =
      merge _ false (rotationProfile _ d _) _
    rw [clipped]
    exact congrArg (merge (T j).pattern false (rotationProfile (T j).pattern d (T j).power)) ih

private theorem word_pass {n : ℕ} (c : Composition n) :
    finish T (CompositionMachine.read (step T) (baseProfile T) c.blocks.reverse) = true ↔
      Passed T (AB.rotationSumComposition c) := by
  unfold finish Passed
  rw [decide_eq_true_iff]
  simp only [read_reverse, composition_contains]

noncomputable def machineCount := CompositionMachine.count (step T) (finish T)

theorem exact_count (n : ℕ) : (permutations T n).card = machineCount T n (start T) := by
  classical
  rw [permutation_bijection]
  let accepted (ds : List ℕ) := finish T (CompositionMachine.read (step T) (baseProfile T) ds)
  have he :
      (compositions T n).image (fun c => c.blocks.reverse) =
        (CompositionMachine.pool n).filter (fun ds => accepted ds = true) := by
    ext ds
    simp only [Finset.mem_image, compositions, Finset.mem_filter, Finset.mem_univ, true_and,
      CompositionMachine.mem_pool]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨⟨fun d hd => c.blocks_pos (List.mem_reverse.mp hd), by simp⟩, (word_pass T c).mpr hc⟩
    · rintro ⟨⟨hp,hs⟩,ha⟩
      let c : Composition n := ⟨ds.reverse,fun hx => hp _ (List.mem_reverse.mp hx), by simpa using hs⟩
      have hh : c.blocks.reverse = ds := List.reverse_reverse _
      exact ⟨c,(word_pass T c).mp (hh ▸ ha),hh⟩
  have inj : Function.Injective (fun c : Composition n => c.blocks.reverse) := by
    intro c b h
    have hh : c.blocks = b.blocks := by simpa using congrArg List.reverse h
    cases c; cases b; congr
  rw [← Finset.card_image_of_injective _ inj, he, Finset.card_filter]
  unfold machineCount CompositionMachine.count
  apply Finset.sum_congr rfl
  intro ds _
  exact (CompositionMachine.score_closed (step T) (finish T) (baseProfile T) ds).symm

def more (s : State T) := CompositionMachine.extend s
def cut (s : State T) := CompositionMachine.close (step T) s

theorem machine_recurrence (n : ℕ) (s : State T) :
    machineCount T (n+1) s = machineCount T n (cut T s) + machineCount T n (more T s) :=
  CompositionMachine.count_step _ _ (by unfold cutoff; omega) n s

noncomputable def denominator : ℚ[X] := (RationalTransfer.system (cut T) (more T)).det
noncomputable def numerator : ℚ[X] :=
  ((RationalTransfer.system (cut T) (more T)).adjugate *ᵥ RationalTransfer.initial (machineCount T))
    (start T)

noncomputable def generatingSeries : ℚ⟦X⟧ :=
  PowerSeries.mk (fun n => ((permutations T n).card : ℚ))

/-- Coefficients on the left count actual permutations of Fin n, with actual
permutation powers. The polynomials on the right come entirely from the fixed tests. -/
theorem finite_pattern_chain_enumeration :
    (denominator T).eval 0 = 1 ∧
    RationalTransfer.inc (denominator T) * generatingSeries T = RationalTransfer.inc (numerator T) := by
  refine ⟨RationalTransfer.denominator_one _ _, ?_⟩
  have hseries : generatingSeries T = RationalTransfer.series (machineCount T) (start T) := by
    ext n
    simp [generatingSeries, RationalTransfer.series, exact_count]
  rw [hseries]
  exact RationalTransfer.determinant_formula _ _ _ (machine_recurrence T) (start T)

/-- Constant-coefficient relation for the permutation counts. Its length is
independent of the permutation size and the leading coefficient is one. -/
theorem scalar_recurrence (n : ℕ) (hp : (numerator T).natDegree < n)
    (hq : (denominator T).natDegree ≤ n) :
    ∑ j ∈ Finset.range ((denominator T).natDegree + 1),
      (denominator T).coeff j * ((permutations T (n-j)).card : ℚ) = 0 := by
  have h := congrArg (PowerSeries.coeff n) (finite_pattern_chain_enumeration T).2
  change PowerSeries.coeff n ((denominator T : ℚ⟦X⟧) * generatingSeries T) =
    PowerSeries.coeff n (numerator T : ℚ⟦X⟧) at h
  simp only [PowerSeries.coeff_mul, Polynomial.coeff_coe, generatingSeries,
    PowerSeries.coeff_mk, Polynomial.coeff_eq_zero_of_natDegree_lt hp] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (by omega : (denominator T).natDegree+1 ≤ n+1)) ?_) h
  intro j _ hj
  have hj' : (denominator T).natDegree < j := by simpa using hj
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hj']

end PatternChains

#print axioms PatternChains.composition_contains
#print axioms PatternChains.finite_pattern_chain_enumeration
#print axioms PatternChains.scalar_recurrence
