import Mathlib

/-! # The individual stretched-exponential rate for permutations avoiding 12–34

Hrishikesh Huilgolkar. `SeparatedRises.Asymptotic.stretched_limit` gives the
logarithmic equivalent at every length. `SeparatedRises.Taylor.scaled_actual`
identifies the shorter logarithmic recurrence with the actual counts.
These results formalize the stretched-exponential base in Conjecture 14.
-/

/-! # The generating function for permutations avoiding 12–34

Hrishikesh Huilgolkar. This file proves the exact generating function and
its real singular equivalent for the actual counts in Bevan, Cheon and Kitaev,
Naturally labelled posets and permutations avoiding 12-34, European Journal
of Combinatorics 126 (2025), 104117, doi:10.1016/j.ejc.2024.104117.
These are partial formal results toward their Conjecture 14. Its individual
coefficient equivalent requires a further extraction argument.
-/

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


end SeparatedRises

/-!
# Uniform ranks and the two-rise probability

Hrishikesh Huilgolkar. We prove the equiprobability of the order chambers of
independent uniform points of the unit interval. Thus probabilities of rank
events for genuine continuous draws equal their permutation counts divided
by the factorial, for every sample size.
-/

namespace SeparatedRises.Uniform
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped unitInterval ENNReal

def chamber {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n → I) :=
  {x | StrictMono (x ∘ p.symm)}

private lemma measurable_chamber {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurableSet (chamber p) := by
  have eq : chamber p = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i<j),
      {x : Fin n → I | x (p.symm i)<x (p.symm j)} := by
    ext x
    simp only [mem_iInter,mem_ofPred_eq,chamber]
    rfl
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

private lemma chambers_disjoint (n : ℕ) :
    Pairwise (fun p q : Equiv.Perm (Fin n) => Disjoint (chamber p) (chamber q)) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro x hx hy
  change StrictMono (x ∘ p.symm) at hx
  change StrictMono (x ∘ q.symm) at hy
  have hinj : Function.Injective x := by
    intro i j hij
    have e := hx.injective (a₁:=p i) (a₂:=p j) (by simpa using hij)
    exact p.injective e
  have eq := Tuple.unique_monotone hx.monotone hy.monotone
  apply hpq
  have hinv : p.symm=q.symm := Equiv.ext fun i => hinj (congrFun eq i)
  exact congrArg Equiv.symm hinv

private lemma all_chambers {n : ℕ} {x : Fin n → I} (hx : Function.Injective x) :
    x ∈ ⋃ p : Equiv.Perm (Fin n),chamber p := by
  apply mem_iUnion.mpr
  refine ⟨(Tuple.sort x).symm,?_⟩
  exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

private lemma ae_injective (n : ℕ) : ∀ᵐ x : Fin n → I, Function.Injective x := by
  let μ : Measure (Fin n → I) := volume
  have ind : iIndepFun (fun i (x : Fin n → I) => x i) μ :=
    iIndepFun_pi (μ:=fun _ : Fin n => volume) (X:=fun _ => id) (fun _ => aemeasurable_id)
  have pair (i j : Fin n) (hij : i≠j) : ∀ᵐ x : Fin n → I ∂μ, x i≠x j := by
    let f := fun x : Fin n → I => (x i,x j)
    let D : Set (I×I) := {v | v.1=v.2}
    have hd : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have hmap : μ.map f = (volume : Measure I).prod volume := by
      have e := (ind.indepFun hij).map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
      exact e.trans (congrArg₂ Measure.prod ((measurePreserving_eval (fun _ : Fin n => volume) i).map_eq)
        ((measurePreserving_eval (fun _ : Fin n => volume) j).map_eq))
    have hz : (volume : Measure I).prod volume D=0 := by
      rw [Measure.prod_apply hd]
      have h (x : I) : Prod.mk x ⁻¹' D={x} := by ext y; exact eq_comm
      simp [h]
    rw [ae_iff]
    simp only [not_not]
    change μ (f ⁻¹' D)=0
    rw [←Measure.map_apply (show Measurable f by fun_prop) hd,hmap,hz]
  have all : ∀ᵐ x : Fin n → I ∂μ, ∀ i j : Fin n,i≠j → x i≠x j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i=j
    · simp [h]
    · exact (pair i j h).mono fun x hx _ => hx
  filter_upwards [all] with x hx
  intro i j h
  by_contra hij
  exact hx i j hij h

private lemma same_volume {n : ℕ} (p : Equiv.Perm (Fin n)) :
    volume (chamber p) = volume (chamber (Equiv.refl (Fin n))) := by
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin n => I) p
  have e : chamber p = F ⁻¹' chamber (Equiv.refl (Fin n)) := by
    ext x
    have he : F x = x ∘ p.symm := by
      funext i
      obtain ⟨i,rfl⟩ := p.surjective i
      simp [F,MeasurableEquiv.piCongrLeft_apply_apply]
    simp [chamber,he]
  rw [e]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin n => I) p).measure_preimage
    (measurable_chamber _).nullMeasurableSet

private theorem mass_total (n : ℕ) :
    (n.factorial : ℝ≥0∞) * volume (chamber (Equiv.refl (Fin n)))=1 := by
  have full : (⋃ p : Equiv.Perm (Fin n), chamber p) =ᵐ[volume] (univ : Set (Fin n → I)) := by
    filter_upwards [ae_injective n] with x hx
    exact propext ⟨fun _ => trivial,fun _ => all_chambers hx⟩
  have vol := measure_congr full
  rw [measure_iUnion (chambers_disjoint n) (fun p => measurable_chamber p),
    measure_univ,tsum_fintype] at vol
  simpa [same_volume,Fintype.card_perm,nsmul_eq_mul] using vol

noncomputable def event (n : ℕ) : Set (Fin n → I) :=
  ⋃ p : {p : Equiv.Perm (Fin n) // Avoids p}, chamber p.val

/-- Under independent uniform samples the chance of the avoiding rank event
equals the avoidance count divided by n factorial. -/
theorem event_probability (n : ℕ) :
    volume (event n) = (count n : ℝ≥0∞) / n.factorial := by
  classical
  have disj : Pairwise (fun p q : {p : Equiv.Perm (Fin n) // Avoids p} =>
      Disjoint (chamber p.val) (chamber q.val)) :=
    fun _ _ h => chambers_disjoint n (fun eq => h (Subtype.ext eq))
  have hp : (n.factorial:ℝ≥0∞)≠0 := by exact_mod_cast n.factorial_ne_zero
  have hm := mass_total n
  have hc : volume (chamber (Equiv.refl (Fin n)))=(n.factorial:ℝ≥0∞)⁻¹ := by
    apply ENNReal.eq_inv_of_mul_eq_one_left
    simpa [mul_comm] using hm
  rw [event,measure_iUnion disj (fun p => measurable_chamber _),tsum_fintype]
  simp [same_volume,hc,count,Nat.card_eq_fintype_card,nsmul_eq_mul,div_eq_mul_inv]

def lowIn {α : Type*} [LinearOrder α] (v : α) : List α → Prop
  | x :: y :: w => (y<x ∧ x<v) ∨ lowIn v (y::w)
  | _ => False

def badIn {α : Type*} [LinearOrder α] : List α → Prop
  | x :: y :: w => (y<x ∧ lowIn y w) ∨ badIn (y::w)
  | _ => False

private lemma low_transport {α β : Type*} [LinearOrder α] [LinearOrder β]
    (g : α → β) (hg : StrictMono g) (v : α) (w : List α) :
    lowIn (g v) (w.map g) ↔ lowIn v w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y w _ ih =>
    simpa only [List.map_cons,lowIn,hg.lt_iff_lt] using
      (or_congr_right (a := y<x ∧ x<v) (ih y))

private lemma bad_transport {α β : Type*} [LinearOrder α] [LinearOrder β]
    (g : α → β) (hg : StrictMono g) (w : List α) :
    badIn (w.map g) ↔ badIn w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y w _ ih =>
    simpa only [List.map_cons,badIn,hg.lt_iff_lt,low_transport g hg] using
      (or_congr_right (a := y<x ∧ lowIn y w) (ih y))

private lemma low_nat (v : ℕ) (w : List ℕ) : lowIn v w ↔ low v w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y w _ ih =>
    exact or_congr_right (a:=y<x ∧ x<v) (ih y)

private lemma bad_nat (w : List ℕ) : badIn w ↔ bad w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y w _ ih =>
    exact or_congr (and_congr_right (fun _ => low_nat y w)) (ih y)

/-- Avoidance directly in the continuous observations, using two disjoint
adjacent rises, independently of the rank permutation. -/
def sampleAvoids {n : ℕ} (x : Fin n → I) : Prop := ¬badIn (List.ofFn x).reverse

private lemma chamber_avoidance {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n → I)
    (hx : x∈chamber p) : sampleAvoids x ↔ Avoids p := by
  let w := (List.ofFn (fun i => p i)).reverse
  have h1 := bad_transport (x ∘ p.symm) hx w
  have h2 := bad_transport (fun i : Fin n => i.val) Fin.val_strictMono w
  simp only [w,List.map_reverse,List.map_ofFn,Function.comp_assoc,Equiv.symm_comp_self,
    Function.comp_id] at h1 h2
  exact not_congr (h1.trans (h2.symm.trans (bad_nat _)))

/-- The probability of two-rise avoidance in n independent continuous uniform draws. -/
theorem continuous_avoidance_probability (n : ℕ) :
    volume {x : Fin n → I | sampleAvoids x} = (count n : ℝ≥0∞) / n.factorial := by
  rw [←event_probability]
  apply measure_congr
  filter_upwards [ae_injective n] with x hx
  apply propext
  obtain ⟨p,hp⟩ := mem_iUnion.mp (all_chambers hx)
  constructor
  · intro good
    exact mem_iUnion.mpr ⟨⟨p,(chamber_avoidance p x hp).mp good⟩,hp⟩
  · intro good
    obtain ⟨q,hq⟩ := mem_iUnion.mp good
    exact (chamber_avoidance q.val x hq).mpr q.property


/-- Lowest upper endpoint of any rise, defaulting to the upper end of the
unit interval when no adjacent rise has occurred. -/
def threshold : List I → I
  | x :: y :: w => if y<x then min x (threshold (y::w)) else threshold (y::w)
  | _ => 1

def update (t y x : I) := if y<x then min x t else t
def allowed (t y x : I) := y≤t ∨ x≤y
instance (t y x : I) : Decidable (allowed t y x) := by unfold allowed; infer_instance

def run (t y : I) : List I → Prop
  | [] => True
  | x::w => allowed t y x ∧ run (update t y x) x w

private lemma small_iff (b : I) (w : List I) : lowIn b w ↔ threshold w<b := by
  induction w using List.twoStepInduction with
  | nil => simpa [lowIn,threshold] using (show b≤1 from b.property.2)
  | singleton => simpa [lowIn,threshold] using (show b≤1 from b.property.2)
  | cons_cons x y w _ ih =>
    by_cases h : y<x <;> simp [lowIn,threshold,h,ih]

private lemma history_step (x : I) (w : List I) :
    (¬badIn (x::w) ↔ ¬badIn w ∧ allowed (threshold w) (w.headD 1) x) ∧
    threshold (x::w)=update (threshold w) (w.headD 1) x := by
  cases w with
  | nil =>
    simp [badIn,threshold,allowed,update]
    exact le_of_lt
  | cons y w =>
    have e : lowIn y (y::w) ↔ lowIn y w := by cases w <;> simp [lowIn]
    have ht := e.symm.trans (small_iff y (y::w))
    simp only [badIn,List.headD_cons,threshold,update,allowed,ht,not_or,not_and_or,not_lt]
    tauto

private lemma history_complete (w hist : List I) :
    ¬badIn (w.reverse++hist) ↔ ¬badIn hist ∧ run (threshold hist) (hist.headD 1) w := by
  induction w generalizing hist with
  | nil => simp [run]
  | cons x w ih =>
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
      ih,run,(history_step x hist).1,(history_step x hist).2,List.headD_cons,and_assoc]

def continuation (n : ℕ) (t y : I) : ℝ≥0∞ :=
  volume {x : Fin n → I | run t y (List.ofFn x)}

theorem count_by_continuation (n : ℕ) :
    continuation n 1 1 = (count n : ℝ≥0∞)/n.factorial := by
  rw [←continuous_avoidance_probability,continuation]
  congr 1
  ext x
  have h := history_complete (List.ofFn x) []
  change run 1 1 (List.ofFn x) ↔ ¬badIn (List.ofFn x).reverse
  simpa only [List.append_nil,badIn,not_false_eq_true,true_and,threshold,List.headD_nil] using h.symm

private lemma measurable_run_list {Ω : Type*} [MeasurableSpace Ω] (w : List (Ω → I))
    (hw : ∀ f ∈ w,Measurable f) {t y : Ω → I} (ht : Measurable t) (hy : Measurable y) :
    MeasurableSet {s | run (t s) (y s) (w.map (fun f => f s))} := by
  induction w generalizing t y with
  | nil => simp [run]
  | cons x w ih =>
    have hx := hw x (by simp)
    have ha : MeasurableSet {s | allowed (t s) (y s) (x s)} :=
      (measurableSet_le (α:=I) hy ht).union (measurableSet_le (α:=I) hx hy)
    have hu : Measurable (fun s => update (t s) (y s) (x s)) :=
      (hx.min ht).ite (measurableSet_lt hy hx) ht
    exact ha.inter (ih (fun f hf => hw f (by simp [hf])) hu hx)

private lemma measurable_run_fn {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin n → Ω → I) (hX : ∀i,Measurable (X i)) {t y : Ω → I}
    (ht : Measurable t) (hy : Measurable y) :
    MeasurableSet {s | run (t s) (y s) (List.ofFn (fun i => X i s))} := by
  have e := measurable_run_list (List.ofFn X)
    (by intro f hf; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf; exact hX i) ht hy
  simpa [List.map_ofFn,Function.comp_def] using e

@[simp] theorem continuation_zero (t y : I) : continuation 0 t y=1 := by
  simp [continuation,run]

/-- Conditioning on the next independent sample gives the exact one-dimensional
integral recurrence, including the case where the last value is the threshold. -/
theorem continuation_succ (n : ℕ) (t y : I) :
    continuation (n+1) t y =
      ∫⁻ x : I, if allowed t y x then continuation n (update t y x) x else 0 := by
  let D : Set (I × (Fin n → I)) := {v | allowed t y v.1 ∧
      run (update t y v.1) v.1 (List.ofFn v.2)}
  have hD : MeasurableSet D := by
    have ha : MeasurableSet {v : I × (Fin n → I) | allowed t y v.1} :=
      (measurableSet_le (α:=I) measurable_const measurable_const).union
        (measurableSet_le (α:=I) measurable_fst measurable_const)
    apply ha.inter
    apply measurable_run_fn (fun (i : Fin n) (v : I × (Fin n → I)) => v.2 i)
      (fun i => (measurable_pi_apply i).comp measurable_snd) _ measurable_fst
    exact (measurable_fst.min measurable_const).ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  let F := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => I) (0 : Fin (n+1))
  have h : {x : Fin (n+1) → I | run t y (List.ofFn x)} = F ⁻¹' D := by
    ext x
    simp only [List.ofFn_succ,run,Set.mem_ofPred_eq,Set.mem_preimage,D,F]
    change (allowed t y (x 0) ∧ run (update t y (x 0)) (x 0) _) ↔
      (allowed t y (x 0) ∧ run (update t y (x 0)) (x 0) (List.ofFn (fun i => x ((0 : Fin (n+1)).succAbove i))))
    simp [Fin.zero_succAbove]
  rw [continuation,h,(volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => I) 0).measure_preimage
    hD.nullMeasurableSet]
  change (volume : Measure I).prod volume D = _
  rw [Measure.prod_apply hD]
  apply lintegral_congr
  intro x
  by_cases hx : allowed t y x <;> simp [D,continuation,hx]

end
end SeparatedRises.Uniform

/-!
# A resolvent for the exact separated-rises permutation counts

Hrishikesh Huilgolkar. The ordinary generating series of continuation
probabilities is the unique bounded nonnegative solution of the one-step
integral equation at any real parameter between zero and one. This gives a
criterion for identifying a proposed closed form with the actual counts.
-/

namespace SeparatedRises.Resolvent
noncomputable section
open MeasureTheory Filter
open SeparatedRises.Uniform
open scoped unitInterval ENNReal Topology

abbrev State := I × I

def gate (f : State → ℝ≥0∞) (s : State) (x : I) : ℝ≥0∞ :=
  if allowed s.1 s.2 x then f (update s.1 s.2 x,x) else 0

def step (f : State → ℝ≥0∞) (s : State) := ∫⁻ x : I, gate f s x

private lemma measurable_gate {f : State → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : State × I => gate f p.1 p.2) := by
  have ht : Measurable (fun p : State × I => p.1.1) := measurable_fst.comp measurable_fst
  have hy : Measurable (fun p : State × I => p.1.2) := measurable_snd.comp measurable_fst
  have hx : Measurable (fun p : State × I => p.2) := measurable_snd
  have hu : Measurable (fun p : State × I => update p.1.1 p.1.2 p.2) :=
    (hx.min ht).ite (measurableSet_lt hy hx) ht
  exact (hf.comp (hu.prodMk hx)).ite
    ((measurableSet_le (α:=I) hy ht).union (measurableSet_le (α:=I) hx hy)) measurable_const

private lemma measurable_cont (n : ℕ) : Measurable fun s : State => continuation n s.1 s.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [continuation_succ]
    exact (measurable_gate ih).lintegral_prod_right'

def series (r : ℝ≥0∞) (s : State) := ∑' n : ℕ, r^n*continuation n s.1 s.2

theorem series_origin (r : ℝ≥0∞) :
    series r (1,1) = ∑' n : ℕ, r^n*((count n : ℝ≥0∞)/n.factorial) := by
  simp only [series,count_by_continuation]

theorem series_bound (r : ℝ≥0∞) (s : State) : series r s ≤ (1-r)⁻¹ := by
  rw [← ENNReal.tsum_geometric]
  apply ENNReal.tsum_le_tsum
  intro n
  have h : continuation n s.1 s.2 ≤ 1 := prob_le_one
  calc r^n*continuation n s.1 s.2 ≤ r^n*1 := by gcongr
       _=r^n := mul_one _

set_option maxHeartbeats 800000 in
theorem series_equation (r : ℝ≥0∞) (s : State) :
    series r s = 1+r*step (series r) s := by
  let f (n : ℕ) (x : I) := gate (fun v : State => continuation n v.1 v.2) s x
  have hf (n : ℕ) : Measurable (f n) :=
    (measurable_gate (measurable_cont n)).comp (measurable_const.prodMk measurable_id)
  have he (x : I) : gate (series r) s x = ∑' n : ℕ, r^n*f n x := by
    by_cases h : allowed s.1 s.2 x <;> simp [gate,series,f,h]
  rw [step]
  simp_rw [he]
  rw [lintegral_tsum (f:=fun n x => r^n*f n x) (fun n => (measurable_const.mul (hf n)).aemeasurable)]
  have hf' (n : ℕ) : (∫⁻ x, r^n*f n x) = r^n*(∫⁻ x, f n x) := lintegral_const_mul _ (hf n)
  simp_rw [hf']
  rw [← ENNReal.tsum_mul_left]
  unfold series
  rw [tsum_eq_zero_add' (f:=fun n : ℕ => r^n*continuation n s.1 s.2) ENNReal.summable]
  simp only [pow_zero,continuation_zero,mul_one]
  apply congrArg (fun v : ℝ≥0∞ => 1+v)
  apply tsum_congr
  intro n
  rw [pow_succ',mul_assoc,continuation_succ]
  rfl

def Solves (r : ℝ≥0∞) (f : State → ℝ≥0∞) := ∀ s, f s = 1+r*step f s

private lemma compare {r C : ℝ≥0∞} {f g : State → ℝ≥0∞}
    (hf : Solves r f) (hg : Solves r g) (h : ∀ s, f s ≤ g s + C) (s : State) :
    f s ≤ g s + r*C := by
  have hh : step f s ≤ step g s+C := by
    calc step f s ≤ ∫⁻ x : I, gate g s x+C := by
          apply lintegral_mono
          intro x
          by_cases hx : allowed s.1 s.2 x
          · simpa [gate,hx] using h (update s.1 s.2 x,x)
          · simp [gate,hx]
      _ = step g s+C := by rw [lintegral_add_right _ measurable_const]; simp [step]
  rw [hf s,hg s,add_assoc,←mul_add]
  gcongr

private lemma solution_le {r C : ℝ≥0∞} (hr : r<1) (hC : C≠∞) {f g : State → ℝ≥0∞}
    (hf : Solves r f) (hg : Solves r g) (ub : ∀ s, f s ≤ C) (s : State) :
    f s ≤ g s := by
  have h (n : ℕ) (s : State) : f s ≤ g s+r^n*C := by
    induction n generalizing s with
    | zero => simpa using (ub s).trans (le_add_self : C ≤ g s+C)
    | succ n ih =>
      simpa [pow_succ',mul_assoc] using compare hf hg ih s
  have lim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
    (b:=C) (Or.inr hC)
  have lim' : Tendsto (fun n : ℕ => g s+r^n*C) atTop (𝓝 (g s)) := by
    simpa using (tendsto_const_nhds (x:=g s)).add lim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds lim' (fun n => h n s)

/-- A bounded nonnegative proposed closed form is the actual generating
series as soon as its integral equation is verified. -/
theorem eq_series {r C : ℝ≥0∞} (hr : r<1) (hC : C≠∞) (f : State → ℝ≥0∞)
    (hf : Solves r f) (ub : ∀ s, f s≤C) : f = series r := by
  ext s
  exact le_antisymm (solution_le hr hC hf (series_equation r) ub s)
    (solution_le hr (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne') (series_equation r) hf
      (series_bound r) s)

private lemma partial_le_solution {r : ℝ≥0∞} {f : State → ℝ≥0∞} (hf : Solves r f)
    (n : ℕ) (s : State) : (∑ k ∈ Finset.range n, r^k*continuation k s.1 s.2)≤f s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ',pow_zero,continuation_zero,mul_one,add_comm,hf s]
    apply add_le_add_right
    let u (k : ℕ) (x : I) := gate (fun v : State => continuation k v.1 v.2) s x
    have hu (k : ℕ) : Measurable (u k) :=
      (measurable_gate (measurable_cont k)).comp (measurable_const.prodMk measurable_id)
    have he (k : ℕ) : r^(k+1)*continuation (k+1) s.1 s.2 = r*(∫⁻ x, r^k*u k x) := by
      rw [lintegral_const_mul _ (hu k),pow_succ',mul_assoc,continuation_succ]
      rfl
    simp_rw [he]
    rw [←Finset.mul_sum,←lintegral_finsetSum' (f:=fun i x => r^i*u i x) _
      (fun i _ => (measurable_const.mul (hu i)).aemeasurable)]
    gcongr
    apply lintegral_mono
    intro x
    by_cases h : allowed s.1 s.2 x
    · simpa only [gate,u,if_pos h] using ih (update s.1 s.2 x,x)
    · simp [gate,u,h]

theorem series_le_solution {r : ℝ≥0∞} {f : State → ℝ≥0∞} (hf : Solves r f) (s : State) :
    series r s≤f s := by
  apply le_of_tendsto' (ENNReal.tendsto_nat_tsum _) (fun n => partial_le_solution hf n s)

/-- A solution at a larger argument supplies a positive comparison function.
It allows uniqueness even above one, up to the first positive singularity. -/
theorem eq_series_below_witness {r R C : ℝ≥0∞} (hR0 : R≠0) (hR : R≠∞)
    (hr : r<R) (hC : C≠∞) (f w : State → ℝ≥0∞) (hf : Solves r f) (hw : Solves R w)
    (ub : ∀ s, f s≤C) (finitew : ∀ s, w s≠∞) (mw : Measurable w) : f=series r := by
  let q := r/R
  have qR : q*R=r := ENNReal.div_mul_cancel hR0 hR
  have q1 : q<1 := (ENNReal.div_lt_iff (Or.inl hR0) (Or.inl hR)).mpr (by simpa using hr)
  have lower (s : State) : 1≤w s := by rw [hw s]; exact self_le_add_right _ _
  have h (n : ℕ) (s : State) : f s ≤ series r s + q^n*C*w s := by
    induction n generalizing s with
    | zero =>
      have h' : C ≤ C*w s := by simpa using mul_le_mul_of_nonneg_left (lower s) (show 0≤C by simp)
      simpa using (ub s).trans (h'.trans (le_add_self : C*w s ≤ series r s+C*w s))
    | succ n ih =>
      let A := q^n*C
      have mk : Measurable (gate w s) := (measurable_gate mw).comp
        (measurable_const.prodMk measurable_id)
      have m : step f s ≤ step (series r) s+A*step w s := by
        calc step f s ≤ ∫⁻ x,gate (series r) s x + A*gate w s x := by
              apply lintegral_mono
              intro x
              by_cases hx : allowed s.1 s.2 x
              · simpa [gate,hx,A] using ih (update s.1 s.2 x,x)
              · simp [gate,hx]
          _ = _ := by
            rw [lintegral_add_right (g:=fun x => A*gate w s x) _ (measurable_const.mul mk),
              lintegral_const_mul _ mk]
            rfl
      have w0 : R*step w s ≤ w s := by rw [hw s]; exact le_add_self
      calc f s = 1+r*step f s := hf s
           _ ≤ 1+r*(step (series r) s+A*step w s) := by gcongr
           _ = series r s + q*A*(R*step w s) := by
             rw [series_equation r s,mul_add,add_assoc,←qR]
             ac_rfl
           _ ≤ series r s + q*A*w s := by gcongr
           _ = _ := by dsimp [A]; rw [pow_succ']; ac_rfl
  ext s
  apply le_antisymm _ (series_le_solution hf s)
  have lim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one q1)
    (b:=C*w s) (Or.inr (ENNReal.mul_ne_top hC (finitew s)))
  have endlim : Tendsto (fun n : ℕ => series r s+q^n*C*w s) atTop (𝓝 (series r s)) := by
    simpa [mul_assoc] using (tendsto_const_nhds (x:=series r s)).add lim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds endlim (fun n => h n s)

end
end SeparatedRises.Resolvent

/-!
# Solving the continuation equation by scalar quadrature

Hrishikesh Huilgolkar. The two branches use Lebesgue interval integrals; the
diagonal belongs to the lower branch, as two rises sharing a site are legal.
-/

noncomputable section
namespace SeparatedRises.Volterra
open MeasureTheory Real

def Den (z t : ℝ) := exp (-z*t)+exp (-z*(1-t))-1
def integrand (z t : ℝ) := z*(1-exp (-z*t))/Den z t
def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ v in (0:ℝ)..x, f v
def diagonal (z t : ℝ) := exp (primitive (integrand z) t)/Den z t

private theorem den_pos {z : ℝ} (hz : z<log 4) (t : ℝ) : 0<Den z t := by
  have hp : 1/2 < exp (-z/2) := by
    have hh : exp (z/2)<2 := by
      have he : exp z<4 := (lt_log_iff_exp_lt (by norm_num)).mp hz
      have he' : exp (z/2)*exp (z/2) = exp z := by rw [←exp_add]; congr 1; ring
      nlinarith [exp_pos (z/2)]
    rw [show -z/2 = -(z/2) by ring,exp_neg]
    exact (lt_inv_comm₀ (by norm_num) (exp_pos _)).2 (by norm_num; exact hh)
  let a := exp (-z*t/2)
  let b := exp (-z*(1-t)/2)
  have ha : a*a=exp (-z*t) := by dsimp [a]; rw [←exp_add]; congr 1; ring
  have hb : b*b=exp (-z*(1-t)) := by dsimp [b]; rw [←exp_add]; congr 1; ring
  have hm : a*b=exp (-z/2) := by dsimp [a,b]; rw [←exp_add]; congr 1; ring
  unfold Den
  nlinarith [sq_nonneg (a-b)]

private lemma primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private lemma cont_integrand {z : ℝ} (hz : z<log 4) : Continuous (integrand z) := by
  unfold integrand
  apply Continuous.div _ _ (fun t => (den_pos hz t).ne')
  · fun_prop
  · unfold Den; fun_prop

theorem cont_diagonal {z : ℝ} (hz : z<log 4) : Continuous (diagonal z) := by
  have hp : Continuous (primitive (integrand z)) :=
    (intervalIntegral.differentiable_integral_of_continuous (cont_integrand hz)).continuous
  exact (continuous_exp.comp hp).div (by unfold Den; fun_prop) (fun t => (den_pos hz t).ne')

theorem diagonal_pos {z : ℝ} (hz : z<log 4) (t : ℝ) : 0<diagonal z t :=
  div_pos (exp_pos _) (den_pos hz _)

theorem diagonal_equation {z : ℝ} (hz : z<log 4) (t : ℝ) :
    Den z t * diagonal z t =
      1+z*(∫ v in (0:ℝ)..t, (1-exp (-z*v))*diagonal z v) := by
  let g := fun v : ℝ => (1-exp (-z*v))*diagonal z v
  have hg : Continuous g := (continuous_const.sub (by fun_prop)).mul (cont_diagonal hz)
  have hprim (v : ℝ) : HasDerivAt (fun w => exp (primitive (integrand z) w))
      (z*g v) v := by
    apply ((primitive_deriv (cont_integrand hz) v).exp).congr_deriv
    unfold g diagonal integrand
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=t)
    (fun v _ => hprim v) ((continuous_const.mul hg).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  simp only [primitive,intervalIntegral.integral_same,exp_zero] at hi
  change Den z t * (exp (primitive (integrand z) t)/Den z t)=1+z*(∫ v in (0:ℝ)..t,g v)
  rw [show Den z t*(exp (primitive (integrand z) t)/Den z t)=exp (primitive (integrand z) t) by
    field_simp [(den_pos hz t).ne']]
  unfold primitive
  linarith

def low (z t y : ℝ) := exp (z*y) *
  (exp (-z*t)*diagonal z t+z*(∫ x in y..t,exp (-z*x)*diagonal z x))
def high (z t y : ℝ) := exp (z*(y-1))*diagonal z t

private lemma exp_cancel (z y : ℝ) : exp (z*y)*exp (-z*y)=1 := by
  rw [←exp_add]; convert exp_zero using 2; ring

theorem low_self (z t : ℝ) : low z t t=diagonal z t := by
  simp only [low,intervalIntegral.integral_same,mul_zero,add_zero,←mul_assoc,exp_cancel,one_mul]

theorem low_pos {z : ℝ} (hz : z<log 4) (h0 : 0≤z) {t y : ℝ} (hy : y≤t) :
    0<low z t y := by
  have hi : 0≤∫ x in y..t,exp (-z*x)*diagonal z x :=
    intervalIntegral.integral_nonneg hy (fun x _ => mul_nonneg (exp_pos _).le (diagonal_pos hz _).le)
  exact mul_pos (exp_pos _) (add_pos_of_pos_of_nonneg
    (mul_pos (exp_pos _) (diagonal_pos hz _)) (mul_nonneg h0 hi))

private theorem low_deriv {z : ℝ} (hz : z<log 4) (t y : ℝ) :
    HasDerivAt (low z t) (z*(low z t y-diagonal z y)) y := by
  let g := fun x : ℝ => exp (-z*x)*diagonal z x
  have hg : Continuous g := (by fun_prop : Continuous fun x : ℝ => exp (-z*x)).mul (cont_diagonal hz)
  have hi : HasDerivAt (fun u : ℝ => ∫ x in u..t,g x) (-(g y)) y :=
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have dh := (((hasDerivAt_id y).const_mul z).exp).mul
    ((hi.const_mul z).const_add (exp (-z*t)*diagonal z t))
  apply dh.congr_deriv
  change exp (z*y)*(z*1)*(exp (-z*t)*diagonal z t+z*(∫ x in y..t,g x))+
    exp (z*y)*(z*(-(exp (-z*y)*diagonal z y)))=z*(low z t y-diagonal z y)
  unfold low
  change _=z*(exp (z*y)*(exp (-z*t)*diagonal z t+z*(∫ x in y..t,g x))-diagonal z y)
  linear_combination -z*diagonal z y*(exp_cancel z y)

theorem continuous_low {z : ℝ} (hz : z<log 4) :
    Continuous (fun p : ℝ × ℝ => low z p.1 p.2) := by
  let g := fun x : ℝ => exp (-z*x)*diagonal z x
  have hg : Continuous g := (by fun_prop : Continuous fun x : ℝ => exp (-z*x)).mul (cont_diagonal hz)
  have hp : Continuous (primitive g) := (intervalIntegral.differentiable_integral_of_continuous hg).continuous
  have e (t y : ℝ) : (∫ x in y..t,g x)=primitive g t-primitive g y := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (μ:=volume) (a:=0) (b:=y) (c:=t) (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    unfold primitive; linarith
  change Continuous (fun p : ℝ × ℝ => exp (z*p.2)*(exp (-z*p.1)*diagonal z p.1+
    z*(∫ x in p.2..p.1, g x)))
  simp_rw [e]
  exact (continuous_exp.comp (continuous_const.mul continuous_snd)).mul
    (((continuous_exp.comp (continuous_const.mul continuous_fst)).mul
       ((cont_diagonal hz).comp continuous_fst)).add
       (continuous_const.mul ((hp.comp continuous_fst).sub (hp.comp continuous_snd))))

private theorem high_integral (z t a b : ℝ) :
    z*(∫ x in a..b,high z t x)=high z t b-high z t a := by
  have h (x : ℝ) : HasDerivAt (high z t) (z*high z t x) x := by
    apply (((((hasDerivAt_id x).sub_const 1).const_mul z).exp).mul_const (diagonal z t)).congr_deriv
    unfold high
    simp only [id_eq]
    ring
  have c : Continuous (high z t) := by unfold high; fun_prop
  rw [←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((continuous_const.mul c).intervalIntegrable _ _)

private theorem low_integral {z : ℝ} (hz : z<log 4) (t a b : ℝ) :
    z*((∫ x in a..b,low z t x)-(∫ x in a..b,diagonal z x))=low z t b-low z t a := by
  have c : Continuous (low z t) := (continuous_low hz).comp (continuous_const.prodMk continuous_id)
  rw [←intervalIntegral.integral_sub (c.intervalIntegrable _ _) ((cont_diagonal hz).intervalIntegrable _ _),
    ←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => low_deriv hz t x)
    ((continuous_const.mul (c.sub (cont_diagonal hz))).intervalIntegrable _ _)

theorem low_equation {z : ℝ} (hz : z<log 4) (t y : ℝ) :
    low z t y=1+z*((∫ x in (0:ℝ)..y,low z t x)+(∫ x in y..t,diagonal z x)
      +(∫ x in t..1,high z t x)) := by
  have diag := diagonal_equation hz t
  have lo := low_integral hz t 0 y
  have hi := high_integral z t t 1
  have dc := cont_diagonal hz
  have de : (∫ x in (0:ℝ)..t,(1-exp (-z*x))*diagonal z x) =
      (∫ x in (0:ℝ)..t,diagonal z x)-(∫ x in (0:ℝ)..t,exp (-z*x)*diagonal z x) := by
    rw [←intervalIntegral.integral_sub (μ:=volume) (f:=diagonal z)
      (g:=fun x : ℝ => exp (-z*x)*diagonal z x) (dc.intervalIntegrable _ _)
      (((by fun_prop : Continuous (fun x : ℝ => exp (-z*x))).mul dc).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _; ring
  have add := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (a:=0) (b:=y) (c:=t)
    (dc.intervalIntegrable _ _) (dc.intervalIntegrable _ _)
  rw [de] at diag
  unfold Den at diag
  simp only [low,mul_zero,exp_zero,one_mul] at lo
  simp only [high,sub_self,mul_zero,exp_zero,one_mul] at hi
  have et : exp (z*(t-1))=exp (-z*(1-t)) := by congr 1; ring
  rw [et] at hi
  unfold low high
  linear_combination -lo + diag - z*add - hi

theorem high_equation {z : ℝ} (hz : z<log 4) (t y : ℝ) :
    high z t y=1+z*((∫ x in (0:ℝ)..t,low z t x)+(∫ x in t..y,high z t x)) := by
  have lo := low_equation hz t t
  simp only [low_self,intervalIntegral.integral_same,add_zero] at lo
  have h := high_integral z t t 1
  have h' := high_integral z t t y
  have e : high z t 1=diagonal z t := by simp [high]
  rw [e] at h
  linear_combination lo + h - h'

/-- Reflection of the scalar quadrature about one half removes its asymmetric
numerator and gives the integral in the generating function. -/
theorem diagonal_at_one {z : ℝ} (hz : z<log 4) :
    diagonal z 1 = exp (z/2+z/2*(∫ t in (0:ℝ)..1,1/Den z t)) := by
  have sym (t : ℝ) : Den z (1-t)=Den z t := by
    unfold Den
    rw [show 1-(1-t)=t by ring,add_comm]
  have form (t : ℝ) : integrand z t+integrand z (1-t)=z*(1/Den z t-1) := by
    unfold integrand
    rw [sym]
    field_simp [(den_pos hz t).ne']
    unfold Den
    ring
  have hc := cont_integrand hz
  have cc : Continuous (fun t => 1/Den z t) :=
    continuous_const.div (by unfold Den; fun_prop) (fun t => (den_pos hz t).ne')
  have lhs : (∫ t in (0:ℝ)..1,integrand z (1-t))=primitive (integrand z) 1 := by
    rw [intervalIntegral.integral_comp_sub_left]; simp [primitive]
  have hi := intervalIntegral.integral_congr (μ:=volume) (a:=(0:ℝ)) (b:=1) (fun t _ => form t)
  rw [intervalIntegral.integral_add (f:=integrand z) (g:=fun t => integrand z (1-t))
      (hc.intervalIntegrable _ _) ((hc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _),
    lhs,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (f:=fun t => 1/Den z t) (g:=fun _ => 1) (cc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)] at hi
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hi
  have hlog : primitive (integrand z) 1+z=z/2+z/2*(∫ t in (0:ℝ)..1,1/Den z t) := by
    unfold primitive at *
    linarith
  have de : Den z 1=exp (-z) := by simp [Den]
  rw [diagonal,de,exp_neg,div_inv_eq_mul,←exp_add,hlog]

end SeparatedRises.Volterra
end

/-!
# The logarithmic differential equation for the separated-rises integral

Hrishikesh Huilgolkar. Substituting v = exp(z t) transforms the integral
in the proposed logarithmic generating function into a rational integral.
The two arctangents in its elementary primitive satisfy a first-order
differential equation. The derivation below works throughout 0 < exp(z) < 4.
-/

noncomputable section
namespace SeparatedRises.RationalLog
open MeasureTheory Real

def den (E v : ℝ) := v^2-E*v+E
def sigma (E : ℝ) := √(E*(4-E))
def rationalIntegral (E : ℝ) := ∫ v in (1:ℝ)..E, E/den E v
def phase (E : ℝ) := arctan (E/sigma E)-arctan ((2-E)/sigma E)

private lemma sigma_pos {E : ℝ} (h0 : 0<E) (h4 : E<4) : 0<sigma E :=
  sqrt_pos.2 (mul_pos h0 (sub_pos.2 h4))

private lemma sigma_sq {E : ℝ} (h0 : 0<E) (h4 : E<4) : sigma E ^ 2=E*(4-E) :=
  sq_sqrt (mul_nonneg h0.le (sub_nonneg.2 h4.le))

private lemma den_pos {E : ℝ} (h0 : 0<E) (h4 : E<4) (x : ℝ) : 0<den E x := by
  unfold den
  nlinarith [sq_nonneg (2*x-E),mul_pos h0 (sub_pos.2 h4)]

/-- The primitive at the two endpoints, valid on the whole interval of
positive parameters before the dominant singularity. -/
theorem integral_eq {E : ℝ} (h0 : 0<E) (h4 : E<4) :
    rationalIntegral E = 2*E/sigma E * phase E := by
  have hs := (sigma_pos h0 h4).ne'
  have prim (x : ℝ) : HasDerivAt (fun u : ℝ => 2*E/sigma E*arctan ((2*u-E)/sigma E))
      (E/den E x) x := by
    have h := (((((hasDerivAt_id x).const_mul 2).sub_const E).div_const (sigma E)).arctan).const_mul
      (2*E/sigma E)
    apply h.congr_deriv
    simp only [Pi.div_apply,Pi.mul_apply,Pi.sub_apply,id_eq,Pi.ofNat_apply,Pi.pow_apply,
      Function.comp_apply]
    have hd := (den_pos h0 h4 x).ne'
    have hq : 1+((2*x-E)/sigma E)^2 ≠ 0 := by positivity
    field_simp [hs,hd,hq] <;> try field_simp [hs]
    unfold den
    grind [sigma_sq h0 h4]
  rw [rationalIntegral,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => prim x)]
  · simp [phase]; ring
  · exact Continuous.intervalIntegrable (continuous_const.div (by unfold den; fun_prop)
      (fun x => (den_pos h0 h4 x).ne')) _ _

private lemma sigma_deriv {E : ℝ} (h0 : 0<E) (h4 : E<4) :
    HasDerivAt sigma ((2-E)/sigma E) E := by
  have hd := ((hasDerivAt_id E).mul ((hasDerivAt_const E (4:ℝ)).sub (hasDerivAt_id E))).sqrt
    (mul_pos h0 (sub_pos.2 h4)).ne'
  apply hd.congr_deriv
  change (1*(4-E)+E*(0-1))/(2*sigma E)=(2-E)/sigma E
  field_simp [(sigma_pos h0 h4).ne']
  ring

private lemma phase_deriv {E : ℝ} (h0 : 0<E) (h4 : E<4) :
    HasDerivAt phase (3/(2*sigma E)) E := by
  have hs := (sigma_pos h0 h4).ne'
  have ds := sigma_deriv h0 h4
  have ha : HasDerivAt (fun u : ℝ => arctan (u/sigma u)) (1/(2*sigma E)) E := by
    apply (((hasDerivAt_id E).div ds hs).arctan).congr_deriv
    simp only [Pi.div_apply,id_eq]
    have hq : 1+(E/sigma E)^2 ≠ 0 := by positivity
    field_simp [hs,hq] <;> try field_simp [hs]
    grind [sigma_sq h0 h4]
  have hb : HasDerivAt (fun u : ℝ => arctan ((2-u)/sigma u)) (-(1/sigma E)) E := by
    apply ((((hasDerivAt_const E (2:ℝ)).sub (hasDerivAt_id E)).div ds hs).arctan).congr_deriv
    simp only [Pi.div_apply,Pi.sub_apply,id_eq]
    have hq : 1+((2-E)/sigma E)^2 ≠ 0 := by positivity
    field_simp [hs,hq] <;> try field_simp [hs]
    grind [sigma_sq h0 h4]
  apply (ha.sub hb).congr_deriv
  field_simp [hs]
  ring

theorem integral_deriv {E : ℝ} (h0 : 0<E) (h4 : E<4) :
    HasDerivAt rationalIntegral ((3*E+2*rationalIntegral E)/((4-E)*E)) E := by
  have hs := (sigma_pos h0 h4).ne'
  have hd := (((hasDerivAt_id E).const_mul 2).div (sigma_deriv h0 h4) hs).mul (phase_deriv h0 h4)
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun u : ℝ => 2*u/sigma u*phase u) _ _
  · apply hd.congr_deriv
    rw [integral_eq h0 h4]
    simp only [Pi.div_apply,Pi.mul_apply,id_eq]
    field_simp [hs,h0.ne',(sub_pos.mpr h4).ne']
    grind [sigma_sq h0 h4]
  · filter_upwards [Ioo_mem_nhds h0 h4] with u hu
    exact integral_eq hu.1 hu.2

def logarithm (z : ℝ) := z/2 + rationalIntegral (exp z)/2

/-- The differential equation that defines the coefficients of the
logarithmic-derivative recurrence. -/
theorem logarithm_ode {z : ℝ} (hz : z < log 4) :
    HasDerivAt logarithm ((2*logarithm z+2+exp z-z)/(4-exp z)) z := by
  have h4 : exp z<4 := (lt_log_iff_exp_lt (by norm_num)).mp hz
  have hd := ((hasDerivAt_id z).div_const 2).add
    (((integral_deriv (exp_pos z) h4).comp z (hasDerivAt_exp z)).div_const 2)
  apply hd.congr_deriv
  unfold logarithm
  field_simp [(exp_pos z).ne',(sub_pos.mpr h4).ne']
  ring

end SeparatedRises.RationalLog
end

/-!
# The generating function for actual permutations avoiding 12–34

Hrishikesh Huilgolkar. We verify both branches of the integral equation
for the explicit solution and use uniqueness for the genuine permutation
continuation probabilities. This file concerns the generating function.
-/

noncomputable section
namespace SeparatedRises.Exact
open Set MeasureTheory Real
open SeparatedRises.Uniform SeparatedRises.Resolvent SeparatedRises.Volterra
open scoped unitInterval ENNReal Topology

def value (z : ℝ) (s : State) : ℝ := if s.2 ≤ s.1 then Volterra.low z s.1 s.2 else high z s.1 s.2

private def band (a b : I) (f : ℝ → ℝ) (x : I) : ℝ≥0∞ :=
  (Ioc a b).indicator (fun u : I => ENNReal.ofReal (f u)) x

private lemma meas_band (a b : I) {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (band a b f) :=
  Measurable.indicator ((ENNReal.measurable_ofReal.comp hf.measurable).comp measurable_subtype_coe)
    measurableSet_Ioc

private lemma integrate_band {a b : I} (hab : a≤b) {f : ℝ → ℝ} (hf : Continuous f)
    (hpos : ∀ x ∈ Ioc (a:ℝ) b, 0≤f x) :
    (∫⁻ x : I,band a b f x) = ENNReal.ofReal (∫ x in (a:ℝ)..(b:ℝ), f x) := by
  unfold band
  rw [lintegral_indicator measurableSet_Ioc,unitInterval.volume_def,
    setLIntegral_subtype measurableSet_Icc (Ioc a b) (fun x : ℝ => ENNReal.ofReal (f x)),
    image_subtype_val_Ioc,
    ←ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hf.intervalIntegrable _ _))
      ((ae_restrict_mem measurableSet_Ioc).mono hpos),
    ←intervalIntegral.integral_of_le (show (a:ℝ)≤(b:ℝ) from hab)]

private lemma compile_low {z : ℝ} {t y : I} (h : y≤t) {x : I} (x0 : 0<x) :
    gate (fun s => ENNReal.ofReal (value z s)) (t,y) x =
      band 0 y (Volterra.low z t) x + band y t (Volterra.diagonal z) x + band t 1 (high z t) x := by
  have x1 : x≤1 := x.2.2
  by_cases hy : x≤y
  · have ht := hy.trans h
    simp [gate,value,allowed,update,h,hy,not_lt.mpr hy,ht,not_lt.mpr ht,band,
      Set.indicator,Set.mem_Ioc,x0]
  · have yx := lt_of_not_ge hy
    by_cases ht : x≤t
    · simp [gate,value,allowed,update,h,hy,yx,ht,not_lt.mpr ht,band,Set.indicator,
        Set.mem_Ioc,x0,Volterra.low_self]
    · have tx := lt_of_not_ge ht
      simp [gate,value,allowed,update,h,hy,yx,ht,tx,band,Set.indicator,
        Set.mem_Ioc,x0,x1,min_eq_right tx.le]

private lemma compile_high {z : ℝ} {t y : I} (h : t<y) {x : I} (x0 : 0<x) :
    gate (fun s => ENNReal.ofReal (value z s)) (t,y) x =
      band 0 t (Volterra.low z t) x + band t y (high z t) x := by
  by_cases ht : x≤t
  · have hy := ht.trans h.le
    simp [gate,value,allowed,update,not_le.mpr h,hy,not_lt.mpr hy,ht,not_lt.mpr ht,band,
      Set.indicator,Set.mem_Ioc,x0]
  · have tx := lt_of_not_ge ht
    by_cases hy : x≤y
    · simp [gate,value,allowed,update,not_le.mpr h,hy,not_lt.mpr hy,ht,tx,band,
        Set.indicator,Set.mem_Ioc,x0]
    · simp [gate,value,allowed,not_le.mpr h,hy,ht,tx,band,Set.indicator,Set.mem_Ioc]

theorem solves {z : ℝ} (hz : z<log 4) (h0 : 0≤z) :
    Solves (ENNReal.ofReal z) (fun s => ENNReal.ofReal (value z s)) := by
  rintro ⟨t,y⟩
  have x0 : ∀ᵐ x : I, 0<x := by
    have hn : ∀ᵐ x : I, x≠0 := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    exact lt_of_le_of_ne x.2.1 hx.symm
  have cl : Continuous (Volterra.low z t) := (continuous_low hz).comp (continuous_const.prodMk continuous_id)
  have ch : Continuous (high z t) := by unfold high; fun_prop
  have cd := cont_diagonal hz
  have hh (v : ℝ) : 0≤high z t v := mul_nonneg (exp_pos _).le (diagonal_pos hz _).le
  have hd (v : ℝ) : 0≤Volterra.diagonal z v := (diagonal_pos hz v).le
  have hl {v : ℝ} (hv : v≤t) : 0≤Volterra.low z t v := (low_pos hz h0 hv).le
  by_cases ht : y≤t
  · have k : Resolvent.step (fun s => ENNReal.ofReal (value z s)) (t,y) =
        ∫⁻ x : I, band 0 y (Volterra.low z t) x + band y t (Volterra.diagonal z) x + band t 1 (high z t) x :=
      lintegral_congr_ae (x0.mono fun x hx => compile_low ht hx)
    rw [k,lintegral_add_right _ (meas_band _ _ ch),lintegral_add_left (meas_band _ _ cl),
      integrate_band (show (0:I)≤y from y.2.1) cl (fun v hv => hl (hv.2.trans ht)),
      integrate_band ht cd (fun v _ => hd v),integrate_band (show t≤(1:I) from t.2.2) ch
        (fun v _ => hh v)]
    have l0 : 0≤∫ x in (0:ℝ)..(y:ℝ),Volterra.low z t x :=
      intervalIntegral.integral_nonneg y.2.1 (fun _ hv => hl (hv.2.trans ht))
    have d0 : 0≤∫ x in (y:ℝ)..(t:ℝ),Volterra.diagonal z x :=
      intervalIntegral.integral_nonneg ht (fun v _ => hd v)
    have c0 : 0≤∫ x in (t:ℝ)..1,high z t x :=
      intervalIntegral.integral_nonneg t.2.2 (fun v _ => hh v)
    simp only [value,if_pos ht]
    rw [low_equation hz t y]
    simp only [ENNReal.ofReal_add zero_le_one (mul_nonneg h0 (add_nonneg (add_nonneg l0 d0) c0)),
      ENNReal.ofReal_one,ENNReal.ofReal_mul h0,ENNReal.ofReal_add (add_nonneg l0 d0) c0,
      ENNReal.ofReal_add l0 d0]
    rfl
  · have ty := lt_of_not_ge ht
    have k : Resolvent.step (fun s => ENNReal.ofReal (value z s)) (t,y) =
        ∫⁻ x : I, band 0 t (Volterra.low z t) x + band t y (high z t) x :=
      lintegral_congr_ae (x0.mono fun x hx => compile_high ty hx)
    rw [k,lintegral_add_left (meas_band _ _ cl),
      integrate_band (show (0:I)≤t from t.2.1) cl (fun v hv => hl hv.2),
      integrate_band ty.le ch (fun v _ => hh v)]
    have l0 : 0≤∫ x in (0:ℝ)..(t:ℝ),Volterra.low z t x :=
      intervalIntegral.integral_nonneg t.2.1 (fun _ hv => hl hv.2)
    have c0 : 0≤∫ x in (t:ℝ)..(y:ℝ),high z t x :=
      intervalIntegral.integral_nonneg ty.le (fun v _ => hh v)
    simp only [value,if_neg ht]
    rw [high_equation hz t y]
    simp only [ENNReal.ofReal_add zero_le_one
      (mul_nonneg h0 (add_nonneg l0 c0)),ENNReal.ofReal_one,ENNReal.ofReal_mul h0,
      ENNReal.ofReal_add l0 c0]
    rfl

private theorem controlled_value {z : ℝ} (hz : z<log 4) :
    Measurable (value z) ∧ ∃ C : ℝ,∀ s, value z s≤C := by
  have cl : Continuous (fun s : State => Volterra.low z s.1 s.2) := (continuous_low hz).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have ch : Continuous (fun s : State => high z s.1 s.2) := by
    unfold high
    exact (by fun_prop : Continuous (fun s : State => exp (z*((s.2:ℝ)-1)))).mul
      ((cont_diagonal hz).comp (continuous_subtype_val.comp continuous_fst))
  obtain ⟨A,hA⟩ := (isCompact_range cl).bddAbove
  obtain ⟨B,hB⟩ := (isCompact_range ch).bddAbove
  refine ⟨cl.measurable.ite (measurableSet_le (α:=I) measurable_snd measurable_fst) ch.measurable,
    max A B,fun s => ?_⟩
  unfold value
  split_ifs
  · exact (hA (mem_range_self s)).trans (le_max_left _ _)
  · exact (hB (mem_range_self s)).trans (le_max_right _ _)

/-- The exact probability series for actual avoiding permutations throughout
the real interval before its dominant singularity. -/
theorem actual_series {z : ℝ} (h0 : 0≤z) (hz : z<log 4) :
    (∑' n : ℕ, (ENNReal.ofReal z)^n*((count n : ℝ≥0∞)/n.factorial)) =
      ENNReal.ofReal (Volterra.diagonal z 1) := by
  obtain ⟨Z,hzZ,hZR⟩ := exists_between hz
  have hZ := h0.trans_lt hzZ
  obtain ⟨C,ub⟩ := (controlled_value hz).2
  have h := eq_series_below_witness
    (r:=ENNReal.ofReal z) (R:=ENNReal.ofReal Z) (C:=ENNReal.ofReal C)
    (ENNReal.ofReal_ne_zero_iff.mpr hZ) ENNReal.ofReal_ne_top
    ((ENNReal.ofReal_lt_ofReal_iff hZ).mpr hzZ) ENNReal.ofReal_ne_top
    (fun s => ENNReal.ofReal (value z s)) (fun s => ENNReal.ofReal (value Z s))
    (solves hz h0) (solves hZR hZ.le) (fun s => ENNReal.ofReal_le_ofReal (ub s))
    (fun _ => ENNReal.ofReal_ne_top) (ENNReal.measurable_ofReal.comp (controlled_value hZR).1)
  rw [←series_origin,←h]
  simp [value,Volterra.low_self]


theorem logarithm_parameter {z : ℝ} (hz : z<log 4) :
    z*(∫ t in (0:ℝ)..1,1/Den z t) = RationalLog.rationalIntegral (exp z) := by
  let E := exp z
  have h0 : 0<E := exp_pos _
  have h4 : E<4 := (lt_log_iff_exp_lt (by norm_num)).mp hz
  have pos (x : ℝ) : 0<RationalLog.den E x := by
    unfold RationalLog.den; nlinarith [sq_nonneg (2*x-E),mul_pos h0 (sub_pos.2 h4)]
  let g := fun v : ℝ => E/RationalLog.den E v
  have hg : Continuous g :=
    continuous_const.div (by unfold RationalLog.den; fun_prop) (fun v => (pos v).ne')
  have df (x : ℝ) : HasDerivAt (fun t : ℝ => exp (z*t)) (exp (z*x)*z) x := by
    simpa using ((hasDerivAt_id x).const_mul z).exp
  have sub := intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=1)
    (fun x _ => df x) (by fun_prop) hg
  simp only [mul_zero,mul_one,exp_zero,Function.comp_def] at sub
  rw [←intervalIntegral.integral_const_mul]
  change _=∫ x in (1:ℝ)..exp z,g x
  rw [←sub]
  apply intervalIntegral.integral_congr
  intro x _
  have e1 : exp (-z*x)=(exp (z*x))⁻¹ := by rw [←exp_neg]; congr 1; ring
  have e2 : exp (-z*(1-x))=exp (z*x)/E := by dsimp [E]; rw [←exp_sub]; congr 1; ring
  unfold Den g RationalLog.den
  dsimp only
  rw [e1,e2]
  have hD : (exp (z*x))⁻¹+exp (z*x)/E-1≠0 := by
    have hn := pos (exp (z*x))
    intro he
    unfold RationalLog.den at hn
    field_simp [(exp_pos (z*x)).ne',h0.ne'] at he
    nlinarith
  field_simp [hD,h0.ne',(exp_pos _).ne', (pos (exp (z*x))).ne']
  ring

/-- The actual permutation series has the explicit real elementary
generating function throughout the real interval before its dominant singularity. -/
theorem actual_generating_function {z : ℝ} (h0 : 0≤z) (hz : z<log 4) :
    (∑' n : ℕ, (ENNReal.ofReal z)^n*((count n : ℝ≥0∞)/n.factorial)) =
      ENNReal.ofReal (exp (RationalLog.logarithm z)) := by
  rw [actual_series h0 hz,diagonal_at_one hz,RationalLog.logarithm,←logarithm_parameter hz]
  congr 2; ring


/-- Real power-series version, including summability. -/
theorem hasSum_actual {z : ℝ} (h0 : 0≤z) (hz : z<log 4) :
    HasSum (fun n : ℕ => z^n*((count n : ℝ)/n.factorial))
      (exp (RationalLog.logarithm z)) := by
  let a (n : ℕ) : ℝ≥0∞ := (ENNReal.ofReal z)^n*((count n : ℝ≥0∞)/n.factorial)
  have h := actual_generating_function h0 hz
  change ∑' n, a n=ENNReal.ofReal (exp (RationalLog.logarithm z)) at h
  have fin : ∑' n,a n≠∞ := h.trans_ne ENNReal.ofReal_ne_top
  have sums := (ENNReal.summable_toReal fin).hasSum
  rw [←ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top fin),
    h,ENNReal.toReal_ofReal (exp_pos _).le] at sums
  simpa [a,ENNReal.toReal_ofReal h0,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_div] using sums


end SeparatedRises.Exact
end

/-!
# The real dominant singularity for the separated-rises generating function

Hrishikesh Huilgolkar. The parameter u = sqrt(exp(log 4-z)-1) turns
the logarithm into a simple pole plus a regular even function. The
constant term at the pole is log 2 - 3.
-/

noncomputable section
namespace SeparatedRises.Singularity
open Filter Real Set
open SeparatedRises.RationalLog
open scoped Topology

def param (u : ℝ) := log (4/(1+u^2))

theorem explicit_pole {u : ℝ} (h0 : 0<u) (h1 : u<1) :
    logarithm (param u)=π/u+param u/2-3*arctan u/u := by
  let E := (4:ℝ)/(1+u^2)
  have hz : 0<E := by dsimp [E]; positivity
  have hE4 : E<4 := by dsimp [E]; apply (div_lt_iff₀ (by positivity)).mpr; nlinarith [sq_pos_of_pos h0]
  have hu' : u*u<1 := by nlinarith [mul_pos (sub_pos.2 h1) (show 0<1+u by linarith)]
  have hu2 : 0<1-u^2 := by nlinarith
  have he : exp (param u)=E := exp_log hz
  have hs : sigma E=E*u := by
    unfold sigma
    apply (sqrt_eq_iff_mul_self_eq (mul_nonneg hz.le (sub_nonneg.2 hE4.le)) (mul_nonneg hz.le h0.le)).mpr
    dsimp [E]; field_simp; ring
  have e1 : E/(E*u)=u⁻¹ := by field_simp
  have e2 : (2-E)/(E*u)= -((2*u/(1-u*u))⁻¹) := by dsimp [E]; field_simp; ring
  have hb : 0<2*u/(1-u*u) := div_pos (by positivity) (sub_pos.2 hu')
  have atan2 := arctan_add hu'
  have atan2' : arctan (2*u/(1-u*u))=2*arctan u := by simpa [two_mul] using atan2.symm
  rw [logarithm,he,integral_eq hz hE4,phase,hs,e1,e2,arctan_neg,arctan_inv_of_pos h0,
    arctan_inv_of_pos hb,atan2']
  field_simp [h0.ne',hz.ne']
  ring

private lemma atan_ratio : Tendsto (fun u : ℝ => arctan u/u) (𝓝[>] 0) (𝓝 1) := by
  have h := ((hasDerivAt_arctan 0).tendsto_slope).mono_left
    (nhdsWithin_mono (0:ℝ) (show Ioi 0 ⊆ {0}ᶜ by intro x hx; exact (ne_of_gt hx)))
  have e : slope arctan 0 = (fun u : ℝ => arctan u/u) := by
    funext u; simp [slope_def_field]
  simpa [e] using h

theorem regular_part :
    Tendsto (fun u : ℝ => logarithm (param u)-π/u) (𝓝[>] 0) (𝓝 (log 2-3)) := by
  have e4 : log (4:ℝ)/2=log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]; ring
  have at0 : Tendsto param (𝓝[>] 0) (𝓝 (log 4)) := by
    have c : ContinuousAt param 0 := by unfold param; fun_prop (disch := norm_num)
    have ht : Tendsto param (𝓝[>] 0) (𝓝 (param 0)) := c.continuousWithinAt
    simpa only [show param 0=log 4 by norm_num [param]] using ht
  have h := (at0.div_const 2).sub (atan_ratio.const_mul 3)
  rw [e4,mul_one] at h
  have lim : Tendsto (fun u : ℝ => param u/2-3*(arctan u/u)) (𝓝[>] 0) (𝓝 (log 2-3)) := by
    exact h
  apply lim.congr'
  have hlt : ∀ᶠ u : ℝ in 𝓝[>] 0,u<1 :=
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hlt] with u hu hu1
  rw [explicit_pole (show 0<u from hu) hu1]
  ring


private lemma sqrt_log_error {u : ℝ} (hu : 0<u) :
    0 ≤ (√(log (1+u^2)))⁻¹-u⁻¹ ∧ (√(log (1+u^2)))⁻¹-u⁻¹ ≤ u := by
  have hd : 0<1+u^2 := by positivity
  have hq : 0<log (1+u^2) := log_pos (by nlinarith [sq_pos_of_pos hu])
  have upper : log (1+u^2)≤u^2 := by linarith [log_le_sub_one_of_pos hd]
  have lower : u^2/(1+u^2)≤log (1+u^2) := by
    rw [show u^2/(1+u^2)=1-(1+u^2)⁻¹ by field_simp; ring]
    exact one_sub_inv_le_log_of_pos hd
  have rootupper := sqrt_le_iff.mpr ⟨hu.le,upper⟩
  have rootlower : u/(1+u^2)≤√(log (1+u^2)) := by
    apply le_sqrt_of_sq_le
    apply le_trans _ lower
    rw [div_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg u) hd
    nlinarith [sq_nonneg (u^2),sq_nonneg u]
  have hh := inv_anti₀ (div_pos hu hd) rootlower
  have ee : (u/(1+u^2))⁻¹=u⁻¹+u := by field_simp <;> ring
  rw [ee] at hh
  exact ⟨sub_nonneg.mpr (inv_anti₀ (sqrt_pos.2 hq) rootupper),by linarith⟩

theorem corrected_regular_part :
    Tendsto (fun u : ℝ => logarithm (param u)-π/√(log 4-param u))
      (𝓝[>] 0) (𝓝 (log 2-3)) := by
  have err : Tendsto (fun u : ℝ => (√(log (1+u^2)))⁻¹-u⁻¹) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℝ => 0)
      (h:=fun u : ℝ => u) tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (sqrt_log_error (show 0<u from hu)).1
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (sqrt_log_error (show 0<u from hu)).2
  have lim := regular_part.sub (err.const_mul π)
  simp only [mul_zero,sub_zero] at lim
  apply lim.congr'
  apply Filter.Eventually.of_forall
  intro u
  have h : log 4-param u=log (1+u^2) := by
    rw [param,log_div (by norm_num) (by positivity)]; ring
  dsimp only
  rw [h]
  ring

/-- Multiplicative amplitude on the real radial approach. The Gaussian
coefficient extraction on a complex circle is a separate step. -/
theorem exponential_amplitude :
    Tendsto (fun u : ℝ => exp (logarithm (param u))/exp (π/√(log 4-param u)))
      (𝓝[>] 0) (𝓝 (2*exp (-3))) := by
  have h := continuous_exp.continuousAt.tendsto.comp corrected_regular_part
  simpa only [Function.comp_def,exp_sub,exp_log (show (0:ℝ)<2 by norm_num),exp_neg,
    div_eq_mul_inv] using h

end SeparatedRises.Singularity
end

/-!
# Real singular asymptotic of the actual separated-rises counting series

Hrishikesh Huilgolkar. The limit establishes the exact real singular
amplitude of the permutation generating function. It does not use or
assume the coefficient asymptotic in Bevan–Cheon–Kitaev Conjecture 14.
-/

noncomputable section
namespace SeparatedRises.Analytic
open Filter Set Real
open SeparatedRises.Singularity
open scoped Topology

def radius : ℝ := log 4
def probability (n : ℕ) : ℝ := (count n:ℝ)/n.factorial
def generating (z : ℝ) := ∑' n : ℕ, z^n*probability n

theorem generating_eq {z : ℝ} (h0 : 0≤z) (hz : z<radius) :
    generating z = exp (RationalLog.logarithm z) :=
  (Exact.hasSum_actual h0 hz).tsum_eq

def poleParameter (z : ℝ) := √(exp (radius-z)-1)

private lemma parameter_right {z : ℝ} (hz : z<radius) : 0<poleParameter z :=
  sqrt_pos.2 (sub_pos.2 (one_lt_exp_iff.mpr (sub_pos.2 hz)))

private lemma recover_parameter {z : ℝ} (hz : z<radius) : param (poleParameter z)=z := by
  have h := one_lt_exp_iff.mpr (sub_pos.2 hz)
  unfold param poleParameter
  rw [sq_sqrt (sub_nonneg.mpr h.le),show 1+(exp (radius-z)-1)=exp (radius-z) by ring,
    exp_sub,show exp radius=4 by exact exp_log (by norm_num)]
  rw [show (4:ℝ)/(4/exp z)=exp z by field_simp,log_exp]

private lemma parameter_tendsto : Tendsto poleParameter (𝓝[<] radius) (𝓝[>] 0) := by
  have c : ContinuousAt poleParameter radius := by unfold poleParameter; fun_prop
  have zero : poleParameter radius=0 := by simp [poleParameter]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · rw [←zero]; exact c.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact parameter_right (show z<radius from hz)

/-- A radial equivalent at the radius, with its amplitude and dominant
essential singularity. The coefficient equivalent needs an additional
uniform estimate on a complex circle. -/
theorem generating_singularity :
    Tendsto (fun z : ℝ => generating z/exp (π/√(radius-z)))
      (𝓝[<] radius) (𝓝 (2*exp (-3))) := by
  apply (exponential_amplitude.comp parameter_tendsto).congr'
  have pos : 0<radius := log_pos (by norm_num)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds pos).filter_mono nhdsWithin_le_nhds] with z hz hp
  dsimp only [Function.comp_apply]
  rw [recover_parameter (show z<radius from hz),generating_eq hp.le hz]
  rfl

end SeparatedRises.Analytic
end
#print axioms SeparatedRises.Uniform.count_by_continuation
#print axioms SeparatedRises.Exact.hasSum_actual
#print axioms SeparatedRises.RationalLog.logarithm_ode
#print axioms SeparatedRises.Analytic.generating_singularity


/-!
# The stretched-exponential scale for the actual normalized coefficients

Hrishikesh Huilgolkar. Real-variable coefficient estimates follow from the
singular amplitude by testing the positive series at a varying radius.
-/

noncomputable section
namespace SeparatedRises.Asymptotic
open Filter Real Set
open SeparatedRises.Analytic
open scoped Topology

private lemma Rpos : 0<radius := log_pos (by norm_num)
def laplacePoint (s : ℝ) := radius*exp (-s)
private lemma cp : Continuous laplacePoint := by unfold laplacePoint; fun_prop
private lemma lp_pos (s : ℝ) : 0<laplacePoint s := mul_pos Rpos (exp_pos _)
private lemma lp_lt {s : ℝ} (hs : 0<s) : laplacePoint s<radius := by
  unfold laplacePoint
  exact mul_lt_of_lt_one_right Rpos ((exp_lt_one_iff).mpr (neg_neg_of_pos hs))

private lemma point_limit : Tendsto laplacePoint (𝓝[>] 0) (𝓝[<] radius) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · have t : Tendsto laplacePoint (𝓝[>] 0) (𝓝 (laplacePoint 0)) := cp.continuousAt.continuousWithinAt
    simpa only [show laplacePoint 0=radius by simp [laplacePoint]] using t
  · filter_upwards [self_mem_nhdsWithin] with s hs; exact lp_lt (show 0<s from hs)

private lemma scale_quotient :
    Tendsto (fun s : ℝ => √s/√(radius-laplacePoint s)) (𝓝[>] 0) (𝓝 (1/√radius)) := by
  have der : HasDerivAt (fun v => radius-laplacePoint v) radius 0 := by
    apply (((((hasDerivAt_id (0:ℝ)).neg).exp).const_mul radius).const_sub radius).congr_deriv
    simp
  have h := der.tendsto_slope.mono_left
    (nhdsWithin_mono (0:ℝ) (show Ioi 0 ⊆ {0}ᶜ by intro x hx; exact (ne_of_gt hx)))
  have he : slope (fun v => radius-laplacePoint v) 0 =
      fun s => (radius-laplacePoint s)/s := by funext s; simp [slope_def_field,laplacePoint]
  rw [he] at h
  have hr := continuous_sqrt.continuousAt.tendsto.comp h
  have hn := hr.inv₀ (sqrt_pos.2 Rpos).ne'
  simp only [one_div]
  apply hn.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change (√((radius-laplacePoint s)/s))⁻¹=√s/√(radius-laplacePoint s)
  rw [sqrt_div (sub_nonneg.mpr (lp_lt (show 0<s from hs)).le),inv_div]

/-- The Laplace transform of the exponentially rescaled actual counts has
logarithm asymptotic to pi/sqrt(log 4 · s). -/
theorem laplace_log :
    Tendsto (fun s : ℝ => √s*log (generating (laplacePoint s))) (𝓝[>] 0) (𝓝 (π/√radius)) := by
  have h := generating_singularity.comp point_limit
  have hlog := h.log (show 2*exp (-3:ℝ)≠0 by positivity)
  have herr : Tendsto (fun s : ℝ => log (generating (laplacePoint s))-π/√(radius-laplacePoint s))
      (𝓝[>] 0) (𝓝 (log (2*exp (-3)))) := by
    apply hlog.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have eq := generating_eq (lp_pos s).le (lp_lt (show 0<s from hs))
    simp only [Function.comp_apply]
    rw [log_div (by rw [eq]; positivity) (exp_pos _).ne',log_exp]
  have zero : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sqrt_zero] using (continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have fin := (zero.mul herr).add (scale_quotient.const_mul π)
  simp only [zero_mul,zero_add,one_div,←div_eq_mul_inv] at fin
  apply fin.congr'
  exact Filter.Eventually.of_forall fun s => by dsimp; ring

def weight (n : ℕ) := radius^n*probability n

private lemma wtpos (n : ℕ) : 0<weight n := by
  have prodPos (m : ℕ) (f : ℕ→ℕ→ℕ) (pos : ∀ k s,0<f k s) : 0<production m f := by
    induction m generalizing f with
    | zero => exact pos _ _
    | succ m ih =>
      apply ih
      intro k s
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨0,Finset.mem_univ _,by simp [canAppend,pos]⟩
  have hn : 0<count n := by rw [count_eq_production]; exact prodPos n _ (by simp)
  exact mul_pos (pow_pos Rpos _) (div_pos (by exact_mod_cast hn) (by positivity))

theorem coefficient_bound (n : ℕ) {s : ℝ} (hs : 0<s) :
    log (weight n) ≤ log (generating (laplacePoint s)) + n*s := by
  have sum := Exact.hasSum_actual (lp_pos s).le (lp_lt hs)
  have h := sum.summable.le_tsum n (fun _ _ => mul_nonneg (pow_nonneg (lp_pos s).le _)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  change laplacePoint s^n*probability n ≤ generating (laplacePoint s) at h
  have he : laplacePoint s^n*probability n=weight n*exp (-n*s) := by
    unfold laplacePoint weight
    rw [mul_pow,←exp_nat_mul]
    rw [show (n:ℝ)*(-s) = -(n:ℝ)*s by ring]
    ring
  rw [he] at h
  have cmp := log_le_log (mul_pos (wtpos n) (exp_pos _)) h
  rw [log_mul (wtpos n).ne' (exp_pos _).ne',log_exp] at cmp
  linarith

#print axioms laplace_log
#print axioms coefficient_bound

def cubeScale (n : ℕ) : ℝ := (n:ℝ)^((1:ℝ)/3)
def saddleConstant := (π/(2*√radius))^((2:ℝ)/3)

private lemma cube_nonneg (n : ℕ) : 0≤cubeScale n := rpow_nonneg (Nat.cast_nonneg _) _
private lemma cube_pos {n : ℕ} (hn : 0<n) : 0<cubeScale n := rpow_pos_of_pos (by exact_mod_cast hn) _
private lemma cube_cube (n : ℕ) : cubeScale n ^ 3=n := by
  rw [cubeScale,←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

private lemma cube_infty : Tendsto cubeScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/3)).comp tendsto_natCast_atTop_atTop

private lemma Kpos : 0<saddleConstant :=
  rpow_pos_of_pos (div_pos pi_pos (mul_pos (by norm_num) (sqrt_pos.2 Rpos))) _

private lemma K_eq : 2*saddleConstant*√saddleConstant=π/√radius := by
  let a := π/(2*√radius)
  have ha : 0<a := div_pos pi_pos (mul_pos (by norm_num) (sqrt_pos.2 Rpos))
  change 2*(a^((2:ℝ)/3))*√(a^((2:ℝ)/3))=π/√radius
  rw [sqrt_eq_rpow (a^((2:ℝ)/3)),←Real.rpow_mul ha.le]
  rw [mul_assoc,←Real.rpow_add ha]
  norm_num
  dsimp [a]; ring

private def trial (k : ℝ) (n : ℕ) := k / cubeScale n ^ 2

private lemma trial_tendsto {k : ℝ} (hk : 0<k) :
    Tendsto (trial k) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2≠0)).comp cube_infty)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hk (sq_pos_of_pos (cube_pos hn))

/-- The stretched exponential with its predicted constant is a uniform
upper bound on the n^(1/3) logarithmic scale. -/
theorem eventually_upper {c : ℝ} (hc : 3*saddleConstant<c) :
    ∀ᶠ n : ℕ in atTop, log (weight n)/cubeScale n<c := by
  let k := saddleConstant
  have hk : 0<k := Kpos
  have h := ((laplace_log.comp (trial_tendsto hk)).div_const (√k)).add_const k
  have lim : (π/√radius)/√k+k=3*k := by
    rw [←K_eq]; change (2*k*√k)/√k+k=3*k
    field_simp [(sqrt_pos.2 hk).ne']; ring
  rw [lim] at h
  filter_upwards [h.eventually_lt_const hc,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have cx := cube_pos hn0
  have hp : 0<trial k n := div_pos hk (sq_pos_of_pos cx)
  have b := coefficient_bound n hp
  have he : √(trial k n)=√k/cubeScale n := by
    rw [trial,sqrt_div hk.le,Real.sqrt_sq cx.le]
  change (√(trial k n)*log (generating (laplacePoint (trial k n))))/√k+k<c at hn
  rw [he] at hn
  have eq : (n:ℝ)*trial k n=k*cubeScale n := by
    rw [trial,←cube_cube n]; field_simp [cx.ne'] <;> ring
  rw [eq] at b
  apply lt_of_le_of_lt _ hn
  have ca := (div_le_div_iff_of_pos_right cx).mpr b
  apply le_trans ca
  apply le_of_eq
  field_simp [cx.ne',(sqrt_pos.2 hk).ne'] <;> ring

#print axioms eventually_upper

private lemma young {q k s t : ℝ} (hq : 0≤q) (hk : 0<k) (hs : 0<s) (ht : 0≤t) :
    3*q*t ≤ (q/k)*s*t^3+2*q*√k/√s := by
  have hs' := sqrt_pos.2 hs
  have c (x a : ℝ) (hx : 0≤x) (ha : 0≤a) :
      3*a^2*x ≤ x^3+2*a^3 := by nlinarith [mul_nonneg (sq_nonneg (x-a)) (by linarith : 0≤x+2*a)]
  have cc := c (t*√s) (√k) (mul_nonneg ht hs'.le) (sqrt_nonneg _)
  rw [sq_sqrt hk.le,show (√k)^3=k*√k by rw [pow_succ,sq_sqrt hk.le]] at cc
  calc 3*q*t = (q/(k*√s))*(3*k*(t*√s)) := by field_simp <;> ring
       _ ≤ (q/(k*√s))*((t*√s)^3+2*(k*√k)) := by gcongr
       _ = _ := by
         field_simp [hk.ne',hs'.ne']
         linear_combination q*t^3*√s*(sq_sqrt hs.le)

private lemma geo_prefactor {b s : ℝ} (hb : 0<b) (hs : 0<s) (h1 : s≤1) :
    (1-exp (-b*s))⁻¹ ≤ (1+1/b)/s := by
  have p := mul_pos hb hs
  have he : 1+b*s ≤ exp (b*s) := by linarith [add_one_le_exp (b*s)]
  have hn : 0<1-exp (-b*s) :=
    sub_pos.2 (exp_lt_one_iff.mpr (by nlinarith))
  have d : 0<1+b*s := by linarith
  have hu : 1-exp (-b*s) ≥ (b*s)/(1+b*s) := by
    rw [show -b*s= -(b*s) by ring,exp_neg]
    have hi := inv_anti₀ d he
    rw [show b*s/(1+b*s)=1-(1+b*s)⁻¹ by field_simp; ring]
    linarith
  calc (1-exp (-b*s))⁻¹ ≤ ((b*s)/(1+b*s))⁻¹ := inv_anti₀ (div_pos p d) hu
       _ = (s+1/b)/s := by field_simp; ring
       _ ≤ _ := by gcongr

private lemma envelope {M q : ℝ} (hm : 0<M) (hq : 0<q) (hk : q<saddleConstant)
    (ub : ∀ n,weight n≤M*exp (3*q*cubeScale n)) :
    π/√radius ≤ 2*q*√saddleConstant := by
  let k := saddleConstant
  let b := 1-q/k
  let B := 2*q*√k
  let D := M*(1+1/b)
  have kp : 0<k := Kpos
  have bp : 0<b := sub_pos.2 ((div_lt_one kp).mpr hk)
  have dp : 0<D := mul_pos hm (add_pos zero_lt_one (one_div_pos.mpr bp))
  have bound {s : ℝ} (hs : 0<s) (hs1 : s≤1) :
      generating (laplacePoint s) ≤ (D/s)*exp (B/√s) := by
    let a := exp (-b*s)
    have ap : 0<a := exp_pos _
    have a1 : a<1 := exp_lt_one_iff.mpr (by nlinarith [mul_pos bp hs])
    have ha := summable_geometric_of_lt_one ap.le a1
    have gen := Exact.hasSum_actual (lp_pos s).le (lp_lt hs)
    have cmp (n : ℕ) : laplacePoint s^n*probability n ≤ (M*exp (B/√s))*a^n := by
      have y := young hq.le kp hs (cube_nonneg n)
      rw [cube_cube] at y
      have e : laplacePoint s^n*probability n=weight n * exp (-(n:ℝ)*s) := by
        unfold laplacePoint weight; rw [mul_pow,←exp_nat_mul]
        rw [show (n:ℝ)*(-s) = -(n:ℝ)*s by ring]; ring
      rw [e]
      calc weight n*exp (-(n:ℝ)*s) ≤ (M*exp (3*q*cubeScale n))*exp (-(n:ℝ)*s) := by gcongr; exact ub _
           _ ≤ _ := by
             dsimp only [a,b,B]
             rw [←exp_nat_mul,mul_assoc M _ _,mul_assoc M _ _,←exp_add,←exp_add]
             apply mul_le_mul_of_nonneg_left _ hm.le
             apply exp_le_exp.mpr
             dsimp [k] at y ⊢
             nlinarith
    have H := gen.summable.tsum_le_tsum cmp (ha.mul_left (M*exp (B/√s)))
    change generating (laplacePoint s)≤_ at H
    rw [tsum_mul_left,tsum_geometric_of_lt_one ap.le a1] at H
    apply H.trans
    calc M*exp (B/√s)*(1-a)⁻¹ ≤ M*exp (B/√s)*((1+1/b)/s) := by
           gcongr; exact geo_prefactor bp hs hs1
         _ = _ := by dsimp [D]; ring
  have log_zero : Tendsto (fun s : ℝ => √s*log s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sqrt_eq_rpow,mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/2))
  have sr : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sqrt_zero] using (continuous_sqrt.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have mod := ((sr.mul_const (log D)).sub log_zero).add_const B
  simp only [zero_mul,sub_zero,zero_add] at mod
  apply le_of_tendsto_of_tendsto laplace_log mod
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with s hs hs1
  have hp : 0<s := hs
  have positiveG : 0<generating (laplacePoint s) := by rw [generating_eq (lp_pos s).le (lp_lt hp)]; positivity
  have hh := log_le_log positiveG (bound hp hs1.le)
  rw [log_mul (div_pos dp hp).ne' (exp_pos _).ne',log_div dp.ne' hp.ne',log_exp] at hh
  have mm := mul_le_mul_of_nonneg_left hh (sqrt_nonneg s)
  apply mm.trans
  apply le_of_eq
  field_simp [(sqrt_pos.2 hp).ne'] <;> ring

/-- The matching lower threshold occurs at arbitrarily large lengths. -/
theorem frequently_lower {c : ℝ} (hc : c<3*saddleConstant) :
    ∃ᶠ n : ℕ in atTop, c<log (weight n)/cubeScale n := by
  by_contra bad
  have eventually := Filter.not_frequently.mp bad
  obtain ⟨N,hN⟩ := eventually_atTop.1 eventually
  let q := (max (c/3) 0+saddleConstant)/2
  have hq : 0<q := by dsimp [q]; linarith [le_max_right (c/3) 0,Kpos]
  have mq : max (c/3) 0<saddleConstant := max_lt (by linarith) Kpos
  have hk : q<saddleConstant := by dsimp [q]; linarith
  have sq : c<3*q := by dsimp [q]; linarith [le_max_left (c/3) 0]
  let M := 1+∑ i ∈ Finset.range (N+1),weight i
  have hm : 1≤M := by dsimp [M]; exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => (wtpos i).le))
  have ub (n : ℕ) : weight n ≤ M*exp (3*q*cubeScale n) := by
    have hx : 1≤exp (3*q*cubeScale n) := one_le_exp (by positivity [cube_nonneg n])
    by_cases hn : n≤N
    · have p := Finset.single_le_sum (f:=weight) (fun i _ => (wtpos i).le)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      apply p.trans
      calc _ ≤ M := by dsimp [M]; linarith
           _ ≤ _ := le_mul_of_one_le_right (by linarith) hx
    · have hn' : 0<n := by omega
      have h := (div_le_iff₀ (cube_pos hn')).mp (le_of_not_gt (hN n (by omega)))
      have l : log (weight n) ≤ 3*q*cubeScale n :=
        h.trans (mul_le_mul_of_nonneg_right sq.le (cube_nonneg n))
      rw [←exp_log (wtpos n)]
      exact (exp_le_exp.mpr l).trans (le_mul_of_one_le_left (exp_pos _).le hm)
  have lower := envelope (by linarith : 0<M) hq hk ub
  rw [←K_eq] at lower
  nlinarith [mul_pos (sub_pos.mpr hk) (sqrt_pos.2 Kpos)]

#print axioms frequently_lower

/-- The exact upper envelope of the individual factorial-normalized
permutation counts on the stretched-exponential scale. -/
theorem stretched_limsup :
    Filter.limsup (fun n : ℕ => log (weight n)/cubeScale n) atTop = 3*saddleConstant := by
  let s := fun n : ℕ => log (weight n)/cubeScale n
  have hB : atTop.IsBoundedUnder (·≤·) s := ⟨3*saddleConstant+1,
    (eventually_upper (show 3*saddleConstant<3*saddleConstant+1 by linarith)).mono (fun _ h => h.le)⟩
  have cob : atTop.IsCoboundedUnder (·≤·) s := by
    refine ⟨0,fun b hb => ?_⟩
    have fq := frequently_lower (show 0<3*saddleConstant by linarith [Kpos])
    obtain ⟨n,hn,hh⟩ := (fq.and_eventually (show ∀ᶠ n in atTop,s n≤b from hb)).exists
    exact hn.le.trans hh
  apply le_antisymm
  · exact (limsup_le_iff cob hB).mpr (fun _ h => eventually_upper h)
  · apply le_of_forall_lt
    intro c hc
    obtain ⟨c', hcc, hc'⟩ := exists_between hc
    exact hcc.trans_le (le_limsup_of_frequently_le ((frequently_lower hc').mono (fun _ h => h.le)) hB)

#print axioms stretched_limsup
end SeparatedRises.Asymptotic
end

/-!
# Exponential rate of the logarithmic counting recurrence

Hrishikesh Huilgolkar. The recurrence comes from the differential equation
in "Two separated rises in a random permutation". This file addresses the
recurrence analytically. Its identification with the rank-insertion counts
is a separate combinatorial assertion.
-/

noncomputable section
namespace SeparatedRises.Analytic
open Finset Filter
open scoped Topology

def kernel (t : ℝ) (j : ℕ) := t^(j+1) / (j+1).factorial
def forcing (t : ℝ) (j : ℕ) := if j=1 then 0 else t^j / j.factorial

/-- The coefficients of L'(z), rescaled by tⁿ. -/
def a (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ((2*t/(n+1))*a t n +
      ∑ j : Fin (n+1), kernel t j * a t (n-j.val) + forcing t (n+1))/3
termination_by n => n
decreasing_by all_goals omega

/-- The coefficients of exp L(z), rescaled by tⁿ. -/
def b (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => t/(n+1) * ∑ j : Fin (n+1), a t j * b t (n-j.val)
termination_by n => n
decreasing_by omega

private lemma apos {t : ℝ} (ht : 0<t) (n : ℕ) : 0<a t n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a]
    | succ n =>
      rw [a]
      have h0 := ih n (by omega)
      have hsum : 0 ≤ ∑ j : Fin (n+1), kernel t j * a t (n-j.val) := by
        apply sum_nonneg
        intro j _
        exact mul_nonneg (by unfold kernel; positivity) (ih _ (by omega)).le
      have hf : 0≤forcing t (n+1) := by unfold forcing; split <;> positivity
      positivity

private lemma bpos {t : ℝ} (ht : 0<t) (n : ℕ) : 0<b t n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [b]
    | succ n =>
      rw [b]
      apply mul_pos (by positivity)
      exact Finset.sum_pos (fun j _ => mul_pos (apos ht j) (ih _ (by omega))) univ_nonempty

private lemma kernel_sum (t : ℝ) (n : ℕ) :
    ∑ j : Fin n, kernel t j = (∑ i ∈ range (n+1),t^i/(i.factorial:ℝ)) - 1 := by
  rw [sum_range_succ',← Fin.sum_univ_eq_sum_range]
  simp [kernel]

private lemma a_scale (t : ℝ) (n : ℕ) : a t n = t^n * a 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a]
    | succ n =>
      rw [a,a.eq_2]
      have hsum : (∑ j : Fin (n+1),kernel t j * a t (n-j.val)) =
          t^(n+1) * ∑ j : Fin (n+1),kernel 1 j * a 1 (n-j.val) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [ih _ (by omega)]
        unfold kernel
        have power : t^(n+1)=t^(j.val+1)*t^(n-j.val) := by
          rw [←pow_add,show j.val+1+(n-j.val)=n+1 by omega]
        rw [power]
        simp only [one_pow]
        ring
      have hf : forcing t (n+1)=t^(n+1)*forcing 1 (n+1) := by
        unfold forcing
        split <;> simp
        ring
      rw [hsum,hf,ih n (by omega),pow_succ]
      ring

private lemma b_scale (t : ℝ) (n : ℕ) : b t n = t^n * b 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [b]
    | succ n =>
      rw [b,b.eq_2]
      have e : (∑ j : Fin (n+1),a t j * b t (n-j.val)) =
          t^n * ∑ j : Fin (n+1),a 1 j * b 1 (n-j.val) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [a_scale,ih _ (by omega)]
        calc
          _ = t^(j.val+(n-j.val)) * (a 1 j * b 1 (n-j.val)) := by rw [pow_add]; ring
          _ = _ := by rw [show j.val+(n-j.val)=n by omega]
      rw [e,pow_succ]
      ring

private lemma early_upper (u : ℕ → ℝ) (M : ℝ) (N : ℕ) :
    ∃ C : ℝ, M≤C ∧ ∀ n≤N,u n≤C := by
  refine ⟨max M (((range (N+1)).image u).max' ⟨u 0,mem_image.mpr ⟨0,by simp,rfl⟩⟩),le_max_left _ _,?_⟩
  intro n hn
  exact (le_max' _ _ (mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩)).trans (le_max_right _ _)

private lemma early_lower (u : ℕ → ℝ) (pos : ∀i,0<u i) (N : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ n≤N,C≤u n := by
  let S := (range (N+1)).image u
  have hS : S.Nonempty := ⟨u 0,mem_image.mpr ⟨0,by simp,rfl⟩⟩
  refine ⟨S.min' hS,?_,?_⟩
  · obtain ⟨i,_,eq⟩ := mem_image.mp (S.min'_mem hS)
    rw [←eq]
    exact pos i
  · intro n hn
    exact min'_le _ _ (mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩)

private lemma partial_le {t : ℝ} (ht : 0<t) (N : ℕ) :
    (∑ j : Fin N,kernel t j) ≤ Real.exp t-1 := by
  rw [kernel_sum]
  linarith [Real.sum_le_exp_of_nonneg ht.le (N+1)]

private lemma forcing_le {t : ℝ} (ht : 0<t) (N : ℕ) : forcing t N ≤ Real.exp t := by
  unfold forcing
  split
  · positivity
  · exact (single_le_sum (s := range (N+1)) (f := fun i => t^i/(i.factorial:ℝ))
      (fun i _ => by positivity) (a := N) (by simp)).trans (Real.sum_le_exp_of_nonneg ht.le _)

theorem a_bounded_below_radius {t : ℝ} (ht : 0<t) (hr : t<Real.log 4) :
    ∃ C : ℝ, 0<C ∧ ∀ n,a t n≤C := by
  have hex : Real.exp t < 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hr
  let ε := (4-Real.exp t)/2
  have he : 0<ε := by dsimp [ε]; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2*t/ε)
  obtain ⟨C,hC,hsmall⟩ := early_upper (a t) (Real.exp t/ε) N
  have hc : 0<C := lt_of_lt_of_le (div_pos (Real.exp_pos _) he) hC
  refine ⟨C,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤N
    · exact hsmall n h
    cases n with
    | zero => omega
    | succ n =>
      have hn : 0<(n:ℝ)+1 := by positivity
      have heN : 2*t / ((n:ℝ)+1) ≤ ε := by
        apply (div_le_iff₀ hn).mpr
        have hlt := (div_lt_iff₀ he).mp hN
        have hnn : (N:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show N≤n+1 by omega)
        nlinarith [mul_le_mul_of_nonneg_right hnn he.le]
      have hs : (∑ j : Fin (n+1),kernel t j * a t (n-j.val)) ≤ (Real.exp t-1)*C := by
        calc
          _ ≤ ∑ j : Fin (n+1), kernel t j*C := by
            exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih _ (by omega))
              (by unfold kernel; positivity))
          _ = _ := (sum_mul ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (partial_le ht _) hc.le
      have ht0 := mul_le_mul heN (ih n (by omega)) (apos ht n).le he.le
      have hf := (div_le_iff₀ he).mp hC
      rw [a]
      have mid : ε*C+(Real.exp t-1)*C+Real.exp t ≤ 3*C := by
        dsimp [ε] at hf ⊢
        nlinarith
      linarith [forcing_le ht (n+1)]

theorem a_bounded_away_above_radius {t : ℝ} (hr : Real.log 4<t) :
    ∃ c : ℝ, 0<c ∧ ∀ n,c≤a t n := by
  have ht : 0<t := lt_trans (Real.log_pos (by norm_num)) hr
  have hex : 4<Real.exp t := (Real.log_lt_iff_lt_exp (by norm_num)).mp hr
  have hsum : HasSum (fun j : ℕ => t^j/(j.factorial:ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable t).hasSum
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hsum.tendsto_sum_nat.eventually (Ioi_mem_nhds hex))
  obtain ⟨c,hc,hsmall⟩ := early_lower (a t) (apos ht) N
  refine ⟨c,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤N
    · exact hsmall n h
    cases n with
    | zero => omega
    | succ n =>
      have hm : 4 < ∑ i ∈ range (n+1+1),t^i/(i.factorial:ℝ) := hN (n+1+1) (by omega)
      have hk : 3≤∑ j : Fin (n+1),kernel t j := by rw [kernel_sum]; linarith
      have hs : 3*c ≤ ∑ j : Fin (n+1),kernel t j * a t (n-j.val) := by
        calc
          _ ≤ (∑ j : Fin (n+1),kernel t j)*c := mul_le_mul_of_nonneg_right hk hc.le
          _ = _ := sum_mul ..
          _ ≤ _ := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih _ (by omega))
            (by unfold kernel; positivity))
      have hf : 0≤forcing t (n+1) := by unfold forcing; split <;> positivity
      have h0 : 0≤(2*t/((n:ℝ)+1))*a t n := mul_nonneg (by positivity) (apos ht n).le
      rw [a]
      linarith

private lemma scale_ratio (t u : ℝ) (hu : 0<u) (n : ℕ) :
    a t n = (t/u)^n * a u n ∧ b t n = (t/u)^n*b u n := by
  constructor
  · rw [a_scale t,a_scale u,div_pow]
    field_simp
  · rw [b_scale t,b_scale u,div_pow]
    field_simp

theorem b_bounded_below_radius {t : ℝ} (ht : 0<t) (hr : t<Real.log 4) :
    ∃ C : ℝ, 0<C ∧ ∀ n,b t n≤C := by
  obtain ⟨u,htu,hur⟩ := exists_between hr
  have hu := ht.trans htu
  let q := t/u
  have q0 : 0≤q := (div_pos ht hu).le
  have q1 : q<1 := (div_lt_one hu).mpr htu
  obtain ⟨M,hM,hbound⟩ := a_bounded_below_radius hu hur
  let B := (1-q)⁻¹*M
  have hB : 0<B := mul_pos (inv_pos.mpr (by linarith)) hM
  have hs (n : ℕ) : (∑ j : Fin n, a t j)≤B := by
    calc
      _ ≤ ∑ j : Fin n,q^j.val*M := by
        apply sum_le_sum
        intro j _
        rw [(scale_ratio t u hu j).1]
        exact mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg q0 _)
      _ = (∑ j ∈ range n,q^j)*M := by rw [←sum_mul,Fin.sum_univ_eq_sum_range]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hM.le
        rw [←tsum_geometric_of_lt_one q0 q1]
        exact Summable.sum_le_tsum _ (fun j _ => pow_nonneg q0 j) (summable_geometric_of_lt_one q0 q1)
  obtain ⟨N,hN⟩ := exists_nat_gt (t*B)
  obtain ⟨C,hC,hsmall⟩ := early_upper (b t) 1 N
  have hc : 0<C := by linarith
  refine ⟨C,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤N
    · exact hsmall n h
    cases n with
    | zero => omega
    | succ n =>
      have hsum : (∑ j : Fin (n+1),a t j*b t (n-j.val))≤B*C := by
        calc
          _ ≤ ∑ j : Fin (n+1),a t j*C := sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (ih _ (by omega)) (apos ht _).le)
          _ = _ := (sum_mul ..).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right (hs _) hc.le
      have hnn : (N:ℝ)≤(n:ℝ)+1 := by exact_mod_cast (show N≤n+1 by omega)
      rw [b]
      calc
        _ ≤ t/((n:ℝ)+1)*(B*C) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (t*B/((n:ℝ)+1))*C := by ring
        _ ≤ 1*C := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) hc.le
        _ = _ := one_mul _

private lemma b_beyond {t : ℝ} (hr : Real.log 4<t) : ∀ᶠ n in atTop, 1<b t n := by
  obtain ⟨u,hru,hut⟩ := exists_between hr
  have hu : 0<u := lt_trans (Real.log_pos (by norm_num)) hru
  have ht := hu.trans hut
  obtain ⟨c,hc,hl⟩ := a_bounded_away_above_radius hru
  let q := u/t
  have hq : 0<q := div_pos hu ht
  have hq1 : q<1 := (div_lt_one ht).mpr hut
  have hnq := tendsto_self_mul_const_pow_of_abs_lt_one (show |q|<1 by simpa [abs_of_pos hq] using hq1)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have hboth : Tendsto (fun n : ℕ => ((n:ℝ)+1)*q^n) atTop (𝓝 0) := by
    simpa [add_mul] using hnq.add hpow
  have hev := hboth.eventually (Iio_mem_nhds (mul_pos ht hc))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  apply eventually_atTop.mpr
  refine ⟨N+1,?_⟩
  rintro (_|n) hnN
  · omega
  have hn := hN n (by omega)
  change ((n:ℝ)+1)*q^n < t*c at hn
  have hscale : a u n=q^n*a t n := (scale_ratio u t ht n).1
  have hraw : (n:ℝ)+1 < t*a t n := by
    have hle := mul_le_mul_of_nonneg_left (hl n) ht.le
    rw [hscale] at hle
    exact (mul_lt_mul_iff_left₀ (pow_pos hq n)).mp
      (show ((n:ℝ)+1)*q^n < (t*a t n)*q^n by linarith [mul_assoc t (q^n) (a t n)])
  have hsingle : a t n ≤ ∑ j : Fin (n+1),a t j*b t (n-j.val) := by
    have he := single_le_sum (s := (univ : Finset (Fin (n+1)))) (f := fun j : Fin (n+1) => a t j*b t (n-j.val))
      (fun j _ => mul_nonneg (apos ht _).le (bpos ht _).le) (mem_univ (Fin.last n))
    simpa [b] using he
  rw [b]
  calc
    1 < (t*a t n)/((n:ℝ)+1) := (one_lt_div (by positivity)).mpr hraw
    _ = t/((n:ℝ)+1)*a t n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)

private lemma b_inside {t : ℝ} (ht : 0<t) (hr : t<Real.log 4) : ∀ᶠ n in atTop, b t n<1 := by
  obtain ⟨u,htu,hur⟩ := exists_between hr
  have hu := ht.trans htu
  obtain ⟨C,hC,hbound⟩ := b_bounded_below_radius hu hur
  have q0 := (div_pos ht hu).le
  have q1 := (div_lt_one hu).mpr htu
  have hsmall : Tendsto (fun n : ℕ => (t/u)^n*C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const C
  filter_upwards [hsmall.eventually (Iio_mem_nhds zero_lt_one)] with n hn
  exact lt_of_le_of_lt ((scale_ratio t u hu n).2.le.trans
    (mul_le_mul_of_nonneg_left (hbound n) (pow_nonneg q0 n))) hn

/-- Conjecture 13's exponential constant for the logarithmic recurrence. -/
theorem exponential_rate :
    Tendsto (fun n : ℕ => (b 1 n)^((n:ℝ)⁻¹)) atTop (𝓝 (Real.log 4)⁻¹) := by
  have hR : 0<Real.log 4 := Real.log_pos (by norm_num)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : x≤0
    · exact Eventually.of_forall (fun n => lt_of_le_of_lt h (Real.rpow_pos_of_pos (bpos one_pos n) _))
    have xp : 0<x := lt_of_not_ge h
    have hxi : Real.log 4 < x⁻¹ := (lt_inv_comm₀ hR xp).mpr hx
    filter_upwards [b_beyond hxi,eventually_ne_atTop 0] with n hn hn0
    rw [b_scale,inv_pow,←div_eq_inv_mul] at hn
    have hpow := (one_lt_div (pow_pos xp n)).mp hn
    have hroot := Real.rpow_lt_rpow (pow_nonneg xp.le n) hpow
      (show 0<(n:ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast xp.le hn0] at hroot
  · intro x hx
    have xp : 0<x := lt_trans (inv_pos.mpr hR) hx
    have hxi : x⁻¹<Real.log 4 := (inv_lt_comm₀ xp hR).mpr hx
    filter_upwards [b_inside (inv_pos.mpr xp) hxi,eventually_ne_atTop 0] with n hn hn0
    rw [b_scale,inv_pow,←div_eq_inv_mul] at hn
    have hpow := (div_lt_one (pow_pos xp n)).mp hn
    have hroot := Real.rpow_lt_rpow (bpos one_pos n).le hpow
      (show 0<(n:ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast xp.le hn0] at hroot

#print axioms exponential_rate
end SeparatedRises.Analytic

end

/-! # Taylor coefficient identities for the separated-rises permutation counts

Hrishikesh Huilgolkar. The real generating-function identity holds to the
right of zero. Analytic uniqueness transfers its differential equation to a
neighborhood of zero and gives coefficient relations there.
-/

noncomputable section
namespace SeparatedRises.Taylor
open SeparatedRises.Analytic
open Filter Real Set Finset
open scoped Topology ENNReal NNReal

def coeff (f : ℝ → ℝ) (n : ℕ) := iteratedDeriv n f 0 / n.factorial

private lemma prob_nonneg (n : ℕ) : 0≤probability n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma prob_le (n : ℕ) : probability n≤1 := by
  classical
  have h := Fintype.card_le_of_injective
    (Subtype.val : {p : Equiv.Perm (Fin n) // Avoids p} → Equiv.Perm (Fin n)) Subtype.val_injective
  have le : count n≤n.factorial := by simpa [count,Nat.card_eq_fintype_card,Fintype.card_perm] using h
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast le)

private lemma expansion : HasFPowerSeriesAt generating
    (FormalMultilinearSeries.ofScalars ℝ probability) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ probability
  have rad : (1:ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (r:=1) 1
    intro n
    simpa [p,FormalMultilinearSeries.ofScalars_norm,abs_of_nonneg (prob_nonneg n)] using prob_le n
  have eq : generating=p.sum := by
    funext z
    change _=FormalMultilinearSeries.ofScalarsSum probability z
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp [generating,mul_comm]
  rw [eq]
  exact (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) rad)).hasFPowerSeriesAt

theorem coeff_actual (n : ℕ) : coeff generating n=probability n := by
  have h := expansion.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries expansion
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective (𝕜:=ℝ) ℝ h) n

def logG (x : ℝ) := log (generating x)

private lemma G0 : generating 0=1 := by
  rw [generating_eq (by norm_num) (log_pos (by norm_num : (1:ℝ)<4))]
  simp [RationalLog.logarithm,RationalLog.rationalIntegral]

private lemma anG : AnalyticAt ℝ generating 0 := expansion.analyticAt
private lemma anL : AnalyticAt ℝ logG 0 := by
  exact anG.log (by rw [G0]; norm_num)

private lemma logG_right {z : ℝ} (hz : 0<z) (hR : z<radius) :
    logG =ᶠ[𝓝 z] RationalLog.logarithm := by
  filter_upwards [Ioo_mem_nhds hz hR] with x hx
  simp [logG,generating_eq hx.1.le hx.2]

/-- The ODE extends to a full neighborhood of the Taylor center. -/
theorem ode_germ :
    (fun z : ℝ => (4-exp z)*deriv logG z) =ᶠ[𝓝 0]
      (fun z => 2*logG z+2+exp z-z) := by
  have left : AnalyticAt ℝ (fun z : ℝ => (4-exp z)*deriv logG z) 0 := by
    exact (analyticAt_const.sub (analyticAt_rexp (x:=0))).mul anL.deriv
  have right : AnalyticAt ℝ (fun z : ℝ => 2*logG z+2+exp z-z) 0 := by
    exact (((analyticAt_const.mul anL).add analyticAt_const).add analyticAt_rexp).sub analyticAt_id
  apply (left.frequently_eq_iff_eventually_eq right).mp
  refine Filter.Frequently.filter_mono ?_ (nhdsWithin_mono (0:ℝ)
    (show Set.Ioi 0 ⊆ {0}ᶜ by intro x hx; exact ne_of_gt hx))
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (log_pos (by norm_num : (1:ℝ)<4))).filter_mono nhdsWithin_le_nhds]
    with z hz hr
  have eq := logG_right (show 0<z from hz) hr
  rw [eq.deriv_eq, (RationalLog.logarithm_ode hr).deriv,eq.eq_of_nhds]
  field_simp [(sub_pos.mpr ((lt_log_iff_exp_lt (by norm_num)).mp hr)).ne']

/-- A product has the ordinary coefficient convolution. -/
theorem coeff_mul {f g : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    coeff (f*g) n = ∑ i ∈ range (n+1), coeff f i*coeff g (n-i) := by
  rw [coeff,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  dsimp [coeff]
  field_simp
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0) * h

#print axioms coeff_actual
#print axioms ode_germ
#print axioms coeff_mul

theorem coeff_deriv (f : ℝ → ℝ) (n : ℕ) :
    coeff (deriv f) n = ((n:ℝ)+1)*coeff f (n+1) := by
  simp only [coeff,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

private lemma coeff_germ {f g : ℝ → ℝ} (e : f =ᶠ[𝓝 0] g) (n : ℕ) :
    coeff f n=coeff g n := by rw [coeff,coeff,e.iteratedDeriv_eq n]

private lemma coeff_add {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    coeff (f+g) n=coeff f n+coeff g n := by
  simp only [coeff,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]

private lemma coeff_sub {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    coeff (f-g) n=coeff f n-coeff g n := by
  simp only [coeff,iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,sub_div]

private lemma coeff_scale (f : ℝ→ℝ) (t : ℝ) (n : ℕ) :
    coeff (fun x => t*f x) n = t*coeff f n := by
  simp only [coeff,iteratedDeriv_const_mul_field]; ring

private lemma coeff_exp (n : ℕ) : coeff exp n=1/n.factorial := by
  have h := congrFun (iteratedDeriv_exp_const_mul n 1) 0
  simp only [one_mul,one_pow,exp_zero] at h
  simp [coeff,h]

private lemma coeff_id (n : ℕ) : coeff (id : ℝ→ℝ) n = if n=1 then 1 else 0 := by
  rcases n with _|n
  · simp [coeff]
  rcases n with _|n <;> simp [coeff,iteratedDeriv_id]

def logDerivativeCoeff := coeff (deriv logG)

/-- The derivative of the series is its logarithmic derivative times the series. -/
theorem actual_recurrence (n : ℕ) :
    ((n:ℝ)+1)*probability (n+1) =
      ∑ i ∈ range (n+1),logDerivativeCoeff i*probability (n-i) := by
  have e : deriv generating =ᶠ[𝓝 0] (deriv logG)*generating := by
    filter_upwards [anG.eventually_analyticAt,
      anG.continuousAt.eventually_ne (show generating 0≠0 by rw [G0]; norm_num)]
      with z h hz
    have de := (h.differentiableAt.hasDerivAt.log hz).deriv
    change deriv generating z=deriv (fun u => log (generating u)) z*generating z
    rw [de]
    field_simp
  have h := coeff_germ e n
  rw [coeff_deriv,coeff_actual,coeff_mul anL.deriv anG] at h
  simpa only [logDerivativeCoeff,coeff_actual] using h

/-- The three-term differential equation expressed entirely in Taylor coefficients. -/
theorem actual_log_recurrence (n : ℕ) :
    4*logDerivativeCoeff (n+1) =
      (∑ i ∈ range (n+2),(1/(i.factorial:ℝ))*logDerivativeCoeff (n+1-i))+
      2*coeff logG (n+1)+1/(n+1).factorial-(if n=0 then 1 else 0) := by
  have rel : (fun z => 4*deriv logG z) =ᶠ[𝓝 0]
      (((exp*(deriv logG) + (fun z => 2*logG z))+(fun _ => 2))+exp-(id : ℝ→ℝ)) := by
    filter_upwards [ode_germ] with z hz
    dsimp at hz ⊢
    linarith
  have h := coeff_germ rel (n+1)
  have a1 : AnalyticAt ℝ (exp*deriv logG) 0 := analyticAt_rexp.mul anL.deriv
  have a2 : AnalyticAt ℝ (fun z=>2*logG z) 0 := analyticAt_const.mul anL
  have a3 : AnalyticAt ℝ (fun _ : ℝ=> (2:ℝ)) 0 := analyticAt_const
  have a4 := (a1.add a2).add a3
  rw [coeff_scale,coeff_sub (a4.add analyticAt_rexp) analyticAt_id,
    coeff_add a4 analyticAt_rexp,coeff_add (a1.add a2) a3,coeff_add a1 a2,coeff_mul analyticAt_rexp anL.deriv,
    coeff_scale,coeff_exp,coeff_id] at h
  have hc : coeff (fun _ : ℝ => (2:ℝ)) (n+1)=0 := by simp [coeff,iteratedDeriv_const]
  simpa only [logDerivativeCoeff,coeff_exp,hc,add_zero,Nat.succ.injEq] using h

#print axioms actual_recurrence
#print axioms actual_log_recurrence
end SeparatedRises.Taylor
end

/-! # The short logarithmic recurrence counts the actual avoiders

Hrishikesh Huilgolkar. This identifies every coefficient of the recurrence,
including after rescaling the series variable by an arbitrary real factor.
-/

noncomputable section
namespace SeparatedRises.Taylor
open SeparatedRises.Analytic
open Finset Real

private lemma L0 : logG 0=0 := by
  simp [logG,generating_eq (by norm_num : (0:ℝ)≤0) (log_pos (by norm_num : (1:ℝ)<4)),
    RationalLog.logarithm,RationalLog.rationalIntegral]

private lemma A0 : logDerivativeCoeff 0=1 := by
  have h := ode_germ.eq_of_nhds
  simp [L0] at h
  change coeff (deriv logG) 0=1
  simp [coeff]
  linarith

private lemma unscaled_log (n : ℕ) :
    3*logDerivativeCoeff (n+1) =
      2/((n:ℝ)+1)*logDerivativeCoeff n +
      (∑ j : Fin (n+1),kernel 1 j*logDerivativeCoeff (n-j.val))+forcing 1 (n+1) := by
  have h := actual_log_recurrence n
  rw [Finset.sum_range_succ',←Fin.sum_univ_eq_sum_range] at h
  simp only [Nat.factorial_zero,Nat.cast_one,div_one,one_mul,Nat.sub_zero,
    Nat.add_sub_add_right] at h
  have hd := coeff_deriv logG n
  change logDerivativeCoeff n=_ at hd
  have hterm : 2/((n:ℝ)+1)*logDerivativeCoeff n=2*coeff logG (n+1) := by
    rw [hd]; field_simp
  rw [hterm]
  simp only [kernel,one_pow]
  rcases n with _|n
  · norm_num [forcing] at h ⊢
    linarith
  · simp [forcing] at h ⊢
    linarith

theorem scaled_log (t : ℝ) (n : ℕ) : a t n=t^n*logDerivativeCoeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a,A0]
    | succ n =>
      rw [a,ih n (by omega)]
      have hs : (∑ j : Fin (n+1),kernel t j*a t (n-j.val)) =
          t^(n+1)*∑ j : Fin (n+1),kernel 1 j*logDerivativeCoeff (n-j.val) := by
        rw [mul_sum]; apply sum_congr rfl
        intro j _
        rw [ih _ (by omega)]
        have hp : t^(n+1)=t^(j.val+1)*t^(n-j.val) := by
          rw [←pow_add,show j.val+1+(n-j.val)=n+1 by omega]
        rw [hp]
        simp only [kernel,one_pow]; ring
      have hf : forcing t (n+1)=t^(n+1)*forcing 1 (n+1) := by
        unfold forcing; split <;> simp <;> ring
      rw [hs,hf]
      have hc := unscaled_log n
      linear_combination -(t^(n+1)/3)*hc

/-- The rank-counted avoiders satisfy the complete logarithmic recurrence. -/
theorem scaled_actual (t : ℝ) (n : ℕ) : b t n = t^n*probability n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [b,probability,count_eq_production,production]
    | succ n =>
      rw [b]
      have hs : (∑ j : Fin (n+1),a t j*b t (n-j.val)) =
          t^n*∑ j : Fin (n+1),logDerivativeCoeff j*probability (n-j.val) := by
        rw [mul_sum]; apply sum_congr rfl
        intro j _
        rw [scaled_log,ih _ (by omega)]
        rw [show t^n=t^j.val*t^(n-j.val) by rw [←pow_add,show j.val+(n-j.val)=n by omega]]
        ring
      have hr := actual_recurrence n
      rw [←Fin.sum_univ_eq_sum_range] at hr
      rw [hs,←hr,pow_succ]
      field_simp <;> ring

#print axioms scaled_log
#print axioms scaled_actual
end SeparatedRises.Taylor
end

/-! # A uniform smoothing estimate at the convergence radius

Hrishikesh Huilgolkar. The first two moments of the exponential weights
bound the omitted tail in the logarithmic-derivative recurrence.
-/

noncomputable section
namespace SeparatedRises.Smoothing
open SeparatedRises.Analytic
open Finset Filter Real
open scoped Topology

private def R := log 4
private lemma rp : 0<R := log_pos (by norm_num)
private def w (j : ℕ) := R^j/(j.factorial:ℝ)
private lemma wp (j : ℕ) : 0≤w j := div_nonneg (pow_nonneg rp.le _) (Nat.cast_nonneg _)
private lemma exp_sum : HasSum w 4 := by
  have h : HasSum (fun j : ℕ => R^j/(j.factorial:ℝ)) (exp R) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable R).hasSum
  change HasSum (fun j : ℕ => R^j/(j.factorial:ℝ)) 4
  rwa [show exp R=4 by exact Real.exp_log (by norm_num)] at h

private lemma mass (n : ℕ) (hn : 2*R ≤ (n:ℝ)+2) :
    3 ≤ 2*R/((n:ℝ)+1)+∑ j : Fin (n+1),kernel R j := by
  let D := R^2/(((n:ℝ)+1)*(n+2))
  have dp : 0≤D := by dsimp [D]; positivity
  have point (i : ℕ) : w (i+(n+2)) ≤ D*w (i+n) := by
    rw [show i+(n+2)=(i+n)+1+1 by omega]
    dsimp [w,D]
    rw [Nat.factorial_succ,Nat.factorial_succ,pow_succ,pow_succ]
    push_cast
    field_simp
    nlinarith [mul_nonneg (pow_nonneg rp.le (i+n)) (sq_nonneg R),
      mul_nonneg (mul_nonneg (pow_nonneg rp.le (i+n)) (sq_nonneg R))
        (show 0≤ ((i:ℝ)+n+1)*((i:ℝ)+n+2)-((n:ℝ)+1)*(n+2) by
           nlinarith [Nat.cast_nonneg (α:=ℝ) i,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) n),sq_nonneg (i:ℝ)])]
  have ss (k : ℕ) := (summable_nat_add_iff k).mpr exp_sum.summable
  have ts := (ss (n+2)).tsum_le_tsum point ((ss n).mul_left D)
  rw [tsum_mul_left] at ts
  have part (k : ℕ) : (∑ j ∈ range k,w j)+(∑' i : ℕ,w (i+k))=4 :=
    (exp_sum.summable.sum_add_tsum_nat_add k).trans exp_sum.tsum_eq
  have tail : (∑' i : ℕ,w (i+n)) ≤4 := by linarith [part n,sum_nonneg (fun j _ => wp j) (s:=range n)]
  have small : D*4 ≤ 2*R/((n:ℝ)+1) := by
    dsimp [D]; field_simp; nlinarith [mul_nonneg rp.le (sub_nonneg.mpr hn)]
  have h := (ts.trans (mul_le_mul_of_nonneg_left tail dp)).trans small
  have ker : (∑ j : Fin (n+1),kernel R j) = (∑ i ∈ range (n+2),w i)-1 := by
    rw [sum_range_succ',←Fin.sum_univ_eq_sum_range]; simp [kernel,w]
  rw [ker]
  linarith [part (n+2)]

private lemma apos (n : ℕ) : 0<a R n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [a]
    | succ n =>
      rw [a]
      have ht := rp
      have h0 := ih n (by omega)
      have hs : 0≤∑ j : Fin (n+1),kernel R j*a R (n-j.val) :=
        sum_nonneg (fun j _ => mul_nonneg (by unfold kernel; positivity) (ih _ (by omega)).le)
      have hf : 0≤forcing R (n+1) := by unfold forcing; split <;> positivity
      positivity

/-- All coefficients of the derivative of the logarithm, rescaled at log 4,
remain above a single strictly positive constant. -/
theorem radius_lower : ∃ c : ℝ, 0<c ∧ ∀ n,c≤a (log 4) n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*R)
  let S := (range (N+1)).image (a R)
  have hS : S.Nonempty := ⟨a R 0,mem_image.mpr ⟨0,by simp,rfl⟩⟩
  let c := S.min' hS
  have cp : 0<c := by
    obtain ⟨i,_,e⟩ := mem_image.mp (S.min'_mem hS)
    change 0<S.min' hS
    rw [←e]; exact apos i
  refine ⟨c,cp,?_⟩
  intro n
  change c≤a R n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤N
    · exact min'_le _ _ (mem_image.mpr ⟨n,mem_range.mpr (by omega),rfl⟩)
    cases n with
    | zero => omega
    | succ n =>
      have hN' : (N:ℝ)≤n+1 := by exact_mod_cast (show N≤n+1 by omega)
      have ht := rp
      have hk := mass n (by linarith)
      have ss : (∑ j : Fin (n+1),kernel R j)*c ≤ ∑ j : Fin (n+1),kernel R j*a R (n-j.val) := by
        rw [sum_mul]
        exact sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (ih _ (by omega)) (by unfold kernel; positivity))
      have hf : 0≤forcing R (n+1) := by unfold forcing; split <;> positivity
      have hx := mul_le_mul_of_nonneg_left (ih n (by omega)) (show 0≤2*R/((n:ℝ)+1) by positivity)
      rw [a]
      linarith [mul_le_mul_of_nonneg_right hk cp.le]

#print axioms radius_lower
end SeparatedRises.Smoothing
end

/-! # Growth of the cumulative rescaled permutation counts

Hrishikesh Huilgolkar. Three radii isolate a band of indices ending at the
chosen cutoff. Their exponential rates determine the sum at every cutoff.
-/

noncomputable section
namespace SeparatedRises.Asymptotic
open Finset Filter Real
open SeparatedRises.Analytic
open scoped Topology

def cumulative (n : ℕ) := ∑ j ∈ range (n+1),weight j
private def L (s : ℝ) := generating (laplacePoint s)

private lemma Lpos {s : ℝ} (hs : 0<s) : 0<L s := by
  rw [L,generating_eq (lp_pos _).le (lp_lt hs)]; positivity

private lemma LH {s : ℝ} (hs : 0<s) :
    HasSum (fun j : ℕ => weight j*exp (-(j:ℝ)*s)) (L s) := by
  have h := Exact.hasSum_actual (lp_pos s).le (lp_lt hs)
  rw [←generating_eq (lp_pos s).le (lp_lt hs)] at h
  apply h.congr_fun
  intro n
  symm
  change laplacePoint s^n*probability n=weight n*exp (-(n:ℝ)*s)
  simp [laplacePoint,weight,mul_pow,←exp_nat_mul,mul_comm,mul_assoc,mul_left_comm]

private lemma split (n : ℕ) (v : ℝ) {u s r : ℝ} (hu : 0<u) (hus : u<s) (hsr : s<r) :
    L s ≤ exp (v*n*(r-s))*L r + exp (-v*n*s)*cumulative n + exp (-(n:ℝ)*(s-u))*L u := by
  let fc (j : ℕ) := if j≤n then weight j else 0
  have hf : HasSum fc (cumulative n) := by
    have g : HasSum fc (∑ j ∈ range (n+1),fc j) :=
      hasSum_sum_of_ne_finset_zero fun j hj => by simp [fc,show ¬j≤n by simpa using hj]
    have hsum : (∑ j ∈ range (n+1),fc j)=cumulative n := by
      apply sum_congr rfl
      intro j hj
      exact if_pos (Nat.le_of_lt_succ (mem_range.mp hj))
    rwa [hsum] at g
  have hs := hu.trans hus
  have h := (((LH (hs.trans hsr)).mul_left (exp (v*n*(r-s)))).add
    (hf.mul_left (exp (-v*n*s)))).add ((LH hu).mul_left (exp (-(n:ℝ)*(s-u))))
  apply hasSum_le _ (LH hs) h
  intro j
  change weight j*exp (-(j:ℝ)*s) ≤
    exp (v*n*(r-s))*(weight j*exp (-(j:ℝ)*r))+exp (-v*n*s)*fc j+
    exp (-(n:ℝ)*(s-u))*(weight j*exp (-(j:ℝ)*u))
  have wp := (wtpos j).le
  have fn : 0≤fc j := by dsimp [fc]; split <;> positivity
  have in1 : 0≤exp (v*n*(r-s))*(weight j*exp (-(j:ℝ)*r)) := by positivity
  have in2 : 0≤exp (-v*n*s)*fc j := by positivity
  have in3 : 0≤exp (-(n:ℝ)*(s-u))*(weight j*exp (-(j:ℝ)*u)) := by positivity
  by_cases early : (j:ℝ)≤v*n
  · have hh : -(j:ℝ)*s ≤ v*n*(r-s)-(j:ℝ)*r := by nlinarith [mul_nonneg (sub_nonneg.mpr early) (sub_nonneg.mpr hsr.le)]
    have hh' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) wp
    rw [sub_eq_add_neg,exp_add,←neg_mul] at hh'
    linarith [show weight j*exp (v*n*(r-s))*exp (-(j:ℝ)*r)=exp (v*n*(r-s))*(weight j*exp (-(j:ℝ)*r)) by ring]
  · by_cases mid : j≤n
    · have hh := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (show -(j:ℝ)*s ≤ -v*n*s by nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge early)) hs.le])) wp
      have hh' : fc j=weight j := if_pos mid
      rw [hh'] at *
      linarith [mul_comm (weight j) (exp (-v*n*s))]
    · have jn : (n:ℝ)≤j := by exact_mod_cast (le_of_not_ge mid)
      have hh : -(j:ℝ)*s ≤ -(n:ℝ)*(s-u)-(j:ℝ)*u := by nlinarith [mul_nonneg (sub_nonneg.mpr jn) (sub_nonneg.mpr hus.le)]
      have hh' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hh) wp
      rw [sub_eq_add_neg,exp_add,←neg_mul] at hh'
      linarith [show weight j*exp (-(n:ℝ)*(s-u))*exp (-(j:ℝ)*u)=exp (-(n:ℝ)*(s-u))*(weight j*exp (-(j:ℝ)*u)) by ring]

private lemma tilt_limit {k : ℝ} (hp : 0<k) :
    Tendsto (fun n : ℕ => log (L (trial k n))/cubeScale n) atTop (𝓝 ((π/√radius)/√k)) := by
  apply ((laplace_log.comp (trial_tendsto hp)).div_const (√k)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have cn := cube_pos hn
  change √(trial k n)*log (L (trial k n))/√k=_
  rw [trial,sqrt_div hp.le,Real.sqrt_sq cn.le]
  field_simp [cn.ne',(sqrt_pos.2 hp).ne'] <;> ring

private lemma tilt_const {t : ℝ} (ht : 0<t) :
    (π/√radius)/√(saddleConstant/t^2)=2*saddleConstant*t := by
  rw [sqrt_div Kpos.le,sqrt_sq ht.le,←K_eq]
  field_simp [ht.ne',(sqrt_pos.2 Kpos).ne'] <;> ring

private lemma mul_trial (n : ℕ) (hn : 0<n) (k : ℝ) :
    (n:ℝ)*trial k n=k*cubeScale n := by
  rw [trial,←cube_cube n]
  field_simp [(cube_pos hn).ne'] <;> ring

private lemma cumul_pos (n : ℕ) : 0<cumulative n := by
  apply Finset.sum_pos' (fun j _=> (wtpos j).le)
  exact ⟨0,by simp,wtpos 0⟩

private lemma window {t c : ℝ} (hp : 0<t) (ht : t<1)
    (hc : c<saddleConstant*(2*t+t^4)) :
    ∀ᶠ n : ℕ in atTop, c<log (cumulative n)/cubeScale n := by
  let k := saddleConstant
  let a := k/t^4
  let b := k/t^2
  have kp : 0<k := Kpos
  have ap : 0<a := div_pos kp (by positivity)
  have bp : 0<b := div_pos kp (by positivity)
  have kb : k<b := by
    dsimp [b]; apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith [mul_pos kp (show 0<1-t^2 by nlinarith [mul_pos (sub_pos.mpr ht) (show 0<1+t by linarith)])]
  have ba : b<a := by
    dsimp [a,b]; apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_pos (mul_pos kp (sq_pos_of_pos hp)) (show 0<1-t^2 by nlinarith [mul_pos (sub_pos.mpr ht) (show 0<1+t by linarith)])]
  have Ca : (π/√radius)/√a=2*k*t^2 := by
    dsimp [a,k]
    convert tilt_const (sq_pos_of_pos hp) using 1 <;> ring_nf
  have Cb : (π/√radius)/√b=2*k*t := tilt_const hp
  have Ck : (π/√radius)/√k=2*k := by rw [←K_eq]; field_simp [(sqrt_pos.2 kp).ne']; ring
  have low := (tilt_limit ap).const_add (t^6*(a-b))
  have high := (tilt_limit kp).const_add (-(b-k))
  have center := tilt_limit bp
  rw [Ca] at low
  rw [Ck] at high
  rw [Cb] at center
  have t4 : t^4≠0 := pow_ne_zero _ hp.ne'
  have t2 : t^2≠0 := pow_ne_zero _ hp.ne'
  have e1 : t^6*(a-b)+2*k*t^2<2*k*t := by
    have e : 2*k*t-(t^6*(a-b)+2*k*t^2) = k*t*(1-t)^2*(t+2) := by
      dsimp [a,b]; field_simp [t4,t2] <;> ring
    have hh : 0<k*t*(1-t)^2*(t+2) := by positivity [sub_pos.mpr ht]
    linarith
  have e2 : -(b-k)+2*k<2*k*t := by
    have e : 2*k*t-(-(b-k)+2*k) = k*(1-t)^2*(2*t+1)/t^2 := by
      dsimp [b]; field_simp [t2] <;> ring
    have hh : 0<k*(1-t)^2*(2*t+1)/t^2 := by positivity [sub_pos.mpr ht]
    linarith
  have e3 : c-t^6*b<2*k*t := by
    have e : t^6*b=k*t^4 := by dsimp [b]; field_simp [t2] <;> ring
    dsimp [k] at e ⊢
    rw [e]; linarith
  obtain ⟨p,hp1,hp2⟩ := exists_between (max_lt e1 (max_lt e2 e3))
  have p1 := (le_max_left _ _).trans_lt hp1
  have p2 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hp1
  have p3 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hp1
  have dwarf := tendsto_const_nhds.div_atTop (a:=log 3) cube_infty
  have dom := (center.sub dwarf).eventually_const_lt (show p<2*k*t-0 by simpa using hp2)
  filter_upwards [low.eventually_lt_const p1,high.eventually_lt_const p2,dom,
    eventually_gt_atTop (0:ℕ)] with n hn1 hn2 hn3 hn
  let N := cubeScale n
  have np : 0<N := cube_pos hn
  have tr (x : ℝ) (hx : 0<x) : 0<trial x n := div_pos hx (sq_pos_of_pos np)
  have hsum := split (u:=trial k n) (s:=trial b n) (r:=trial a n) n (t^6) (tr k kp)
    ((div_lt_div_iff_of_pos_right (sq_pos_of_pos np)).mpr kb)
    ((div_lt_div_iff_of_pos_right (sq_pos_of_pos np)).mpr ba)
  have rest {x y : ℝ} (hy : 0<y) (h : x+log y/N<p) : exp (x*N)*y < exp (p*N) := by
    conv_lhs => rhs; rw [←exp_log hy]
    rw [←exp_add]
    apply exp_lt_exp.mpr
    have xh := (div_lt_iff₀ np).mp (show log y/N<p-x by linarith)
    linarith
  have h1 := rest (Lpos (tr a ap)) hn1
  have h2 := rest (Lpos (tr k kp)) hn2
  change p < log (L (trial b n))/N-log 3/N at hn3
  rw [←sub_div] at hn3
  have h3 : 3*exp (p*N)<L (trial b n) := by
    calc (3:ℝ)*exp (p*N)=exp (log 3+p*N) := by rw [exp_add,exp_log (by norm_num : 0<(3:ℝ))]
         _ < exp (log (L (trial b n))) := exp_lt_exp.mpr (by linarith [(lt_div_iff₀ np).mp hn3])
         _ = _ := exp_log (Lpos (tr b bp))
  have m0 := mul_trial n hn k
  have m1 := mul_trial n hn a
  have m2 := mul_trial n hn b
  change (n:ℝ)*trial k n=k*N at m0
  change (n:ℝ)*trial a n=a*N at m1
  change (n:ℝ)*trial b n=b*N at m2
  rw [show t^6*n*(trial a n-trial b n)=t^6*(a-b)*N by linear_combination t^6*m1-t^6*m2,
    show -(n:ℝ)*(trial b n-trial k n)=-(b-k)*N by linear_combination m0-m2,
    show -t^6*n*trial b n=(-t^6*b)*N by linear_combination -t^6*m2] at hsum
  by_contra small
  have h := le_of_not_gt small
  have mid := rest (cumul_pos n) (show -t^6*b+log (cumulative n)/N<p by linarith)
  linarith

/-- Every sufficiently long initial segment reaches the sharp stretched scale. -/
theorem cumulative_lower {c : ℝ} (hc : c<3*saddleConstant) :
    ∀ᶠ n : ℕ in atTop, c<log (cumulative n)/cubeScale n := by
  have cont : Continuous (fun t : ℝ => saddleConstant*(2*t+t^4)) := by fun_prop
  have h := (cont.continuousAt (x:=1)).tendsto.eventually_const_lt
    (show c<saddleConstant*(2*1+1^4) by linarith)
  have h' : ∀ᶠ t : ℝ in 𝓝[<] 1,c<saddleConstant*(2*t+t^4) := h.filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ t : ℝ in 𝓝[<] 1,t<1 := self_mem_nhdsWithin
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] 1,0<t :=
    (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hc',ht,hp⟩ := (h'.and (hlt.and hpos)).exists
  exact window hp ht hc'

#print axioms cumulative_lower

end SeparatedRises.Asymptotic
end

/-! # The individual stretched-exponential rate at every length

Hrishikesh Huilgolkar. The positive lower bound for all coefficients of
the logarithmic derivative transfers cumulative estimates to each integer
coefficient of the actual permutation series.
-/

noncomputable section
namespace SeparatedRises.Asymptotic
open Finset Filter Real
open SeparatedRises.Analytic
open scoped Topology

/-- One coefficient dominates the full preceding sum, up to a linear factor. -/
theorem smoothing : ∃ C : ℝ,0<C ∧ ∀ n,C*cumulative n≤((n:ℝ)+1)*weight (n+1) := by
  obtain ⟨c,cp,ha⟩ := Smoothing.radius_lower
  refine ⟨radius*c,mul_pos Rpos cp,?_⟩
  intro n
  have e (j : ℕ) : b radius j=weight j := Taylor.scaled_actual radius j
  have recurrence := b.eq_2 radius n
  rw [e] at recurrence
  have hs : c*cumulative n≤∑ j : Fin (n+1),a radius j*b radius (n-j.val) := by
    calc
      c*cumulative n = ∑ j : Fin (n+1),c*weight (n-j.val) := by
        unfold cumulative
        rw [←sum_range_reflect (f:=weight) (n:=n+1),mul_sum,←Fin.sum_univ_eq_sum_range]
        simp
      _ ≤ _ := sum_le_sum fun j _ => by rw [e]; exact mul_le_mul_of_nonneg_right (ha _) (wtpos _).le
  have hh := mul_le_mul_of_nonneg_left hs Rpos.le
  rw [recurrence]
  calc (radius*c)*cumulative n = radius*(c*cumulative n) := by ring
       _ ≤ _ := hh
       _ = _ := by field_simp

private lemma next_cube (n : ℕ) : cubeScale (n+1)≤cubeScale n+1 := by
  have h := cube_cube n
  have hh := cube_cube (n+1)
  push_cast at hh
  have a := cube_nonneg n
  have b := cube_nonneg (n+1)
  by_contra bad
  have u := pow_lt_pow_left₀ (lt_of_not_ge bad) (show 0≤cubeScale n+1 by linarith) (by decide : 3≠0)
  nlinarith [sq_nonneg (cubeScale n)]

private lemma error_limit (c B : ℝ) :
    Tendsto (fun n : ℕ => (c+log 2+3*log (cubeScale n)-log B)/cubeScale n) atTop (𝓝 0) := by
  have l := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp cube_infty)
  have h := (tendsto_const_nhds.div_atTop (a:=c+log 2-log B) cube_infty).add (l.const_mul 3)
  simp only [mul_zero,add_zero] at h
  apply h.congr' (Eventually.of_forall (fun n => by dsimp; ring))

/-- The lower threshold now holds at every sufficiently large length. -/
theorem eventually_lower {c : ℝ} (hc : c<3*saddleConstant) :
    ∀ᶠ n : ℕ in atTop, c<log (weight n)/cubeScale n := by
  obtain ⟨B,bp,hs⟩ := smoothing
  let p := max 0 c
  have pp : 0≤p := le_max_left _ _
  obtain ⟨q,hq,qK⟩ := exists_between (max_lt (show 0<3*saddleConstant by linarith [Kpos]) hc)
  have ee := (error_limit p B).eventually_lt_const (show 0<q-p by linarith)
  suffices hh : ∀ᶠ n : ℕ in atTop, c<log (weight (n+1))/cubeScale (n+1) by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hh
    refine eventually_atTop.mpr ⟨N+1,?_⟩
    rintro (_|n) hn
    · omega
    · exact hN n (by omega)
  filter_upwards [cumulative_lower qK,ee,eventually_gt_atTop (0:ℕ)] with n hn he hn0
  have np := cube_pos hn0
  have npn := cube_pos (show 0<n+1 by omega)
  have cx : 0<cumulative n := by
    apply sum_pos' (fun j _=> (wtpos j).le)
    exact ⟨0,by simp,wtpos 0⟩
  have lb := log_le_log (mul_pos bp cx) (hs n)
  rw [log_mul bp.ne' cx.ne', log_mul (by positivity : (n:ℝ)+1≠0) (wtpos _).ne'] at lb
  have ln : log ((n:ℝ)+1)≤log 2+3*log (cubeScale n) := by
    have nn : (1:ℝ)≤n := by exact_mod_cast hn0
    have cmp := log_le_log (by positivity : 0<(n:ℝ)+1) (show (n:ℝ)+1≤2*n by linarith)
    apply cmp.trans_eq
    rw [log_mul (by norm_num) (by linarith),←cube_cube n,log_pow]
    norm_num
  have sc := mul_le_mul_of_nonneg_left (next_cube n) pp
  have cp := le_max_right 0 c
  apply (lt_div_iff₀ npn).mpr
  exact (mul_le_mul_of_nonneg_right cp npn.le).trans_lt (by
    nlinarith [(div_lt_iff₀ np).mp he, (lt_div_iff₀ np).mp hn])

/-- The conjectured stretched-exponential factor has this logarithmic
asymptotic for the individual coefficients at every length. -/
theorem stretched_limit :
    Tendsto (fun n : ℕ => log (weight n)/cubeScale n) atTop (𝓝 (3*saddleConstant)) :=
  tendsto_order.mpr ⟨fun _ h => eventually_lower h,fun _ h => eventually_upper h⟩

/-- The stretched-exponential base in the authors' Conjecture 14. -/
theorem stretched_base :
    Tendsto (fun n : ℕ => (weight n)^((cubeScale n)⁻¹)) atTop (𝓝 (exp (3*saddleConstant))) := by
  apply (continuous_exp.continuousAt.tendsto.comp stretched_limit).congr'
  exact Eventually.of_forall (fun n => by
    simp only [Function.comp_apply,Real.rpow_def_of_pos (wtpos n),div_eq_mul_inv])

#print axioms smoothing
#print axioms stretched_limit
#print axioms stretched_base
end SeparatedRises.Asymptotic
end
