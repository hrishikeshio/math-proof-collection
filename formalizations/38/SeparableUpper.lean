import SchroederInterior

/-!
An upper bound for the actual separable derangement proportion from finite
largest-child records and a quantitative spine survival estimate.
-/

noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace SeparableSource.SchroederChildren

def SpineRecord.depth : {positive : Bool} → SpineRecord positive → ℕ
  | _, .stop _ => 0
  | _, .step _ tail => tail.depth + 1

private theorem strict_mark_unique {α : Type*} (size : α → ℕ)
    {before after before' after' : List α} {a a' : α}
    (he : before ++ a :: after = before' ++ a' :: after')
    (ha : ∀ x ∈ before ++ after, size x < size a)
    (ha' : ∀ x ∈ before' ++ after', size x < size a') :
    before = before' ∧ a = a' ∧ after = after' := by
  induction before generalizing before' with
  | nil =>
    cases before' with
    | nil =>
      obtain ⟨h, h'⟩ := List.cons.inj he
      exact ⟨rfl, h, h'⟩
    | cons x xs =>
      obtain ⟨h, h'⟩ := List.cons.inj he
      have hl := ha' a (by simp [h])
      have hr := ha a' (by rw [List.nil_append, h']; simp)
      omega
  | cons x xs ih =>
    cases before' with
    | nil =>
      obtain ⟨h, h'⟩ := List.cons.inj he
      have hl := ha a' (by simp [← h])
      have hr := ha' a (by rw [List.nil_append, ← h']; simp)
      omega
    | cons y ys =>
      obtain ⟨h, h'⟩ := List.cons.inj he
      obtain ⟨hxs, ha, ht⟩ := ih h'
        (fun z hz => ha z (List.mem_cons_of_mem _ hz))
        (fun z hz => ha' z (List.mem_cons_of_mem _ hz))
      exact ⟨by rw [h, hxs], ha, ht⟩

/-- A filling that follows strict largest children identifies its record at
every prescribed depth. Ties are never used. -/
theorem SpineRecord.unique_of_followsLargest {positive : Bool}
    (a b : SpineRecord positive) (ta : FittingTree a.bottomSign)
    (tb : FittingTree b.bottomSign) (hd : a.depth = b.depth)
    (ha : a.followsLargest ta) (hb : b.followsLargest tb)
    (hfill : a.fill ta = b.fill tb) : a = b := by
  induction a with
  | stop p =>
    cases b with
    | stop => rfl
    | step root tail => simp [SpineRecord.depth] at hd
  | @step positive ra a ih =>
    cases b with
    | stop => simp [SpineRecord.depth] at hd
    | step rb b =>
      change (∀ x ∈ ra.before ++ ra.after, x.1 < (a.fill ta).1.1) ∧ a.followsLargest ta at ha
      change (∀ x ∈ rb.before ++ rb.after, x.1 < (b.fill tb).1.1) ∧ b.followsLargest tb at hb
      have he := congrArg (fun t : FittingTree positive => childrenFor positive t.1.2) hfill
      change childrenFor positive (ra.fill (a.fill ta).1 _).1.2 =
        childrenFor positive (rb.fill (b.fill tb).1 _).1.2 at he
      rw [ra.fill_children, rb.fill_children] at he
      obtain ⟨hbefore, hchild, hafter⟩ := strict_mark_unique Sigma.fst he ha.1 hb.1
      have hroot : ra = rb := by
        cases ra
        cases rb
        simp_all only
      have htail : a = b := ih b ta tb (by simpa [SpineRecord.depth] using hd)
        ha.2 hb.2 (Subtype.ext hchild)
      rw [hroot, htail]

abbrev SignedPerm (positive : Bool) (n : ℕ) :=
  {p : Equiv.Perm (Fin n) // Separable p ∧ signCut positive p}

private abbrev Terminal {positive : Bool} (record : SpineRecord positive) (n : ℕ) :=
  {t : FittingTree record.bottomSign // t.1.1 = n - record.sideSize}

private def completeAt {positive : Bool} (record : SpineRecord positive) (n : ℕ)
    (hsize : record.sideSize ≤ n) (t : Terminal record n) :
    {u : FittingTree positive // u.1.1 = n} :=
  ⟨record.fill t.1, by rw [record.fill_size, t.2, Nat.sub_add_cancel hsize]⟩

private theorem fittingPermEquiv_miss {n : ℕ} (hn : 2 ≤ n) (positive : Bool)
    (t : {u : FittingTree positive // u.1.1 = n}) (d : ℤ) :
    miss (fittingPermEquiv hn positive t).1 d ↔ miss t.1.1.2.toPerm d := by
  obtain ⟨⟨⟨k, t⟩, ht⟩, e⟩ := t
  change k = n at e
  subst k
  rfl

/-- Hit records of equal depth with strict-largest completions are disjoint.
Every completion of such a record contributes an actual nonderangement. -/
theorem finite_hit_count {positive : Bool} {n : ℕ} (hn : 2 ≤ n) (depth : ℕ)
    (records : Finset (SpineRecord positive))
    (hdepth : ∀ r ∈ records, r.depth = depth)
    (hsize : ∀ r ∈ records, r.sideSize < n - r.sideSize ∧ 2 ≤ n - r.sideSize)
    (hhit : ∀ r ∈ records, ¬ r.directSidesMiss 0) :
    (∑ r ∈ records, Nat.card (SignedPerm r.bottomSign (n - r.sideSize))) ≤
      Nat.card {p : SignedPerm positive n // ¬ miss p.1 0} := by
  classical
  let : ∀ r : {r // r ∈ records}, Fintype (Terminal r.1 n) := fun r =>
    Fintype.ofEquiv _ (fittingPermEquiv (hsize r.1 r.2).2 r.1.bottomSign).symm
  let complete (r : {r // r ∈ records}) (t : Terminal r.1 n) :=
    completeAt r.1 n (by have := (hsize r.1 r.2).1; omega) t
  let fill : (Σ r : {r // r ∈ records}, Terminal r.1 n) →
      {p : SignedPerm positive n // ¬ miss p.1 0} := fun x =>
    ⟨fittingPermEquiv hn positive (complete x.1 x.2), by
      intro hm
      have hf := (fittingPermEquiv_miss hn positive (complete x.1 x.2) 0).1 hm
      have hinside : |(0 : ℤ)| + (x.1.1.sideSize : ℤ) ≤ (x.2.1.1.1 : ℤ) := by
        have hs := (hsize x.1.1 x.1.2).1
        have hterm := x.2.2
        simp only [abs_zero, zero_add]
        exact_mod_cast (show x.1.1.sideSize ≤ x.2.1.1.1 by omega)
      have hm' : miss (x.1.1.fill x.2.1).1.2.toPerm 0 := hf
      exact hhit x.1.1 x.1.2 ((x.1.1.fill_miss_iff_of_interior x.2.1 0 hinside).1 hm').1⟩
  have hinj : Function.Injective fill := by
    rintro ⟨r, t⟩ ⟨s, u⟩ eq
    have hf := (fittingPermEquiv hn positive).injective (congrArg Subtype.val eq)
    have hfilled : r.1.fill t.1 = s.1.fill u.1 := congrArg Subtype.val hf
    have ht : r.1.sideSize < t.1.1.1 := by rw [t.2]; exact (hsize r.1 r.2).1
    have hu : s.1.sideSize < u.1.1.1 := by rw [u.2]; exact (hsize s.1 s.2).1
    have hrec : r = s := Subtype.ext (r.1.unique_of_followsLargest s.1 t.1 u.1
      ((hdepth r.1 r.2).trans (hdepth s.1 s.2).symm)
      (r.1.followsLargest_of_sideSize_lt t.1 ht)
      (s.1.followsLargest_of_sideSize_lt u.1 hu) hfilled)
    subst s
    have hterminal : t = u := Subtype.ext (r.1.fill_injective hfilled)
    cases hterminal
    rfl
  have hcount := Fintype.card_le_of_injective fill hinj
  rw [Fintype.card_sigma, ← Nat.card_eq_fintype_card] at hcount
  have hfiber (r : {r // r ∈ records}) : Fintype.card (Terminal r.1 n) =
      Nat.card (SignedPerm r.1.bottomSign (n - r.1.sideSize)) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (fittingPermEquiv (hsize r.1 r.2).2 r.1.bottomSign)
  simp_rw [hfiber] at hcount
  rwa [← Finset.sum_attach records, Finset.attach_eq_univ]

def signedMiss (positive : Bool) (n : ℕ) : ℝ :=
  if positive then directQ n 0 else skewQ n 0

private theorem signedMiss_eq (positive : Bool) (n : ℕ) : signedMiss positive n =
    (Nat.card {p : SignedPerm positive n // miss p.1 0} : ℝ) /
      (Nat.card (SignedPerm positive n) : ℝ) := by
  let e : {p : SignedPerm positive n // miss p.1 0} ≃
      {p : Equiv.Perm (Fin n) // (Separable p ∧ miss p 0) ∧ signCut positive p} :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2.1, p.2⟩, p.1.2.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1.1, p.2.2⟩, p.2.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  cases positive <;> rfl

/-- Summing the actual finite probabilities of the disjoint hit records gives
an upper bound for derangements in either signed class. -/
theorem signedMiss_le_of_hit_records {positive : Bool} {n : ℕ} (hn : 2 ≤ n) (depth : ℕ)
    (records : Finset (SpineRecord positive))
    (hdepth : ∀ r ∈ records, r.depth = depth)
    (hsize : ∀ r ∈ records, r.sideSize < n - r.sideSize ∧ 2 ≤ n - r.sideSize)
    (hhit : ∀ r ∈ records, ¬ r.directSidesMiss 0) :
    signedMiss positive n ≤ 1 - ∑ r ∈ records,
      (Nat.card (SignedPerm r.bottomSign (n - r.sideSize)) : ℝ) /
        (Nat.card (SignedPerm positive n) : ℝ) := by
  classical
  have hcard := Nat.card_congr (Equiv.sumCompl (fun p : SignedPerm positive n => miss p.1 0))
  rw [Nat.card_sum] at hcard
  have hc := finite_hit_count hn depth records hdepth hsize hhit
  rw [signedMiss_eq, ← Finset.sum_div]
  by_cases h : Nat.card (SignedPerm positive n) = 0
  · simp only [h, Nat.cast_zero, div_zero, sub_zero, zero_le_one]
  · have hpos : (0 : ℝ) < Nat.card (SignedPerm positive n) := by
      exact_mod_cast Nat.pos_of_ne_zero h
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hpos, one_mul]
    exact_mod_cast (show Nat.card {p : SignedPerm positive n // miss p.1 0} +
      (∑ r ∈ records, Nat.card (SignedPerm r.bottomSign (n - r.sideSize))) ≤
      Nat.card (SignedPerm positive n) by omega)

def criticalRadius : ℝ := 3 - 2 * Real.sqrt 2

def sizeError (ε : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-ε)

/-- `coverage` is the infinite-spine cutoff tail. `survival` is the killed-spine
estimate. These are quantified for the same family of concrete records. -/
structure CowanPrefixInputs (β ε : ℝ) where
  tailConstant : ℝ
  survivalConstant : ℝ
  tail_nonneg : 0 ≤ tailConstant
  survival_nonneg : 0 ≤ survivalConstant
  depth : ℕ → ℕ
  records (positive : Bool) (n : ℕ) : Finset (SpineRecord positive)
  fixedDepth : ∀ positive n r, r ∈ records positive n → r.depth = depth n
  eligible : ∀ positive n r, r ∈ records positive n → r.sideSize ≤ n / 4
  coverage : ∀ᶠ n : ℕ in atTop, ∀ positive,
    1 - tailConstant * sizeError ε n ≤
      ∑ r ∈ records positive n, criticalRadius ^ r.sideSize
  survival : ∀ᶠ n : ℕ in atTop, ∀ positive,
    (∑ r ∈ (records positive n).filter (fun r => r.directSidesMiss 0),
      criticalRadius ^ r.sideSize) ≤ survivalConstant * (Real.log n) ^ (-β)

/-- The finite size-count ratio can be supplied separately from the two
infinite-spine estimates. This file proves the transfer given these inputs. -/
structure CowanUpperInputs (β ε : ℝ) extends CowanPrefixInputs β ε where
  ratioConstant : ℝ
  ratio_nonneg : 0 ≤ ratioConstant
  countRatio : ∀ᶠ n : ℕ in atTop, ∀ positive r, r ∈ records positive n →
    (1 - ratioConstant * sizeError ε n) * criticalRadius ^ r.sideSize ≤
      (Nat.card (SignedPerm r.bottomSign (n - r.sideSize)) : ℝ) /
        (Nat.card (SignedPerm positive n) : ℝ)

private theorem sizeError_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (sizeError ε) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop

/-- The finite normalized upper estimate uses only fixed points in retained
direct side children. It requires no estimate on the terminal subtree. -/
theorem actual_upper_of_prefix_estimates {β ε : ℝ} (hε : 0 < ε) (input : CowanUpperInputs β ε) :
    ∀ᶠ n : ℕ in atTop, q n 0 ≤ input.survivalConstant * (Real.log n) ^ (-β) +
      (input.tailConstant + input.ratioConstant) * sizeError ε n := by
  have hlossLimit : Tendsto (fun n => input.ratioConstant * sizeError ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (sizeError_tendsto hε).const_mul input.ratioConstant
  have hsmall := hlossLimit.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℕ), input.coverage, input.survival, input.countRatio,
    hsmall] with n hn hcoverage hsurvival hratio hsmall
  let tail := input.tailConstant * sizeError ε n
  let loss := input.ratioConstant * sizeError ε n
  let survival := input.survivalConstant * (Real.log n) ^ (-β)
  have htail : 0 ≤ tail := mul_nonneg input.tail_nonneg (Real.rpow_nonneg (by positivity) _)
  have hloss : 0 ≤ loss := mul_nonneg input.ratio_nonneg (Real.rpow_nonneg (by positivity) _)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hsurv : 0 ≤ survival := mul_nonneg input.survival_nonneg (Real.rpow_nonneg hlog _)
  have hfactor : 0 ≤ 1 - loss := sub_nonneg.mpr hsmall.le

  have signed (positive : Bool) : signedMiss positive n ≤ survival + tail + loss := by
    let records := input.records positive n
    let hits := records.filter (fun r => ¬ r.directSidesMiss 0)
    let weight (r : SpineRecord positive) : ℝ := criticalRadius ^ r.sideSize
    have hparts := Finset.sum_filter_add_sum_filter_not records
      (fun r => r.directSidesMiss 0) weight
    have hhitWeight : 1 - tail - survival ≤ ∑ r ∈ hits, weight r := by
      have hcovered := hcoverage positive
      have hsafe := hsurvival positive
      change 1 - tail ≤ ∑ r ∈ records, weight r at hcovered
      change (∑ r ∈ records.filter (fun r => r.directSidesMiss 0), weight r) ≤
        survival at hsafe
      change (∑ r ∈ records.filter (fun r => r.directSidesMiss 0), weight r) +
        (∑ r ∈ hits, weight r) = ∑ r ∈ records, weight r at hparts
      linarith
    have hmember {r} (hr : r ∈ hits) : r ∈ records := (Finset.mem_filter.mp hr).1
    have hfinite := signedMiss_le_of_hit_records (by omega : 2 ≤ n) (input.depth n) hits
      (fun r hr => input.fixedDepth positive n r (hmember hr))
      (fun r hr => by have hs := input.eligible positive n r (hmember hr); omega)
      (fun _ hr => (Finset.mem_filter.mp hr).2)
    have hsum : (1 - loss) * (∑ r ∈ hits, weight r) ≤ ∑ r ∈ hits,
        (Nat.card (SignedPerm r.bottomSign (n - r.sideSize)) : ℝ) /
          (Nat.card (SignedPerm positive n) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r hr => hratio positive r (hmember hr)
    calc
      signedMiss positive n ≤ _ := hfinite
      _ ≤ 1 - (1 - loss) * (∑ r ∈ hits, weight r) := sub_le_sub_left hsum _
      _ ≤ 1 - (1 - loss) * (1 - tail - survival) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hhitWeight hfactor) _
      _ ≤ survival + tail + loss := by
        nlinarith [mul_nonneg hloss htail, mul_nonneg hloss hsurv]

  have hd : directQ n 0 ≤ survival + tail + loss := signed true
  have hs : skewQ n 0 ≤ survival + tail + loss := signed false
  rw [signed_average (by omega : 2 ≤ n)]
  have havg : (directQ n 0 + skewQ n 0) / 2 ≤ survival + tail + loss := by linarith
  convert havg using 1
  dsimp [survival, tail, loss, sizeError]
  ring

private theorem log_mul_sizeError_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Real.log n * sizeError ε n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change Real.log (n : ℝ) / (n : ℝ) ^ ε = Real.log n * sizeError ε n
  rw [sizeError, Real.rpow_neg (by positivity), div_eq_mul_inv]

private theorem log_mul_survival_tendsto {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun n : ℕ => Real.log n * (Real.log n) ^ (-β)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp log_nat_atTop
  refine h.congr' ?_
  filter_upwards [log_nat_atTop.eventually_gt_atTop 0] with n hn
  change (Real.log n) ^ (-(β - 1)) = Real.log n * (Real.log n) ^ (-β)
  rw [show -(β - 1) = 1 + -β by ring, Real.rpow_add hn, Real.rpow_one]

/-- An upper exponent strictly greater than one excludes both of Cowan's
proposed logarithmic limits for the actual uniform permutation counts. -/
theorem excludes_cowan_of_prefix_estimates {β ε : ℝ} (hβ : 1 < β) (hε : 0 < ε)
    (input : CowanUpperInputs β ε) :
    Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  have hu := (log_mul_survival_tendsto hβ).const_mul input.survivalConstant
  have he := (log_mul_sizeError_tendsto hε).const_mul (input.tailConstant + input.ratioConstant)
  have hcombined : Tendsto (fun n : ℕ => Real.log n *
      (input.survivalConstant * (Real.log n) ^ (-β) +
        (input.tailConstant + input.ratioConstant) * sizeError ε n)) atTop (𝓝 0) := by
    have ha := hu.add he
    simp only [mul_zero, add_zero] at ha
    refine ha.congr (fun n => ?_)
    ring
  have hlim : Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcombined
    · filter_upwards [log_nat_atTop.eventually_ge_atTop 0] with n hn
      exact mul_nonneg hn (q_mem_unit n 0).1
    · filter_upwards [log_nat_atTop.eventually_ge_atTop 0, actual_upper_of_prefix_estimates hε input]
        with n hn hq
      exact mul_le_mul_of_nonneg_left hq hn
  refine ⟨hlim, ?_, ?_⟩
  · rintro ⟨C, hC, hC'⟩
    exact hC.ne (tendsto_nhds_unique hlim hC')
  · intro hC
    exact cowanConstant_pos.ne (tendsto_nhds_unique hlim hC)

/-- The exponent `3/2` suffices. The inputs retain the unproved quantitative
prefix coverage, survival, and size-count estimates. -/
theorem excludes_cowan_of_three_halves {ε : ℝ} (hε : 0 < ε)
    (input : CowanUpperInputs (3 / 2 : ℝ) ε) :
    ¬ PositiveLogLaw ∧ ¬ ExactLogLaw :=
  (excludes_cowan_of_prefix_estimates (by norm_num) hε input).2

end SeparableSource.SchroederChildren

#print axioms SeparableSource.SchroederChildren.SpineRecord.unique_of_followsLargest
#print axioms SeparableSource.SchroederChildren.finite_hit_count
#print axioms SeparableSource.SchroederChildren.actual_upper_of_prefix_estimates
#print axioms SeparableSource.SchroederChildren.excludes_cowan_of_three_halves
