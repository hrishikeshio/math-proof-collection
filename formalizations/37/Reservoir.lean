import SelectablePatterns

/-! Arbitrary weights on a real interval are attained by adding actual
permutations to the allowable left component at a single cutoff and above it. -/
noncomputable section
namespace VatterFork
open VatterRange Filter
open scoped BigOperators Topology

abbrev Family := (n : ℕ) → Set (Perm n)

private theorem card_ncard {n} (A : Set (Perm n)) : Nat.card A=A.ncard := by
  classical
  exact Nat.card_eq_fintype_card.trans (Set.fintypeCard_eq_ncard _)

def added (J : ℕ) (T : Family) (n : ℕ) := (T n \ base J n).ncard

private def reservoir (J cut : ℕ) (T S : Family) (d : ℕ → ℕ) : Family :=
  fun n => digitClass J (fun m => if cut < m then d m else 0) n ∪
    {π | (n < cut ∧ π∈T n) ∨ (n=cut ∧ π∈S n)}

private theorem reservoir_closed (J cut : ℕ) (T S : Family) (d : ℕ → ℕ)
    (hT : IsClass T) (hS : ∀ n, S n ⊆ T n) : IsClass (reservoir J cut T S d) := by
  intro m n σ π hπ h
  rcases hπ with fork | ⟨hn,hp⟩ | ⟨hn,hp⟩
  · exact Or.inl (digitClass_closed _ _ fork h)
  · exact Or.inr (Or.inl ⟨(contains_length h).trans_lt hn,hT hp h⟩)
  · rcases (contains_length h).eq_or_lt with rfl | lt
    · exact Or.inr (Or.inr ⟨hn,contains_same h ▸ hp⟩)
    · exact Or.inr (Or.inl ⟨lt.trans_le hn.le,hT (hS n hp) h⟩)

private theorem res_below {J cut n} (T S : Family) (d : ℕ → ℕ) (hn : n < cut) :
    reservoir J cut T S d n=base J n ∪ T n := by
  ext π
  simp [reservoir,digitClass,hn,hn.ne,hn.not_gt]

private theorem res_at {J cut} (T S : Family) (d : ℕ → ℕ) :
    reservoir J cut T S d cut=base J cut ∪ S cut := by
  ext π
  simp [reservoir,digitClass]

private theorem res_above {J cut n} (T S : Family) (d : ℕ → ℕ) (hn : cut < n) :
    reservoir J cut T S d n=digitClass J d n := by
  ext π
  simp [reservoir,digitClass,hn,hn.ne',hn.not_gt]

theorem union_count {n} (A T : Set (Perm n)) :
    Nat.card (A ∪ T : Set (Perm n))=Nat.card A+(T \ A).ncard := by
  classical
  rw [card_ncard,card_ncard,←Set.ncard_union_eq Set.disjoint_sdiff_right]
  congr 1
  ext p
  simp only [Set.mem_union,Set.mem_sdiff]
  tauto

/-- If T supplies unbounded cumulative critical weight outside the common
fork base, every nonnegative *additional* weight in the tail starting at N
is achievable. All shorter slices retain exactly base ∪ T. -/
theorem arbitrary_tail_weight (J N : ℕ) (hN : J+7 ≤ N) (T : Family) (hT : IsClass T)
    {z : ℝ} (hz : 0 < z) (hz' : z < 1) (hover : 1 ≤ z*(((J+1:ℕ):ℝ)/(1-z)))
    (unbounded : Tendsto (fun k => ∑ i ∈ Finset.range k, (added J T (N+i):ℝ)*z^i) atTop atTop)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ A : Family, IsClass A ∧ (∀ n < N, A n=base J n ∪ T n) ∧
      (∀ᶠ n in atTop, Nat.card (A n) ≤ 4^n+(J+1)) ∧
      HasSum (fun i : ℕ => ((Nat.card (A (N+i)):ℝ)-Nat.card (base J (N+i)))*z^i) x := by
  classical
  let B (k : ℕ) := ∑ i ∈ Finset.range k, (added J T (N+i):ℝ)*z^i
  obtain ⟨k,t,ht,d,hd,he⟩ := VatterWeight.tune hz hz' hover B (fun i => added J T (N+i))
    (fun k => Finset.sum_range_succ _ k) unbounded (x:=x) (by simpa [B] using hx)
  let cut := N+k
  obtain ⟨S,hS,hcard⟩ := Set.exists_subset_card_eq (s:=T cut \ base J cut) ht
  let choices (n : ℕ) : Set (Perm n) := {p | ∃ h : n=cut, castPerm h p ∈ S}
  have ceq : choices cut=S := by ext p; simp [choices,castPerm]
  have sub (n : ℕ) : choices n ⊆ T n := by
    rintro p ⟨rfl,h⟩; exact (hS h).1
  let d' (n : ℕ) := d (n-(cut+1))
  let A := reservoir J cut T choices d'
  have below (i : ℕ) (hi : i < k) :
      Nat.card (A (N+i))=Nat.card (base J (N+i))+added J T (N+i) := by
    rw [show A (N+i)=base J (N+i) ∪ T (N+i) from res_below _ _ _ (by dsimp [cut]; omega)]
    exact union_count _ _
  have atcut : Nat.card (A cut)=Nat.card (base J cut)+t := by
    rw [show A cut=base J cut ∪ choices cut from res_at _ _ _,ceq,card_ncard,
      Set.ncard_union_eq (by exact Set.disjoint_left.mpr (fun _ ha hs => (hS hs).2 ha)),hcard,card_ncard]
  have above (i : ℕ) : Nat.card (A (N+(i+(k+1))))=
      Nat.card (base J (N+(i+(k+1))))+d i := by
    let n := N+(i+(k+1))
    change Nat.card (A n)=Nat.card (base J n)+d i
    rw [show A n=digitClass J d' n from res_above _ _ _ (by dsimp [cut,n]; omega),
      digitClass_card d' (by dsimp [n]; omega) (hd _)]
    rw [show d' n=d i by
      change d (n-(cut+1))=d i
      congr 1
      dsimp [n,cut]; omega]
  refine ⟨A,reservoir_closed _ _ _ _ _ hT sub,fun n hn => res_below _ _ _ (by dsimp [cut]; omega),?_,?_⟩
  · filter_upwards [eventually_gt_atTop cut] with n hn
    rw [show A n=digitClass J d' n from res_above _ _ _ hn,digitClass_card d' (by dsimp [cut] at hn; omega) (hd _)]
    exact Nat.add_le_add (base_card _ _) (hd _)
  · let f (i : ℕ) := ((Nat.card (A (N+i)):ℝ)-Nat.card (base J (N+i)))*z^i
    change HasSum f x
    have tail (i : ℕ) : f (i+(k+1))=(d i:ℝ)*z^(k+1+i) := by
      change ((Nat.card (A (N+(i+(k+1)))) : ℝ)-Nat.card (base J (N+(i+(k+1)))))*z^(i+(k+1)) = _
      rw [above,Nat.cast_add,Nat.add_comm i (k+1)]
      ring
    have ht_sum : Summable (fun i => f (i+(k+1))) := by
      apply Summable.of_nonneg_of_le (fun i => by rw [tail]; positivity)
        (fun i => show f _  ≤  ((J+1:ℕ):ℝ)*z^(k+1)*z^i from by
          rw [tail,pow_add]; calc _  ≤  (((J+1:ℕ):ℝ))*(z^(k+1)*z^i) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hd i) (by positivity)
          _ = _ := by ring)
        ((summable_geometric_of_lt_one hz.le hz').mul_left _)
    have hf := (summable_nat_add_iff (k+1)).mp ht_sum
    apply hf.hasSum_iff.mpr
    rw [←hf.sum_add_tsum_nat_add (k+1),Finset.sum_range_succ,he]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        change ((Nat.card (A (N+i)):ℝ)-Nat.card (base J (N+i)))*z^i = _
        rw [below i (Finset.mem_range.mp hi),Nat.cast_add]
        ring
      · change ((Nat.card (A cut):ℝ)-Nat.card (base J cut))*z^k=_
        rw [atcut,Nat.cast_add]; ring
    · exact tsum_congr tail

end VatterFork
