import ForkAntichain
import RealWeight

/-! Independently selectable fork permutations and the pattern class of their
proper subpatterns. Any allowed digit sequence is realized by an actual class. -/
noncomputable section
namespace VatterFork
open VatterRange

theorem contains_refl {n} (π : Perm n) : Contains π π :=
  ⟨(OrderIso.refl _).toOrderEmbedding,fun _ _ => Iff.rfl⟩

theorem contains_trans {k m n} {α : Perm k} {β : Perm m} {γ : Perm n}
    (a : Contains α β) (b : Contains β γ) : Contains α γ := by
  obtain ⟨f,hf⟩ := a
  obtain ⟨g,hg⟩ := b
  exact ⟨f.trans g,fun i j => (hf i j).trans (hg (f i) (f j))⟩

theorem contains_length {m n} {σ : Perm m} {π : Perm n} (h : Contains σ π) : m ≤ n := by
  obtain ⟨f,_⟩ := h
  simpa using Fintype.card_le_of_injective f f.injective

theorem contains_same {n} {σ π : Perm n} (h : Contains σ π) : σ=π := by
  obtain ⟨f,hf⟩ := h
  have e := f.strictMono.eq_id
  have mono : StrictMono (fun i => π (σ.symm i)) := by
    intro i j ij
    have h := (hf (σ.symm i) (σ.symm j)).mp (by simpa using ij)
    simpa only [congrFun e, id_eq] using h
  apply Equiv.ext
  intro i
  simpa using (congrFun mono.eq_id (σ i)).symm

def base (J n : ℕ) : Set (Perm n) :=
  {π | π ∈ twoChains n ∧ ¬∃ (m : ℕ) (j : Fin (J+1)), 4 ≤ m ∧ Contains (fork J j.val m) π}

theorem base_closed (J : ℕ) : IsClass (base J) := by
  rintro m n σ π ⟨hp,hno⟩ hc
  refine ⟨twoChains_closed hp hc,?_⟩
  rintro ⟨s,j,hs,hj⟩
  exact hno ⟨s,j,hs,contains_trans hj hc⟩

theorem base_card (J n : ℕ) : Nat.card (base J n) ≤ 4^n :=
  (Nat.card_le_card_of_injective (fun x : base J n => (⟨x.val,x.property.1⟩ : twoChains n))
    (fun _ _ h => Subtype.ext (congrArg (fun x : twoChains n => x.val) h))).trans (twoChains_card n)

theorem proper_pattern {n J j m : ℕ} (hm : 4 ≤ m) {π : Perm n}
    (hn : n < J+m+3) (hc : Contains π (fork J j m)) : π ∈ base J n := by
  refine ⟨twoChains_closed (fork_twoChains J j m) hc,?_⟩
  rintro ⟨s,t,hs,ht⟩
  have he := backbone_eq (by omega) hs hm (contains_trans ht hc)
  have hl := contains_length ht
  omega

theorem not_base {J m : ℕ} (j : Fin (J+1)) (hm : 4 ≤ m) :
    fork J j.val m ∉ base J (J+m+3) :=
  fun h => h.2 ⟨m,j,hm,contains_refl _⟩

/-- Transport across a size equality, keeping the underlying order unchanged. -/
def castPerm {m n} (h : m=n) (π : Perm m) : Perm n := h ▸ π

def candidate {J n} (h : J+7 ≤ n) (j : Fin (J+1)) : Perm n :=
  castPerm (show J+(n-J-3)+3=n by omega) (fork J j.val (n-J-3))

theorem candidate_facts {J n} (h : J+7 ≤ n) :
    Function.Injective (candidate h) ∧ (∀ j, candidate h j ∉ base J n) ∧
    (∀ j {m} {σ : Perm m}, m < n → Contains σ (candidate h j) → σ ∈ base J m) := by
  obtain ⟨v,hv⟩ : ∃ v, n=J+(v+4)+3 := ⟨n-J-7,by omega⟩
  subst n
  have hred (j : Fin (J+1)) : candidate h j=fork J j.val (v+4) := by
    have cast_fork {k l : ℕ} (e : k=l) :
        castPerm (congrArg (fun t => J+t+3) e) (fork J j.val k) = fork J j.val l := by
      subst l
      rfl
    exact cast_fork (by omega)
  have hf : candidate h = fun j => fork J j.val (v+4) := funext hred
  rw [hf]
  exact ⟨fork_injective J _ (by omega),fun j => not_base j (by omega),
    fun j _ _ hn hc => proper_pattern (by omega) hn hc⟩

/-- The selectable digit class, on top of the common base, is closed under
arbitrary patterns. At each eligible size it adds exactly d(n) permutations. -/
def digitClass (J : ℕ) (d : ℕ → ℕ) (n : ℕ) : Set (Perm n) :=
  base J n ∪ {π | ∃ (h : J+7 ≤ n) (j : Fin (J+1)), j.val < d n ∧ π=candidate h j}

theorem digitClass_closed (J : ℕ) (d : ℕ → ℕ) : IsClass (digitClass J d) := by
  intro m n σ π hπ hc
  rcases hπ with hπ | ⟨hn,j,_,rfl⟩
  · exact Or.inl (base_closed J hπ hc)
  · rcases (contains_length hc).eq_or_lt with rfl | hlt
    · rw [contains_same hc]
      exact Or.inr ⟨hn,j,by assumption,rfl⟩
    · exact Or.inl ((candidate_facts hn).2.2 j hlt hc)

theorem digitClass_card {J n : ℕ} (d : ℕ → ℕ) (hn : J+7 ≤ n) (hd : d n ≤ J+1) :
    Nat.card (digitClass J d n)=Nat.card (base J n)+d n := by
  let f : base J n ⊕ Fin (d n) → digitClass J d n
    | .inl x => ⟨x.val,Or.inl x.property⟩
    | .inr j => ⟨candidate hn ⟨j.val,j.isLt.trans_le hd⟩,
        Or.inr ⟨hn,⟨j.val,j.isLt.trans_le hd⟩,j.isLt,rfl⟩⟩
  obtain ⟨inj,dis,_⟩ := candidate_facts hn
  have fi : Function.Injective f := by
    rintro (a|a) (b|b) he
    all_goals have hv := congrArg Subtype.val he
    · exact congrArg Sum.inl (Subtype.ext hv)
    · exact (dis _ (hv ▸ a.property)).elim
    · exact (dis _ (hv.symm ▸ b.property)).elim
    · exact congrArg Sum.inr (Fin.ext (congrArg (fun t : Fin (J+1) => t.val) (inj hv)))
  have fs : Function.Surjective f := by
    intro π
    rcases π.property with h | ⟨_,j,hj,hπ⟩
    · exact ⟨.inl ⟨π.val,h⟩,rfl⟩
    · exact ⟨.inr ⟨j.val,hj⟩,Subtype.ext hπ.symm⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)]
  simp

/-- A continuum of distinct evaluation weights on bona fide hereditary
classes. Equality here concerns the normalized size-series tail, before
the skew-sum construction produces derangement proportions. -/
theorem continuum_weights (J : ℕ) {z x : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hover : 1  ≤  z*(((J+1:ℕ):ℝ)/(1-z)))
    (hx : x ∈ Set.Icc 0 (((J+1:ℕ):ℝ)/(1-z))) :
    ∃ C : (n : ℕ) → Set (Perm n), IsClass C ∧
      (∀ n, base J n ⊆ C n) ∧
      HasSum (fun i : ℕ => ((Nat.card (C (J+7+i)):ℝ) - Nat.card (base J (J+7+i)))*z^i) x := by
  obtain ⟨d,hd,hs⟩ := VatterWeight.geometric_digits hz hz' hover hx
  let digits (n : ℕ) := d (n-(J+7))
  refine ⟨digitClass J digits,digitClass_closed J digits,fun _ _ h => Or.inl h,?_⟩
  convert hs using 1
  funext i
  have he := digitClass_card (J:=J) digits (n:=J+7+i) (by omega) (hd _)
  rw [he,Nat.cast_add]
  simp [digits]

end VatterFork
#print axioms VatterFork.continuum_weights
