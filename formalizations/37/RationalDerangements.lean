import Mathlib

/-! Exact rational limits for classical permutation classes.
Hrishikesh Huilgolkar, following the explicit two-block construction
in derangement-proportions/rational-limits.md. -/

noncomputable section
namespace VatterRange

open Filter
open scoped Topology
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-- Classical permutation pattern containment on actual permutations. -/
def Contains {m n : ℕ} (σ : Perm m) (π : Perm n) : Prop :=
  ∃ f : Fin m ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

def IsClass (C : (n : ℕ) → Set (Perm n)) : Prop :=
  ∀ {m n σ π}, π ∈ C n → Contains σ π → σ ∈ C m

def isDer {n : ℕ} (π : Perm n) := ∀ i, π i ≠ i

def proportion (C : (n : ℕ) → Set (Perm n)) (n : ℕ) : ℝ :=
  (Nat.card {π : Perm n // π ∈ C n ∧ isDer π} : ℝ) / Nat.card (C n)

private def blockVal (a b c i : ℕ) : ℕ :=
  if i < a then i else if i < a+b then i+c else i-b

def blockPerm (n a b : ℕ) (h : a+b ≤ n) : Perm n where
  toFun i := ⟨blockVal a b (n-a-b) i, by
    have := i.isLt
    simp only [blockVal]
    split_ifs <;> omega⟩
  invFun i := ⟨blockVal a (n-a-b) b i, by
    have := i.isLt
    simp only [blockVal]
    split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    simp only [blockVal]
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    simp only [blockVal]
    split_ifs <;> omega

private theorem blockValEq (n a b) (h : a+b ≤ n) (i : Fin n) :
    ((blockPerm n a b h i) : ℕ) = blockVal a b (n-a-b) i := rfl

private theorem blockInv {n a b} (h : a+b ≤ n) {i j : Fin n} (hij : i<j) :
    blockPerm n a b h j < blockPerm n a b h i ↔
    a ≤ i.val ∧ i.val<a+b ∧ a+b ≤ j.val := by
  change blockVal a b (n-a-b) j < blockVal a b (n-a-b) i ↔ _
  have hi := i.isLt
  have hj := j.isLt
  change i.val < j.val at hij
  simp only [blockVal]
  split_ifs <;> omega

private theorem perm_eq_of_inv {n} {σ π : Perm n}
    (h : ∀ i j, i<j → (σ j<σ i ↔ π j<π i)) : σ=π := by
  have hlt : ∀ i j, σ i<σ j ↔ π i<π j := by
    intro i j
    rcases lt_trichotomy i j with ij | rfl | ji
    · have hs := σ.injective.ne ij.ne
      have hp := π.injective.ne ij.ne
      have := h i j ij
      grind
    · simp
    · exact h _ _ ji
  have mono : StrictMono (fun x => π (σ.symm x)) := by
    intro x y xy
    exact (hlt _ _).mp (by simpa using xy)
  have hid := mono.eq_id
  apply Equiv.ext
  intro i
  simpa using (congrFun hid (σ i)).symm

def small {m n} (f : Fin m ↪o Fin n) (k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun x => (f x).val < k)

theorem cut_spec {m n} (f : Fin m ↪o Fin n) (k) (i : Fin m) :
    i.val < (small f k).card ↔ (f i).val < k := by
  constructor
  · intro h
    by_contra hn
    have sub : small f k ⊆ Finset.Iio i := by
      intro j hj
      simp only [small, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Iio.mpr (f.lt_iff_lt.mp (by change (f j).val < (f i).val; omega))
    have le := Finset.card_le_card sub
    simp at le
    omega
  · intro h
    have sub : Finset.Iic i ⊆ small f k := by
      intro j hj
      have hj' := f.monotone (Finset.mem_Iic.mp hj)
      simp only [small, Finset.mem_filter, Finset.mem_univ, true_and]
      change (f j).val  ≤  (f i).val at hj'
      omega
    have le := Finset.card_le_card sub
    simpa using le

theorem cut_bounds {m n} (f : Fin m ↪o Fin n) (a b) :
    (small f a).card  ≤  a ∧ (small f (a+b)).card  ≤  (small f a).card+b ∧
    (small f a).card  ≤  (small f (a+b)).card ∧ (small f (a+b)).card  ≤  m := by
  have sub : small f a ⊆ small f (a+b) := by
    intro i h
    simp [small] at h ⊢
    omega
  have h₁ : ((small f a).image (fun i => (f i).val)) ⊆ Finset.range a := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simpa [small] using hi
  have h₂ : (((small f (a+b)) \ (small f a)).image (fun i => (f i).val)) ⊆
      Finset.Ico a (a+b) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simpa [small, and_comm] using hi
  have inj : Function.Injective (fun i : Fin m => (f i).val) := Fin.val_injective.comp f.injective
  have e₁ := Finset.card_le_card h₁
  have e₂ := Finset.card_le_card h₂
  simp only [Finset.card_image_of_injective _ inj, Finset.card_range] at e₁
  simp only [Finset.card_image_of_injective _ inj, Nat.card_Ico, Finset.card_sdiff_of_subset sub] at e₂
  have e₃ := Finset.card_le_card sub
  have e₄ := Finset.card_le_univ (small f (a+b))
  simp only [Fintype.card_fin] at e₄
  omega

private theorem blockRestrict {m n a b} (h : a+b ≤ n) {σ : Perm m}
    (hh : Contains σ (blockPerm n a b h)) :
    ∃ u v, u ≤ a ∧ v ≤ b ∧ ∃ h' : u+v ≤ m, σ=blockPerm m u v h' := by
  obtain ⟨f,hf⟩ := hh
  obtain ⟨ha,hb,hle,hm⟩ := cut_bounds f a b
  let u := (small f a).card
  let t := (small f (a+b)).card
  have hut : u ≤ t := hle
  have ht : u+(t-u)=t := by omega
  refine ⟨u,t-u,ha,by dsimp [t,u]; omega,by omega, ?_⟩
  apply perm_eq_of_inv
  intro i j hij
  rw [hf, blockInv h (f.strictMono hij), blockInv _ hij, ht]
  have hi := cut_spec f a i
  have hi' := cut_spec f (a+b) i
  have hj := cut_spec f (a+b) j
  dsimp [u,t]
  omega

private theorem sub_id {m n} {σ : Perm m} (h : Contains σ (Equiv.refl (Fin n))) :
    σ=Equiv.refl _ := by
  obtain ⟨f,hf⟩ := h
  apply perm_eq_of_inv
  intro i j _hij
  simpa using hf j i

private theorem block_id {n a b} (h : a+b ≤ n) (hz : b=0 ∨ a+b=n) :
    blockPerm n a b h=Equiv.refl _ := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  change blockVal a b (n-a-b) i=i.val
  have := i.isLt
  rcases hz with rfl | he <;> simp only [blockVal] <;> split_ifs <;> omega

/-- Keep the identity and two adjacent decreasingly ordered increasing blocks,
with an optional fixed prefix. -/
def family (p h n : ℕ) : Set (Perm n) :=
  {π | π=Equiv.refl _ ∨ ∃ a b, 0<b ∧ ((a=0 ∧ b ≤ p) ∨ (a ≤ h ∧ b=1)) ∧
      ∃ hh : a+b<n, π=blockPerm n a b hh.le}

theorem family_closed (p h : ℕ) : IsClass (family p h) := by
  rintro m n σ π hπ hc
  rcases hπ with rfl | ⟨a,b,hb,hab,hh,rfl⟩
  · exact Or.inl (sub_id hc)
  obtain ⟨u,v,hu,hv,hm,rfl⟩ := blockRestrict hh.le hc
  by_cases h₀ : v=0 ∨ u+v=m
  · exact Or.inl (block_id hm h₀)
  right
  refine ⟨u,v,by omega,?_,by omega,rfl⟩
  rcases hab with ⟨rfl,hp⟩ | ⟨hah,rfl⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem fixed_iff {n a b} (h : a+b<n) (hb : 0<b) (i : Fin n) :
    blockPerm n a b h.le i=i ↔ i.val<a := by
  rw [Fin.ext_iff,blockValEq]
  simp only [blockVal]
  split_ifs <;> omega

private theorem neq_id {n a b} (h : a+b<n) (hb : 0<b) :
    blockPerm n a b h.le≠Equiv.refl _ := by
  intro he
  let i : Fin n := ⟨a,by omega⟩
  have hh : blockPerm n a b h.le i=i := congrArg (fun π : Perm n => π i) he
  exact (lt_irrefl a) ((fixed_iff h hb i).mp hh)

private theorem block_inj {n a b c d} (h : a+b<n) (hb : 0<b)
    (h' : c+d<n) (hd : 0<d) (he : blockPerm n a b h.le=blockPerm n c d h'.le) :
    a=c ∧ b=d := by
  have fixed : ∀ i : Fin n, i.val<a ↔ i.val<c := by
    intro i
    rw [←fixed_iff h hb, he, fixed_iff h' hd]
  have h₁ := fixed ⟨a,by omega⟩
  have h₂ := fixed ⟨c,by omega⟩
  dsimp at h₁ h₂
  let j : Fin n := ⟨n-1,by omega⟩
  have hj := congrArg (fun π : Perm n => (π j).val) he
  change blockVal a b (n-a-b) (n-1)=blockVal c d (n-c-d) (n-1) at hj
  simp only [blockVal] at hj
  split_ifs at hj <;> omega

abbrev Index (p h : ℕ) := Option (Fin p ⊕ Fin h)

private def entry (p h n : ℕ) (hn : p+1 ≤ n ∧ h+2 ≤ n) : Index p h → Perm n
  | none => Equiv.refl _
  | some (.inl j) => blockPerm n 0 (j.val+1) (by have := j.isLt; omega)
  | some (.inr j) => blockPerm n (j.val+1) 1 (by have := j.isLt; omega)

private theorem entry_inj (p h n : ℕ) (hn : p+1 ≤ n ∧ h+2 ≤ n) : Function.Injective (entry p h n hn) := by
  intro i j he
  obtain _ | (i | i) := i <;> obtain _ | (j | j) := j
  all_goals simp only [entry] at he
  · rfl
  all_goals try first
    | exact ((neq_id (by omega) (by omega)) he.symm).elim
    | exact ((neq_id (by omega) (by omega)) he).elim
  all_goals have hh := block_inj (by omega) (by omega) (by omega) (by omega) he
  all_goals congr 3
  all_goals omega

private theorem entry_mem (p h n : ℕ) (hn : p+1 ≤ n ∧ h+2 ≤ n) (i : Index p h) :
    entry p h n hn i ∈ family p h n := by
  obtain _ | (j | j) := i
  · exact Or.inl rfl
  · exact Or.inr ⟨0,j.val+1,by omega,Or.inl ⟨rfl,by omega⟩,by omega,rfl⟩
  · exact Or.inr ⟨j.val+1,1,by omega,Or.inr ⟨by omega,rfl⟩,by omega,rfl⟩

private theorem entry_surj (p h n : ℕ) (hn : p+1 ≤ n ∧ h+2 ≤ n) (hp : 0<p) (π : Perm n)
    (hπ : π ∈ family p h n) : ∃ i, entry p h n hn i=π := by
  rcases hπ with rfl | ⟨a,b,hb,hab,hh,rfl⟩
  · exact ⟨none,rfl⟩
  by_cases ha : a=0
  · subst a
    have hb' : b ≤ p := by rcases hab with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    refine ⟨some (.inl ⟨b-1,by omega⟩),?_⟩
    simp [entry, Nat.sub_add_cancel (show 1 ≤ b by omega)]
  · have hab' : a ≤ h ∧ b=1 := hab.resolve_left (by simp [ha])
    obtain ⟨_,rfl⟩ := hab'
    refine ⟨some (.inr ⟨a-1,by omega⟩),?_⟩
    simp [entry, Nat.sub_add_cancel (show 1 ≤ a by omega)]

theorem family_card {p h n : ℕ} (hp : 0<p) (hn : p+1 ≤ n ∧ h+2 ≤ n) :
    Nat.card (family p h n)=p+h+1 := by
  let E : Index p h → family p h n := fun i => ⟨entry p h n hn i,entry_mem _ _ _ hn i⟩
  have hi : Function.Injective E := fun i j hij =>
    entry_inj p h n hn (congrArg Subtype.val hij)
  have hs : Function.Surjective E := by
    intro π
    obtain ⟨i,hi⟩ := entry_surj p h n hn hp π π.property
    exact ⟨i,Subtype.ext hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective E ⟨hi,hs⟩)]
  simp [Index, Nat.card_eq_fintype_card]

theorem family_der_card {p h n : ℕ} (hp : 0<p) (hn : p+1 ≤ n ∧ h+2 ≤ n) :
    Nat.card {π : Perm n // π ∈ family p h n ∧ isDer π}=p := by
  let E : Fin p → {π : Perm n // π ∈ family p h n ∧ isDer π} := fun i =>
    ⟨entry p h n hn (some (.inl i)),entry_mem _ _ _ hn _,by
      intro j hj
      have hh : 0+(i.val+1)<n := by omega
      exact (Nat.not_lt_zero j.val) ((fixed_iff hh (by omega) j).mp hj)⟩
  have hi : Function.Injective E := by
    intro i j hij
    have he := @entry_inj p h n hn (some (.inl i)) (some (.inl j)) (congrArg Subtype.val hij)
    simpa using he
  have hs : Function.Surjective E := by
    intro π
    obtain ⟨ix,hix⟩ := entry_surj p h n hn hp π π.property.1
    have hder := π.property.2
    rw [←hix] at hder
    obtain _ | (i | i) := ix
    · exact (hder ⟨0,by omega⟩ rfl).elim
    · exact ⟨i,Subtype.ext hix⟩
    · let j : Fin n := ⟨0,by omega⟩
      have hh : i.val+1+1<n := by omega
      exact (hder j ((fixed_iff hh (by decide) j).mpr (by dsimp [j]; omega))).elim
  rw [← Nat.card_congr (Equiv.ofBijective E ⟨hi,hs⟩)]
  simp

/-- Every proper rational probability has a downward-closed witness whose
number of permutations and number of derangements are eventually exactly q and p. -/
theorem rational_attainment {p q : ℕ} (hp : 0<p) (hq : p<q) :
    ∃ C, IsClass C ∧ (∀ n, (C n).Nonempty) ∧
      (∀ᶠ n in atTop, Nat.card (C n)=q ∧ Nat.card {π : Perm n // π ∈ C n ∧ isDer π}=p) ∧
      Tendsto (proportion C) atTop (𝓝 ((p:ℝ)/q)) := by
  let h := q-p-1
  have hsum : p+h+1=q := by dsimp [h]; omega
  have hev : ∀ᶠ n in atTop, Nat.card (family p h n)=q ∧
      Nat.card {π : Perm n // π ∈ family p h n ∧ isDer π}=p := by
    filter_upwards [eventually_ge_atTop (p+h+2)] with n hn
    exact ⟨(family_card hp (by constructor <;> omega)).trans hsum,family_der_card hp (by constructor <;> omega)⟩
  refine ⟨family p h,family_closed _ _,fun n => ⟨Equiv.refl _,Or.inl rfl⟩,hev,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [hev] with n hn
  simp [proportion,hn.1,hn.2]

def rotations (n : ℕ) : Set (Perm n) := {π | ∃ p, π ∈ family p 0 n}

theorem rotations_closed : IsClass rotations := by
  rintro m n σ π ⟨p,hπ⟩ hc
  exact ⟨p,family_closed p 0 hπ hc⟩

private theorem rotations_eq (n : ℕ) : rotations n = family (n-1) 0 n := by
  ext π
  constructor
  · rintro ⟨p,hπ⟩
    rcases hπ with hid | ⟨a,b,hb,hab,hh,rfl⟩
    · exact Or.inl hid
    · have ha : a=0 := by rcases hab with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
      exact Or.inr ⟨a,b,hb,Or.inl ⟨ha,by omega⟩,hh,rfl⟩
  · exact fun h => ⟨n-1,h⟩

theorem rotations_counts (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (rotations n)=n ∧ Nat.card {π : Perm n // π ∈ rotations n ∧ isDer π}=n-1 := by
  rw [rotations_eq]
  have hp : 0<n-1 := by omega
  have he : n-1+1 ≤ n ∧ 0+2 ≤ n := by omega
  exact ⟨(family_card hp he).trans (by omega),family_der_card hp he⟩

theorem limit_one : Tendsto (proportion rotations) atTop (𝓝 1) := by
  have h' : Tendsto (fun n : ℕ => (1:ℝ)-1/(n:ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub h0
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨hu,hv⟩ := rotations_counts n hn
  rw [proportion,hu,hv,Nat.cast_sub (show 1≤n by omega)]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  push_cast
  field_simp

def identities (n : ℕ) : Set (Perm n) := {Equiv.refl _}

theorem identities_closed : IsClass identities := by
  rintro m n σ π h hc
  obtain rfl : π=Equiv.refl (Fin n) := h
  exact sub_id hc

theorem limit_zero : Tendsto (proportion identities) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : IsEmpty {π : Perm n // π ∈ identities n ∧ isDer π} := ⟨fun π => by
    have he : π.1=Equiv.refl _ := π.2.1
    exact π.2.2 ⟨0,by omega⟩ (by rw [he]; rfl)⟩
  simp [proportion]

end VatterRange

#print axioms VatterRange.rational_attainment
#print axioms VatterRange.limit_zero
#print axioms VatterRange.limit_one
