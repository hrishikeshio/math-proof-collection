import Mathlib

/-! Finite test states for arbitrary classical permutation patterns.
Hrishikesh Huilgolkar. -/

namespace PatternChains

/-- The two strict comparisons on the dots of a permutation diagram. -/
structure Diagram where
  Point : Type
  pos : Point → Point → Prop
  val : Point → Point → Prop

def sided {X Y : Type} (reverse : Bool) (p : X → X → Prop) (q : Y → Y → Prop) :
    X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl y => p x y
  | .inr x, .inr y => q x y
  | .inl _, .inr _ => reverse = false
  | .inr _, .inl _ => reverse = true

def stack (reverse : Bool) (a b : Diagram) : Diagram :=
  ⟨a.Point ⊕ b.Point, sided false a.pos b.pos, sided reverse a.val b.val⟩

def run (n : ℕ) : Diagram := ⟨Fin n, (· < ·), (· < ·)⟩

variable {m : ℕ} (σ : Equiv.Perm (Fin m))

def Fits (D : Diagram) (S : Finset (Fin m)) : Prop :=
  ∃ f : S → D.Point, ∀ i j : S, (i.val < j.val ↔ D.pos (f i) (f j)) ∧
    (σ i.val < σ j.val ↔ D.val (f i) (f j))

abbrev Profile (m : ℕ) := Finset (Finset (Fin m))

noncomputable def profile (D : Diagram) : Profile m := by
  classical exact Finset.univ.filter (Fits σ D)

@[simp] theorem mem_profile (D : Diagram) (S : Finset (Fin m)) : S ∈ profile σ D ↔ Fits σ D S := by
  classical simp [profile]

def apart (rev : Bool) (L R : Finset (Fin m)) : Prop :=
  ∀ i ∈ L, ∀ j ∈ R, i < j ∧ (if rev then σ j < σ i else σ i < σ j)

instance (rev : Bool) (L R : Finset (Fin m)) : Decidable (apart σ rev L R) := by
  unfold apart; infer_instance

def merge (rev : Bool) (a b : Profile m) : Profile m :=
  Finset.univ.filter fun S => ∃ L ∈ a, ∃ R ∈ b, S = L ∪ R ∧ apart σ rev L R

/-- Disjoint summands realize a subpattern precisely by partitioning its
positions and checking both cross-summand order comparisons. -/
theorem fits_stack (rev : Bool) (a b : Diagram) (S : Finset (Fin m)) :
    Fits σ (stack rev a b) S ↔
    ∃ L R, S = L ∪ R ∧ apart σ rev L R ∧ Fits σ a L ∧ Fits σ b R := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let L := S.filter (fun i => ∃ (hi : i ∈ S) (x : a.Point), f ⟨i,hi⟩ = .inl x)
    let R := S.filter (fun i => ∃ (hi : i ∈ S) (y : b.Point), f ⟨i,hi⟩ = .inr y)
    have ls (i : L) : i.val ∈ S := (Finset.mem_filter.mp i.property).1
    have rs (i : R) : i.val ∈ S := (Finset.mem_filter.mp i.property).1
    have lx (i : L) : ∃ x, f ⟨i.val, ls i⟩ = .inl x := by
      obtain ⟨_, _, x, hx⟩ := Finset.mem_filter.mp i.property
      exact ⟨x,hx⟩
    have ry (i : R) : ∃ y, f ⟨i.val, rs i⟩ = .inr y := by
      obtain ⟨_, _, y, hy⟩ := Finset.mem_filter.mp i.property
      exact ⟨y,hy⟩
    refine ⟨L, R, ?_, ?_, ⟨fun i => (lx i).choose, ?_⟩, ⟨fun i => (ry i).choose, ?_⟩⟩
    · ext i
      constructor
      · intro hi
        cases h : f ⟨i,hi⟩ with
        | inl x => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hi, x, h⟩)
        | inr y => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hi, y, h⟩)
      · intro h
        exact (Finset.mem_union.mp h).elim (fun hl => ls ⟨_,hl⟩) (fun hr => rs ⟨_,hr⟩)
    · intro i hi j hj
      let x : L := ⟨i,hi⟩
      let y : R := ⟨j,hj⟩
      have h₁ := hf ⟨i, ls x⟩ ⟨j, rs y⟩
      have h₂ := hf ⟨j, rs y⟩ ⟨i, ls x⟩
      rw [(lx x).choose_spec, (ry y).choose_spec] at h₁ h₂
      exact ⟨h₁.1.mpr rfl, by cases rev <;> first | exact h₁.2.mpr rfl | exact h₂.2.mpr rfl⟩
    · intro i j
      have h := hf ⟨_,ls i⟩ ⟨_,ls j⟩
      rw [(lx i).choose_spec, (lx j).choose_spec] at h
      exact h
    · intro i j
      have h := hf ⟨_,rs i⟩ ⟨_,rs j⟩
      rw [(ry i).choose_spec, (ry j).choose_spec] at h
      exact h
  · rintro ⟨L,R,rfl,hsep,⟨f,hf⟩,⟨g,hg⟩⟩
    let F (i : ↥(L ∪ R)) : a.Point ⊕ b.Point :=
      if h : i.val ∈ L then .inl (f ⟨_,h⟩) else .inr (g ⟨_,(Finset.mem_union.mp i.property).resolve_left h⟩)
    refine ⟨F, ?_⟩
    intro i j
    by_cases hi : i.val ∈ L <;> by_cases hj : j.val ∈ L
    · simpa only [F, dif_pos hi, dif_pos hj, stack, sided] using hf ⟨_,hi⟩ ⟨_,hj⟩
    · have hr := (Finset.mem_union.mp j.property).resolve_left hj
      obtain ⟨hp,hv⟩ := hsep _ hi _ hr
      cases rev <;> simp_all [F, stack, sided, lt_asymm]
    · have hr := (Finset.mem_union.mp i.property).resolve_left hi
      obtain ⟨hp,hv⟩ := hsep _ hj _ hr
      cases rev <;> simp_all [F, stack, sided, lt_asymm]
    · simpa only [F, dif_neg hi, dif_neg hj, stack, sided] using
        hg ⟨_, (Finset.mem_union.mp i.property).resolve_left hi⟩
           ⟨_, (Finset.mem_union.mp j.property).resolve_left hj⟩

theorem profile_stack (rev : Bool) (a b : Diagram) :
    profile σ (stack rev a b) = merge σ rev (profile σ a) (profile σ b) := by
  classical
  ext S
  simp only [mem_profile, fits_stack, merge, Finset.mem_filter, Finset.mem_univ, true_and]
  aesop

def increasingProfile (size : ℕ) : Profile m :=
  Finset.univ.filter fun S => S.card ≤ size ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → σ i < σ j

theorem profile_run (size : ℕ) : profile σ (run size) = increasingProfile σ size := by
  classical
  ext S
  simp only [mem_profile, increasingProfile, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f,hf⟩
    change S → Fin size at f
    have hm : StrictMono f := fun i j h => (hf i j).1.mp h
    refine ⟨by simpa using Fintype.card_le_of_injective f hm.injective, ?_⟩
    intro i hi j hj hij
    exact (hf ⟨i,hi⟩ ⟨j,hj⟩).2.mpr ((hf ⟨i,hi⟩ ⟨j,hj⟩).1.mp hij)
  · rintro ⟨hs,hm⟩
    let e : S ↪o Fin size := (S.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb hs)
    have hσ : StrictMono (fun i : S => σ i.val) := fun i j h => hm _ i.property _ j.property h
    exact ⟨e, fun i j => ⟨e.strictMono.lt_iff_lt.symm, hσ.lt_iff_lt.trans e.strictMono.lt_iff_lt.symm⟩⟩

theorem increasing_stable {a b : ℕ} (ha : m ≤ a) (hb : m ≤ b) :
    increasingProfile σ a = increasingProfile σ b := by
  ext S
  have h : S.card ≤ m := by simpa using Finset.card_le_univ S
  simp [increasingProfile, h.trans ha, h.trans hb]

/-- First d-r inputs give the high increasing run, the last r inputs the low run. -/
def rotation (d k : ℕ) := stack true (run (d - k % d)) (run (k % d))
def rotationProfile (d k : ℕ) := merge σ true (increasingProfile σ (d - k % d))
  (increasingProfile σ (k % d))

theorem profile_rotation (d k : ℕ) : profile σ (rotation d k) = rotationProfile σ d k := by
  rw [rotation, rotationProfile, profile_stack, profile_run, profile_run]

theorem rotationProfile_stable {k a b : ℕ} (hka : k < a) (hkb : k < b)
    (ha : k + m ≤ a) (hb : k + m ≤ b) :
    rotationProfile σ a k = rotationProfile σ b k := by
  unfold rotationProfile
  rw [Nat.mod_eq_of_lt hka, Nat.mod_eq_of_lt hkb, increasing_stable σ (a := a-k) (b := b-k)
    (by omega) (by omega)]

end PatternChains
