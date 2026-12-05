import Mathlib

/-! Binary, size-by-size transitions for finite tests on compositions with
eventually constant part transitions. Hrishikesh Huilgolkar. -/

namespace PatternChains
namespace CompositionMachine

noncomputable def pool (n : ℕ) : Finset (List ℕ) := by
  classical exact Finset.univ.image (Composition.blocks (n := n))

@[simp] theorem mem_pool {n : ℕ} {ds : List ℕ} :
    ds ∈ pool n ↔ (∀ d ∈ ds, 0 < d) ∧ ds.sum = n := by
  classical
  constructor
  · rintro h
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨fun _ h => c.blocks_pos h, c.blocks_sum⟩
  · rintro ⟨hp,hs⟩
    exact Finset.mem_image.mpr ⟨⟨ds,fun h => hp _ h,hs⟩,Finset.mem_univ _,rfl⟩

theorem pool_zero : pool 0 = {[]} := by
  ext ds
  cases ds with
  | nil => simp
  | cons a ds => simp [mem_pool]; omega

def bump : List ℕ → List ℕ
  | [] => []
  | d :: ds => (d+1) :: ds

private theorem bump_injective : Function.Injective bump := by
  rintro (_ | ⟨x,xs⟩) (_ | ⟨y,ys⟩) <;> simp [bump]

theorem pool_succ (n : ℕ) :
    pool (n+1) = (pool n).image (List.cons 1) ∪ ((pool n).erase []).image bump := by
  classical
  ext xs
  cases xs with
  | nil =>
    simp only [mem_pool, List.sum_nil, Nat.zero_ne_add_one, and_false, Finset.mem_union,
      Finset.mem_image, Finset.mem_erase, List.cons_ne_nil, and_false, exists_false, false_or]
    constructor
    · exact False.elim
    rintro ⟨s,⟨hne,_⟩,hb⟩
    cases s <;> simp_all [bump]
  | cons a xs =>
    constructor
    · intro hh
      obtain ⟨hp,h⟩ := mem_pool.mp hh
      have ha := hp a (by simp)
      have ht : ∀ x ∈ xs, 0 < x := fun x hx => hp x (by simp [hx])
      simp only [List.sum_cons] at h
      cases a with
      | zero => omega
      | succ a =>
        cases a with
        | zero => exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨xs,mem_pool.mpr ⟨ht,by omega⟩,rfl⟩)
        | succ a =>
          apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a+1)::xs,?_,rfl⟩)
          exact Finset.mem_erase.mpr ⟨by simp,mem_pool.mpr ⟨by simpa using ht,by simp; omega⟩⟩
    · intro h
      rcases Finset.mem_union.mp h with hl | hr
      · obtain ⟨ys,hy,he⟩ := Finset.mem_image.mp hl
        rw [← he]
        obtain ⟨hp,hs⟩ := mem_pool.mp hy
        exact mem_pool.mpr ⟨by simpa using hp, by simp [hs, Nat.add_comm]⟩
      · obtain ⟨ys,hy,he⟩ := Finset.mem_image.mp hr
        obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hy
        obtain ⟨hp,hs⟩ := mem_pool.mp hh
        cases ys with
        | nil => contradiction
        | cons y ys =>
          rw [← he]
          have ht : ∀ z ∈ ys, 0 < z := fun z hz => hp z (by simp [hz])
          simp only [List.sum_cons] at hs
          exact mem_pool.mpr ⟨by simpa [bump] using ht,by simp [bump]; omega⟩

theorem sum_pool_succ (n : ℕ) (f : List ℕ → ℕ) :
    ∑ ds ∈ pool (n+1), f ds =
    (∑ ds ∈ pool n, f (1::ds)) + ∑ ds ∈ (pool n).erase [], f (bump ds) := by
  classical
  rw [pool_succ, Finset.sum_union]
  · rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
      Finset.sum_image (fun _ _ _ _ h => bump_injective h)]
  · apply Finset.disjoint_left.mpr
    rintro x hx hy
    obtain ⟨ds, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ys,hy,he⟩ := Finset.mem_image.mp hy
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hy
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have hh := (mem_pool.mp hp).1 y (by simp)
      have := (List.cons.inj he).1
      omega

def cap (D j : ℕ) : Fin (D+1) := ⟨min j D, by omega⟩

variable {P : Type*} {D : ℕ}
abbrev MachineState (P : Type*) (D : ℕ) := P × Fin (D+1)
variable (step : Fin (D+1) → P → P) (finish : P → Bool)

def read (s : P) (xs : List ℕ) : P := xs.foldl (fun s d => step (cap D d) s) s

def score (s : MachineState P D) : List ℕ → ℕ
  | [] => if s.2.val = 0 ∧ finish s.1 then 1 else 0
  | d::ds => if finish (read step (step (cap D (s.2.val+d)) s.1) ds) then 1 else 0

noncomputable def count (n : ℕ) (s : MachineState P D) := ∑ ds ∈ pool n, score step finish s ds

def close (s : MachineState P D) : MachineState P D :=
  (step (cap D (s.2.val+1)) s.1, cap D 0)

def extend (s : MachineState P D) : MachineState P D := (s.1, cap D (s.2.val+1))

theorem score_closed (s : P) (xs : List ℕ) :
    score step finish (s,cap D 0) xs = if finish (read step s xs) then 1 else 0 := by
  cases xs <;> simp [score, cap, read] <;> split <;> simp_all

theorem count_step (hD : 0 < D) (n : ℕ) (s : MachineState P D) :
    count step finish (n+1) s =
      count step finish n (close step s) + count step finish n (extend s) := by
  classical
  unfold count
  rw [sum_pool_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro ds _
    exact (score_closed step finish _ ds).symm
  · rw [← Finset.filter_ne', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ds _
    cases ds with
    | nil => simp [score, extend, cap, hD.ne']
    | cons d ds =>
      rw [if_pos (List.cons_ne_nil d ds)]
      simp only [bump, score, extend]
      have he : cap D (s.2.val + (d+1)) = cap D ((cap D (s.2.val+1)).val + d) := by
        apply Fin.ext
        simp only [cap]
        omega
      rw [he]
      split <;> simp_all

end CompositionMachine
end PatternChains
