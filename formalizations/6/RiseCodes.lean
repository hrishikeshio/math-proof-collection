import CollarSplice

/-! The comparison matrix of a 132/213-avoider is determined by its
adjacent rises. This is the classical reverse-layered encoding from
Huang, §2, used here to bound the growth of the collar language. -/

namespace CyclicEndpoints
open Equiv
variable {m : ℕ}

def rises (p : Perm (Fin (m+1))) : Finset (Fin m) :=
  Finset.univ.filter (fun i => p i.castSucc < p i.succ)

private theorem weak_between {p : Perm (Fin (m+1))} (av : Avoids p) {i j k : Fin (m+1)}
    (ij : i≤j) (jk : j≤k) (up : p i<p k) : p i≤p j ∧ p j≤p k := by
  rcases eq_or_lt_of_le ij with rfl|ij
  · exact ⟨le_rfl,up.le⟩
  rcases eq_or_lt_of_le jk with rfl|jk
  · exact ⟨up.le,le_rfl⟩
  obtain ⟨a,b⟩ := (Collar.avoids_iff_between p).mp av i j k ij jk up
  exact ⟨a.le,b.le⟩

theorem compare_of_rises {p : Perm (Fin (m+1))} (av : Avoids p) {i j : Fin (m+1)} (ij : i<j) :
    p i<p j ↔ ∀ k : Fin m, i ≤ k.castSucc → k.succ ≤ j → k ∈ rises p := by
  constructor
  · intro up k ik kj
    have kstep : k.castSucc < k.succ := Fin.castSucc_lt_succ
    have inner : p i < p k.succ :=
      (weak_between av (ik.trans kstep.le) kj up).1.lt_of_ne (p.injective.ne (ik.trans_lt kstep).ne)
    have mid := (weak_between av ik kstep.le inner).2.lt_of_ne (p.injective.ne kstep.ne)
    simpa [rises] using mid
  · intro all
    have extend (z : Fin (m+1)) (hz : i≤z) (zj : z≤j) : p i≤p z := by
      induction z using Fin.induction with
      | zero =>
        have e : i = 0 := le_antisymm hz (Fin.zero_le _)
        rw [e]
      | succ z ih =>
        rcases eq_or_lt_of_le hz with e|lt
        · rw [e]
        · have left : i≤z.castSucc := by exact Nat.le_of_lt_succ lt
          have step := all z left zj
          exact (ih left ((show z.castSucc < z.succ from Fin.castSucc_lt_succ).le.trans zj)).trans ((Finset.mem_filter.mp step).2.le)
    exact (extend j ij.le le_rfl).lt_of_ne (p.injective.ne ij.ne)

theorem equal_of_rises {p q : Perm (Fin (m+1))} (hp : Avoids p) (hq : Avoids q)
    (eq : rises p = rises q) : p=q := by
  have inc {i j : Fin (m+1)} (lt : i<j) : p i < p j ↔ q i < q j := by
    rw [compare_of_rises hp lt,compare_of_rises hq lt,eq]
  have ord (i j : Fin (m+1)) : p i < p j ↔ q i < q j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact inc lt
    · simp
    · have other := inc gt
      have np := p.injective.ne gt.ne
      have nq := q.injective.ne gt.ne
      grind
  have mono : StrictMono (fun x => q (p.symm x)) := by
    intro x y xy
    exact (ord (p.symm x) (p.symm y)).mp (by simpa using xy)
  have H := mono.eq_id
  apply Equiv.ext
  intro i
  simpa using (congrFun H (p i)).symm

theorem total_binary_bound (m : ℕ) : (total (m+1)).card ≤ 2^m := by
  let f (p : ↥(total (m+1))) := rises p.val
  have inj : Function.Injective f := by
    intro p q e
    exact Subtype.ext (equal_of_rises ((mem_total _).mp p.property).1 ((mem_total _).mp q.property).1 e)
  simpa using Fintype.card_le_of_injective _ inj

end CyclicEndpoints
