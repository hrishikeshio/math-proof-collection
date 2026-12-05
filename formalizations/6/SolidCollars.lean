import CollarLanguage

/-! One solid pair of increasing blocks of each even length gives an
unconditional exponential lower bound for the endpoint-restricted count.
This is a subfamily of the collars in the local manuscript. -/

namespace CyclicEndpoints.Collar
open Equiv Fin.NatCast
open scoped BigOperators

theorem port_solid {L : ℕ} (hL : 0<L) (z : Fin (L+1)) :
    port (1 : Perm (Fin L)) 1 hL z = z-2 := by
  let rot := finRotate (L+1)
  have twice : rot (rot (port 1 1 hL z)) = z := by
    induction z using Fin.cases with
    | zero =>
      change finRotate (L+1) (finRotate (L+1) ⟨L-1,_⟩) = 0
      rw [finRotate_of_lt (by omega : L-1<L)]
      convert finRotate_last using 2
      apply Fin.ext
      dsimp
      omega
    | succ i =>
      by_cases hi : i.val=0
      · have ee : port (1 : Perm (Fin L)) 1 hL i.succ = Fin.last L := dif_pos hi
        rw [ee]
        change finRotate (L+1) (finRotate (L+1) (Fin.last L)) = i.succ
        rw [finRotate_last]
        change finRotate (L+1) ⟨0,_⟩ = i.succ
        rw [finRotate_of_lt hL]
        exact Fin.ext (by dsimp; omega)
      · have ee : port (1 : Perm (Fin L)) 1 hL i.succ = (⟨i.val-1,by omega⟩ : Fin L).castSucc := dif_neg hi
        rw [ee]
        change finRotate (L+1) (finRotate (L+1) ⟨i.val-1,_⟩) = i.succ
        rw [finRotate_of_lt (by omega : i.val-1<L),finRotate_of_lt (by omega : i.val-1+1<L)]
        exact Fin.ext (by dsimp; omega)
  have H : port 1 1 hL z + 1 + 1 = z := by simpa only [rot,finRotate_apply] using twice
  rw [eq_sub_iff_add_eq]
  simpa only [←one_add_one_eq_two,←add_assoc] using H

theorem solid_letter (k : ℕ) (hk : 0<k) : Nonempty (Letters k) := by
  have pos : 0<2*k := by omega
  have aid : Avoids (1 : Perm (Fin (2*k))) :=
    (avoids_iff_between _).mpr (fun i j k hij hjk _ => ⟨hij,hjk⟩)
  refine ⟨⟨(1,1),aid,aid,?_,⟨pos,?_⟩⟩⟩
  · intro d hd hlo test
    let i : Fin (2*k) := ⟨0,pos⟩
    have H := test.1 i hd
    change 2*k ≤ 0+d at H
    omega
  · intro i j
    let r := finRotate (2*k+1)
    have c : r.IsCycle := isCycle_finRotate_of_le (by omega)
    have sup : r.support = Finset.univ := support_finRotate_of_le (by omega)
    have ord : orderOf r = 2*k+1 := by rw [c.orderOf,sup]; simp
    have sq : (r^2).IsCycle := c.pow_iff.mpr (by rw [ord]; exact Nat.coprime_two_left.mpr ⟨k,rfl⟩)
    have supp : (r^2).support = Finset.univ := (c.support_pow_of_pos_of_lt_orderOf (by decide) (by omega)).trans sup
    have trans : (r^2).SameCycle i j :=
      sq.sameCycle (Perm.mem_support.mp (supp ▸ Finset.mem_univ _)) (Perm.mem_support.mp (supp ▸ Finset.mem_univ _))
    obtain ⟨n,hn⟩ := trans.inv.exists_nat_pow_eq
    refine ⟨n,?_⟩
    have act : port (1 : Perm (Fin (2*k))) 1 pos = ⇑((r^2)⁻¹) := by
      funext z
      rw [port_solid]
      apply (r^2).injective
      change (r^2) (z-2) = (r^2) ((r^2).symm z)
      rw [Equiv.apply_symm_apply]
      simp only [r,pow_two,Perm.mul_apply,finRotate_apply]
      rw [add_assoc,one_add_one_eq_two,sub_add_cancel]
    rw [act]
    exact hn

theorem words_mono {a b : ℕ → ℕ} (h : ∀ k, 0 < k → a k ≤ b k) (n : ℕ) :
    Renewal.words a n ≤ Renewal.words b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Renewal.words_succ,Renewal.words_succ]
      exact Finset.sum_le_sum (fun k _ => Nat.mul_le_mul (h _ (by omega)) (ih _ (by omega)))

private theorem unit_sum (n : ℕ) : Renewal.words (fun _ => 1) (n+1) =
    ∑ i ∈ Finset.range (n+1), Renewal.words (fun _ => 1) i := by
  rw [Renewal.words_succ]
  simp only [one_mul]
  exact Finset.sum_range_reflect _ (n+1)

theorem solid_count (n : ℕ) : Renewal.words (fun _ => 1) (n+1) = 2^n := by
  induction n with
  | zero => simp [unit_sum]
  | succ n ih =>
    rw [unit_sum,Finset.sum_range_succ,←unit_sum,ih,pow_succ]; omega

/-- With j+1 units of size four after any nonempty seed, at least 2^j of
the genuine one-cycle avoiders have final singleton. -/
theorem final_exponential_lower (s j : ℕ) : 2^j ≤ (finalBlock (s+4*(j+1))).card := by
  rw [←first_last_equal,←solid_count]
  apply (words_mono (b:=fun k => Fintype.card (Letters k)) _ _).trans (renewal_splice s (j+1))
  intro k hk
  exact Fintype.card_pos_iff.mpr (solid_letter k hk)

end CyclicEndpoints.Collar

#print axioms CyclicEndpoints.Collar.final_exponential_lower
