import Mathlib

/-! The parity input for folded collars. A transitive product of two
involutions gives a connected union of two matchings. Its total number
of unmatched sites is at most two. This is the matching-graph argument
underlying Huang's odd-block constraint. -/

namespace CyclicEndpoints.Matching
open Equiv SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private def graph (u v : Perm V) (hu : Function.Involutive u) (hv : Function.Involutive v) :
    SimpleGraph V where
  Adj x y := x≠y ∧ (u x=y ∨ v x=y)
  symm := ⟨fun x _y h => ⟨h.1.symm,h.2.elim (fun e => Or.inl (e ▸ hu x)) (fun e => Or.inr (e ▸ hv x))⟩⟩
  loopless := ⟨fun _x e => e.1 rfl⟩

omit [DecidableEq V] in
private theorem connected [Nonempty V] (u v : Perm V) (hu : Function.Involutive u)
    (hv : Function.Involutive v) (one : ∀ i j, (u*v).SameCycle i j) : (graph u v hu hv).Connected := by
  let G := graph u v hu hv
  have reachU (x : V) : G.Reachable x (u x) := by
    rcases eq_or_ne x (u x) with h|h
    · rw [h.symm]
    · exact (show G.Adj x (u x) from ⟨h,Or.inl rfl⟩).reachable
  have reachV (x : V) : G.Reachable x (v x) := by
    rcases eq_or_ne x (v x) with h|h
    · rw [h.symm]
    · exact (show G.Adj x (v x) from ⟨h,Or.inr rfl⟩).reachable
  constructor
  intro x y
  obtain ⟨n,rfl⟩ := (one x y).exists_nat_pow_eq
  induction n with
  | zero => exact Reachable.rfl
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,Perm.mul_apply]
    exact ih.trans ((reachV _).trans (reachU _))

/-- The total counts multiplicity, so a site fixed by both involutions
contributes twice. -/
theorem fixed_sum_le_two [Nonempty V] (u v : Perm V) (hu : Function.Involutive u)
    (hv : Function.Involutive v) (one : ∀ i j, (u*v).SameCycle i j) :
    (Finset.univ.filter (fun x => u x=x)).card + (Finset.univ.filter (fun x => v x=x)).card ≤ 2 := by
  classical
  let G := graph u v hu hv
  have conn := connected u v hu hv one
  change G.Connected at conn
  have ed := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←G.edgeFinset_card] at ed
  have degree (x : V) : G.degree x + (if u x=x then 1 else 0) + (if v x=x then 1 else 0) ≤ 2 := by
    let U : Finset V := if u x=x then ∅ else {u x}
    let W : Finset V := if v x=x then ∅ else {v x}
    have sub : G.neighborFinset x ⊆ U ∪ W := by
      intro y hy
      obtain ⟨ne,s⟩ : x≠y ∧ (u x=y ∨ v x=y) := (G.mem_neighborFinset _ _).mp hy
      rcases s with h|h
      · exact Finset.mem_union_left _ (by simp [U,h,ne.symm])
      · exact Finset.mem_union_right _ (by simp [W,h,ne.symm])
    have H := (Finset.card_le_card sub).trans (Finset.card_union_le U W)
    rw [G.card_neighborFinset_eq_degree] at H
    by_cases x₁ : u x = x <;> by_cases x₂ : v x = x <;> simp [U,W,x₁,x₂] at H ⊢ <;> omega
  have T := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => degree x)
  have H := G.sum_degrees_eq_twice_card_edges
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,Finset.card_univ,smul_eq_mul] at T
  rw [H] at T
  change 2*G.edgeFinset.card + (Finset.univ.filter (fun x => u x=x)).card + (Finset.univ.filter (fun x => v x=x)).card ≤ Fintype.card V * 2 at T
  omega

/-- A full alternating path has exactly two unmatched sites counted with
multiplicity. The sign of a full cycle rules out a union of two fixed-free
matchings; support parity rules out exactly one unmatched site. -/
theorem fixed_sum_eq_two [Nonempty V] (u v : Perm V) (hu : Function.Involutive u)
    (hv : Function.Involutive v) (one : ∀ i j, (u*v).SameCycle i j) :
    (Finset.univ.filter (fun x => u x=x)).card + (Finset.univ.filter (fun x => v x=x)).card = 2 := by
  classical
  let N := Fintype.card V
  let fixed (f : Perm V) := (Finset.univ.filter (fun x => f x=x)).card
  have partition (f : Perm V) : fixed f + f.support.card = N := by
    have eq : Finset.univ.filter (fun x => f x=x) = f.supportᶜ := by ext; simp
    simp [fixed,eq,N]
  have powU : u^2=1 := Equiv.ext (fun x => hu x)
  have powV : v^2=1 := Equiv.ext (fun x => hv x)
  obtain ⟨a,ha⟩ := Perm.two_dvd_card_support powU
  obtain ⟨b,hb⟩ := Perm.two_dvd_card_support powV
  have U := partition u
  have W := partition v
  have bound : fixed u+fixed v≤2 := fixed_sum_le_two u v hu hv one
  change fixed u+fixed v=2
  by_contra ne
  have fu : fixed u=0 := by omega
  have fv : fixed v=0 := by omega
  have even : Even N := ⟨a,by omega⟩
  have pos : 0<N := Fintype.card_pos
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by change 1<N; omega)
  have fixedfree (x : V) : (u*v) x≠x := by
    intro e
    obtain ⟨y,ne⟩ := exists_ne x
    exact ne ((one x y).eq_of_left e).symm
  have full : (u*v).support = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun x => Perm.mem_support.mpr (fixedfree x))
  let x : V := Classical.choice inferInstance
  have cy : (u*v).IsCycle := ⟨x,fixedfree x,fun {y} _ => one x y⟩
  have signP := cy.sign
  rw [full,Finset.card_univ,show Fintype.card V=N from rfl,even.neg_one_pow] at signP
  have countF (f : Perm V) : Fintype.card (Function.fixedPoints f) = fixed f := by
    rw [f.card_fixedPoints,f.sum_cycleType]
    have := partition f
    change N-f.support.card = fixed f
    omega
  rw [map_mul,Perm.sign_of_pow_two_eq_one powU,Perm.sign_of_pow_two_eq_one powV,
    countF u,countF v,fu,fv,Nat.sub_zero,←pow_add, (Even.add_self _).neg_one_pow] at signP
  norm_num at signP

end CyclicEndpoints.Matching

#print axioms CyclicEndpoints.Matching.fixed_sum_le_two
