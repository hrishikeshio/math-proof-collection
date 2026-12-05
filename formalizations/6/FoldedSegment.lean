import MatchingEndpoints

/-! An isolated two-row segment of a folded one-orbit permutation. The
two end sites are the only exceptions to the local edge relations; the
restriction inherits transitivity. Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {A B : Type*} [Fintype A] [Fintype B]

private theorem fixed_mod_two {X : Type*} [Fintype X] [DecidableEq X]
    (f : Perm X) (invol : Function.Involutive f) :
    (Finset.univ.filter (fun i => f i=i)).card%2 = Fintype.card X%2 := by
  have power : f^2=1 := Equiv.ext (fun i => invol i)
  obtain ⟨k,hk⟩ := Perm.two_dvd_card_support power
  have same : Finset.univ.filter (fun i => f i=i) = f.supportᶜ := by ext; simp
  have count := Finset.card_compl_add_card f.support
  rw [same]
  omega

omit [Fintype A] in
private theorem orbit_edges (u v : Perm A) (hu : Function.Involutive u)
    (hv : Function.Involutive v) (a : A) (fixed : u a=a) :
    (∀ i, (u*v).SameCycle a (u i) ↔ (u*v).SameCycle a i) ∧
    (∀ i, (u*v).SameCycle a (v i) ↔ (u*v).SameCycle a i) := by
  have iu : u⁻¹=u := Equiv.ext (fun i => u.injective (by simpa using (hu i).symm))
  have iv : v⁻¹=v := Equiv.ext (fun i => v.injective (by simpa using (hv i).symm))
  have ex : u*(u*v)*u⁻¹=(u*v)⁻¹ := by
    rw [mul_inv_rev,iv,iu,←mul_assoc,show u*u=1 from Equiv.ext hu,one_mul]
  have turn {i : A} (good : (u*v).SameCycle a i) : (u*v).SameCycle a (u i) := by
    have h := good.conj (g:=u)
    rwa [ex,fixed,Perm.sameCycle_inv] at h
  have U (i : A) : (u*v).SameCycle a (u i) ↔ (u*v).SameCycle a i :=
    ⟨fun h => hu i ▸ turn h,turn⟩
  refine ⟨U,fun i => ?_⟩
  have eq : v i = u ((u*v) i) := (hu (v i)).symm
  rw [eq,U,Perm.sameCycle_apply_right]

/-- The exceptional sites at opposite ends belong to the same orbit.
Restrict both involutions to the orbit of the first endpoint. Its parity
is odd because the first involution has exactly one fixed site there. -/
private theorem endpoints_together (u v : Perm A) (hu : Function.Involutive u)
    (hv : Function.Involutive v) (a b : A) (ua : ∀ i, u i=i ↔ i=a)
    (vb : ∀ i, v i=i ↔ i=b) : (u*v).SameCycle a b := by
  classical
  let S := {i : A // (u*v).SameCycle a i}
  obtain ⟨U,V⟩ := orbit_edges u v hu hv a ((ua a).mpr rfl)
  let g (x : S) : S := ⟨u x,(U x).mpr x.property⟩
  let t (x : S) : S := ⟨v x,(V x).mpr x.property⟩
  have gu : Function.Involutive g := fun x => Subtype.ext (hu x)
  have tv : Function.Involutive t := fun x => Subtype.ext (hv x)
  let ug := gu.toPerm _
  let vt := tv.toPerm _
  let a' : S := ⟨a,Perm.SameCycle.refl _ _⟩
  have su : Finset.univ.filter (fun x : S => ug x=x) = {a'} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact (Subtype.ext_iff.trans (ua x)).trans Subtype.ext_iff.symm
  by_contra nb
  have sv : Finset.univ.filter (fun x : S => vt x=x) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : v x.val=x.val := congrArg Subtype.val (Finset.mem_filter.mp hx).2
    exact nb ((vb x).mp hx' ▸ x.property)
  have one := fixed_mod_two ug gu
  have zero := fixed_mod_two vt tv
  rw [su,Finset.card_singleton] at one
  rw [sv,Finset.card_empty] at zero
  omega

/-- Let the global involution J pair two disjoint rows. Away from their
two indicated endpoints the other global involution K acts inside each
row by the indicated local involution. If J*K is one orbit and each local
involution has just its indicated fixed point, the local product is one orbit. -/
theorem segment_transitive (J K : Perm B) (globalOrbit : ∀ x y, (J*K).SameCycle x y)
    (left right : A ↪ B) (apart : ∀ x y, left x ≠ right y)
    (exchangeL : ∀ i, J (left i)=right i) (exchangeR : ∀ i, J (right i)=left i)
    (u v : Perm A) (hu : Function.Involutive u) (hv : Function.Involutive v)
    (a b : A) (ua : ∀ i, u i=i ↔ i=a) (vb : ∀ i, v i=i ↔ i=b)
    (leftStep : ∀ i, i≠a → K (left i)=left (u i))
    (rightStep : ∀ i, i≠b → K (right i)=right (v i)) :
    ∀ i j, (u*v).SameCycle i j := by
  let good (i : A) := (u*v).SameCycle a i
  have start : good a := Perm.SameCycle.refl _ _
  have finish : good b := endpoints_together u v hu hv a b ua vb
  obtain ⟨U,V⟩ := orbit_edges u v hu hv a ((ua a).mpr rfl)
  let bad (y : B) := ∃ i, ¬good i ∧ (left i=y ∨ right i=y)
  have step {y : B} (badY : bad y) : bad ((J*K) y) := by
    obtain ⟨i,ne,h|h⟩ := badY
    · subst y
      exact ⟨u i,mt (U i).mp ne,Or.inr (by
        rw [Perm.mul_apply,leftStep i (fun e => ne (e.symm ▸ start)),exchangeL])⟩
    · subst y
      exact ⟨v i,mt (V i).mp ne,Or.inl (by
        rw [Perm.mul_apply,rightStep i (fun e => ne (e.symm ▸ finish)),exchangeR])⟩
  have all (i : A) : good i := by
    by_contra ng
    obtain ⟨n,hn⟩ := (globalOrbit (left i) (left a)).exists_nat_pow_eq
    have each (j : ℕ) : bad (((J*K)^j) (left i)) := by
      induction j with
      | zero => exact ⟨i,ng,Or.inl rfl⟩
      | succ j ih => rw [pow_succ',Perm.mul_apply]; exact step ih
    obtain ⟨z,nz,h|h⟩ : bad (left a) := hn ▸ each n
    · exact nz (left.injective h ▸ start)
    · exact (apart _ _ h.symm).elim
  exact fun i j => (all i).symm.trans (all j)

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.segment_transitive
