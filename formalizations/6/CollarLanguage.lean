import CollarSplice
import RenewalBounds

/-! Decoding and counting two-ended collars. The weights count actual finite
permutations of the two inserted blocks. Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Collar
open Equiv
open scoped BigOperators
variable {m L : ℕ}

/-- When read inward, the first d sites following the initial singleton
and the last d sites must both be unions of complete skew blocks. -/
def cuts {n : ℕ} (p : Perm (Fin (n+1))) (d : ℕ) : Prop :=
  (∀ i, 0 < i.val → i.val≤d → n ≤ (p i).val+d) ∧
  (∀ i, n < i.val+d → (p i).val < d)

/-- The same test on a pair in isolation. -/
def joint (a b : Perm (Fin L)) (d : ℕ) : Prop :=
  (∀ i, i.val<d → L ≤ (a i).val+d) ∧
  (∀ i, L ≤ i.val+d → (b i).val < d)

noncomputable def cutIndex {n : ℕ} (p : Perm (Fin (n+1))) : ℕ :=
  sInf {d | 0<d ∧ cuts p d}

section
variable (p : Perm (Fin (m+1))) (a b : Perm (Fin L)) (hp : p 0 = Fin.last m)

theorem cuts_wrap {d : ℕ} (hd : d≤L) : cuts (wrap p a b hp) d ↔ joint a b d := by
  constructor
  · rintro ⟨left,right⟩
    constructor
    · intro i hi
      have H := left (near i.succ) (by change 0 < i.val+1; omega) (by change i.val+1≤d; omega)
      rw [wrap_apply,act_near] at H
      change m+2*L ≤ m+L+(a i).val+d at H
      omega
    · intro i hi
      have H := right (far i) (by change m+2*L < m+L+1+i.val+d; omega)
      simpa only [wrap_apply,act_far,lower,near,Fin.val_castSucc] using H
  · rintro ⟨left,right⟩
    constructor
    · intro x hx hxd
      let i : Fin L := ⟨x.val-1,by omega⟩
      have hh : x = near i.succ := Fin.ext (by dsimp [near,i]; omega)
      have H := left i (by dsimp [i]; omega)
      rw [hh,wrap_apply,act_near]
      change m+2*L ≤ m+L+(a i).val+d
      omega
    · intro x hxd
      let i : Fin L := ⟨x.val-(m+L+1),by omega⟩
      have hh : x = far i := Fin.ext (by dsimp [far,i]; omega)
      have H := right i (by dsimp [i]; omega)
      rw [hh,wrap_apply,act_far]
      exact H

theorem cutIndex_wrap (hL : 0<L) (prim : ∀ d, 0<d → d<L → ¬joint a b d) :
    cutIndex (wrap p a b hp) = L := by
  have H : 0<L ∧ cuts (wrap p a b hp) L :=
    ⟨hL,(cuts_wrap p a b hp le_rfl).mpr ⟨fun i _ => by omega,fun i _ => (b i).isLt⟩⟩
  apply le_antisymm (Nat.sInf_le H)
  have K : 0<cutIndex (wrap p a b hp) ∧ cuts (wrap p a b hp) (cutIndex (wrap p a b hp)) :=
    Nat.sInf_mem (s := {d | 0<d ∧ cuts (wrap p a b hp) d}) ⟨L,H⟩
  by_contra! hh
  exact prim _ K.1 hh ((cuts_wrap p a b hp hh.le).mp K.2)

theorem unique_wrap {p' : Perm (Fin (m+1))} {a' b' : Perm (Fin L)}
    (hp' : p' 0 = Fin.last m) (he : wrap p a b hp = wrap p' a' b' hp') :
    p=p' ∧ a=a' ∧ b=b' := by
  have point (x : Sites m L) : act p a b x = act p' a' b' x :=
    congrArg (fun f : Perm (Sites m L) => f x) he
  refine ⟨?_,?_,?_⟩
  · ext i
    rcases eq_or_ne i 0 with rfl|hi
    · exact congrArg Fin.val (hp.trans hp'.symm)
    · have H := point (center i)
      rw [act_center p a b hi,act_center p' a' b' hi] at H
      exact Nat.add_left_cancel (congrArg Fin.val H)
  · ext i
    have H := point (near i.succ)
    rw [act_near,act_near] at H
    exact Nat.add_left_cancel (congrArg Fin.val H)
  · ext i
    have H := point (far i)
    rw [act_far,act_far] at H
    exact congrArg (fun x : Sites m L => x.val) H

end

/-- A letter of weight k adds 4k sites. Disjoint internal cuts allow the
weight to be recovered, and the return-map orbit is the splice certificate. -/
def Letters (k : ℕ) := {ab : Perm (Fin (2*k)) × Perm (Fin (2*k)) //
  Avoids ab.1 ∧ Avoids ab.2 ∧ (∀ d, 0<d → d<2*k → ¬joint ab.1 ab.2 d) ∧
  ∃ hk : 0<2*k, ∀ i j, ∃ s : ℕ, ((port ab.1 ab.2 hk)^[s]) i=j}

noncomputable instance (k : ℕ) : Fintype (Letters k) := by
  classical unfold Letters; infer_instance

abbrev Object (m : ℕ) := ↥(initial m)

noncomputable def step {k m : ℕ} (l : Letters k) (o : Object m) : Object (m+2*(2*k)) := by
  classical
  let hp := (Finset.mem_filter.mp o.property).2
  have orig := (mem_total _).mp (Finset.mem_filter.mp o.property).1
  exact ⟨wrap o.val l.val.1 l.val.2 hp,Finset.mem_filter.mpr
    ⟨(mem_total _).mpr ⟨wrap_avoids _ _ _ hp orig.1 l.property.1 l.property.2.1,
      wrap_transitive _ _ _ hp l.property.2.2.2.choose orig.2 l.property.2.2.2.choose_spec⟩,act_zero o.val l.val.1 l.val.2⟩⟩

theorem index_step {k m : ℕ} (l : Letters k) (o : Object m) : cutIndex (step l o).val = 2*k :=
  cutIndex_wrap _ _ _ (Finset.mem_filter.mp o.property).2 l.property.2.2.2.choose l.property.2.2.1

theorem step_injective {k m : ℕ} : Function.Injective (fun v : Letters k × Object m => step v.1 v.2) := by
  rintro ⟨a,o⟩ ⟨b,p⟩ e
  have h := unique_wrap o.val a.val.1 a.val.2 (Finset.mem_filter.mp o.property).2 (p':=p.val) (a':=b.val.1) (b':=b.val.2) (Finset.mem_filter.mp p.property).2 (congrArg Subtype.val e)
  exact Prod.ext (Subtype.ext (Prod.ext h.2.1 h.2.2)) (Subtype.ext h.1)

def objCast {a b : ℕ} (h : a=b) : Object a ≃ Object b := h ▸ Equiv.refl _
@[simp] theorem index_cast {a b : ℕ} (h : a=b) (x : Object a) :
    cutIndex (objCast h x).val = cutIndex x.val := by subst b; rfl

noncomputable def packet (s j : ℕ) :
    (Σ k : Fin (j+1), Letters (k.val+1) × Object (s+4*(j-k))) → Object (s+4*(j+1)) :=
  fun v => objCast (by have := v.1.isLt; omega) (step v.2.1 v.2.2)

theorem packet_injective (s j : ℕ) : Function.Injective (packet s j) := by
  rintro ⟨k,v⟩ ⟨l,w⟩ e
  have I := congrArg (fun o : Object (s+4*(j+1)) => cutIndex o.val) e
  simp only [packet,index_cast,index_step] at I
  have eq : k=l := Fin.ext (by omega)
  subst l
  apply congrArg (Sigma.mk k)
  apply step_injective
  exact (objCast _).injective e

theorem initial_pos (m : ℕ) : 0 < (initial m).card := by
  rw [first_last_equal]
  apply Finset.card_pos.mpr
  refine ⟨finRotate (m+1),Finset.mem_filter.mpr ⟨(mem_total _).mpr ⟨?_,?_⟩,finRotate_last⟩⟩
  · apply (avoids_iff_between _).mpr
    intro i j k hij hjk hik
    have hk : k ≠ Fin.last m := by
      rintro rfl
      rw [finRotate_last] at hik
      exact (Fin.not_lt_zero _) hik
    have hj : j ≠ Fin.last m := (hjk.trans_le k.le_last).ne
    have hi : i ≠ Fin.last m := ((hij.trans hjk).trans_le k.le_last).ne
    change ((finRotate _ i).val < (finRotate _ j).val) ∧
      ((finRotate _ j).val < (finRotate _ k).val)
    rw [coe_finRotate_of_ne_last hi,coe_finRotate_of_ne_last hj,coe_finRotate_of_ne_last hk]
    exact ⟨Nat.add_lt_add_right hij 1,Nat.add_lt_add_right hjk 1⟩
  · intro i j
    cases m with
    | zero => exact (show i=j by apply Fin.ext; omega).sameCycle _
    | succ m =>
      apply isCycle_finRotate.sameCycle
      all_goals
        apply Perm.mem_support.mp
        simp

/-- The number of weighted words is a lower bound at every scale and seed.
The letters and the codomain both consist of concrete finite permutations. -/
theorem renewal_splice (s j : ℕ) :
    Renewal.words (fun k => Fintype.card (Letters k)) j ≤ (initial (s+4*j)).card := by
  classical
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa using initial_pos s
    | succ j =>
      rw [Renewal.words_succ,←Fin.sum_univ_eq_sum_range]
      calc
        _ ≤ ∑ k : Fin (j+1), Fintype.card (Letters (k.val+1)) * (initial (s+4*(j-k))).card := by
          exact Finset.sum_le_sum (fun k _ => Nat.mul_le_mul_left _ (ih _ (by omega)))
        _ = Fintype.card (Σ k : Fin (j+1), Letters (k.val+1) × Object (s+4*(j-k))) := by
          simp [Fintype.card_sigma,Fintype.card_prod]
        _ ≤ Fintype.card (Object (s+4*(j+1))) := Fintype.card_le_of_injective _ (packet_injective s j)
        _ = _ := Fintype.card_coe _

theorem all_sizes_splice (m : ℕ) : Renewal.words (fun k => Fintype.card (Letters k)) (m/4) ≤ (initial m).card := by
  have eq : m%4 + 4*(m/4) = m := by omega
  exact (renewal_splice (m%4) (m/4)).trans_eq (congrArg (fun n => (initial n).card) eq)

end CyclicEndpoints.Collar

#print axioms CyclicEndpoints.Collar.all_sizes_splice
