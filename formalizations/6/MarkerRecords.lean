import FringeCells
import FoldFrame

/-! Up to two marked sites of the permutation, indexed relative to the
two exterior fringes. A record contains the marker's side, its folded
coordinate after deleting the corridor, and the four bits of its cell. -/

namespace CyclicEndpoints.Fold
open Equiv
variable {m a w k : ℕ} {p p' : Perm (Fin (m+1))}

abbrev MarkData (k : ℕ) := Fin (2*k+2) × Bool × Quad
abbrev Slots (k : ℕ) := Fin 2 → Option (MarkData k)

def clip (a w u : ℕ) := if u < carrier a then u else u-2*w
def stretch (a w u : ℕ) := if u < carrier a then u else u+2*w
def unmark (m a w : ℕ) (v : MarkData k) : ℕ :=
  let u := stretch a w v.1.val
  if v.2.1 then m-u else u

noncomputable def encodeMark (p : Perm (Fin (m+1))) (a w k : ℕ) (z : Fin (m+1)) : MarkData k :=
  (⟨clip a w (radius z) % (2*k+2),Nat.mod_lt _ (by omega)⟩,
    decide (m-z.val < z.val),quad p (homeCell z))

theorem unmark_encode (zone : Frame p a w) (rem : k=m/4-w) (z : Fin (m+1))
    (inset : z∈markers p) : unmark m a w (encodeMark p a w k z)=z.val := by
  have wlim := zone.limit
  have reg := quiet_marks (by unfold carrier; omega) zone.quiet z inset
  have rcap : 2*radius z ≤ m := by unfold radius; have := z.isLt; omega
  have cutlim : clip a w (radius z) < 2*k+2 := by
    unfold clip
    split <;> unfold carrier at * <;> omega
  have id : stretch a w (clip a w (radius z))=radius z := by
    unfold stretch clip
    split <;> (try split) <;> unfold carrier at * <;> omega
  change (if decide (m-z.val < z.val) then m-stretch a w (clip a w (radius z) % (2*k+2)) else stretch a w (clip a w (radius z) % (2*k+2)))=z.val
  simp only [Nat.mod_eq_of_lt cutlim,id,decide_eq_true_eq]
  by_cases side : m-z.val < z.val
  · simp [side,radius,min_eq_right side.le]; have := z.isLt; omega
  · simp [side,radius,min_eq_left (by omega : z.val ≤ m-z.val)]

def records (p : Perm (Fin (m+1))) (a w : ℕ) (slots : Slots k) : Prop :=
  ∀ z : Fin (m+1), ∀ u : Quad,
    (∃ i v, slots i=some v ∧ unmark m a w v=z.val ∧ v.2.2=u) ↔
    z∈markers p ∧ quad p (homeCell z)=u

theorem two_slots {α : Type*} (s : Finset α) (small : s.card ≤ 2) :
    ∃ f : Fin 2 → Option α, ∀ x, (∃ i, f i=some x) ↔ x∈s := by
  classical
  refine ⟨fun i => s.toList[i.val]?,?_⟩
  intro x
  constructor
  · rintro ⟨i,hi⟩; exact Finset.mem_toList.mp (List.mem_of_getElem? hi)
  · intro H
    obtain ⟨i,hi,ix⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr H)
    rw [Finset.length_toList] at hi
    refine ⟨⟨i,by omega⟩,?_⟩
    exact getElem?_eq_some_iff.mpr ⟨by simpa using hi,ix⟩

theorem exists_records (hp : Eligible p) (zone : Frame p a w) (rem : k=m/4-w) :
    ∃ slots : Slots k, records p a w slots := by
  classical
  obtain ⟨f,key⟩ := two_slots _ (markers_le_two p hp)
  let enc := encodeMark p a w k
  refine ⟨fun i => (f i).map enc,?_⟩
  intro z u
  constructor
  · rintro ⟨i,v,iv,image,bits⟩
    cases h : f i with
    | none => simp [h] at iv
    | some src =>
      simp only [h,Option.map_some,Option.some.injEq] at iv
      subst v
      have msrc := (key src).mp ⟨i,h⟩
      have id : src=z := Fin.ext ((unmark_encode zone rem src msrc).symm.trans image)
      subst z
      exact ⟨msrc,bits⟩
  · rintro ⟨mz,rfl⟩
    obtain ⟨i,hi⟩ := (key z).mpr mz
    exact ⟨i,enc z,by simp [hi],unmark_encode zone rem z mz,rfl⟩

theorem records_same {slots : Slots k} (u : records p a w slots) (v : records p' a w slots) :
    markers p=markers p' ∧ ∀ z∈markers p, quad p (homeCell z)=quad p' (homeCell z) := by
  have transfer (z : Fin (m+1)) (bits : Quad) :=
    (u z bits).symm.trans (v z bits)
  constructor
  · ext z
    constructor
    · intro hz; exact ((transfer z _).mp ⟨hz,rfl⟩).1
    · intro hz; exact ((transfer z _).mpr ⟨hz,rfl⟩).1
  · intro z hz
    exact ((transfer z _).mp ⟨hz,rfl⟩).2.symm

end CyclicEndpoints.Fold
#print axioms CyclicEndpoints.Fold.exists_records
