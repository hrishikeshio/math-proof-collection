import FoldParity
import CollarLanguage

/-! Each indecomposable pair has at most three choices at every internal
even boundary. The first return condition forces all odd boundaries to be
rises on both sides. Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Collar
open Equiv
open Fold

private theorem odd_boundary {L : ℕ} (o : Object (0+2*L)) {x : ℕ}
    (pos : 0 < x) (bound : x ≤ 0+2*L+1) (cut : boundary o.val x) : x % 2 = 1 := by
  have h := (mem_total _).mp (Finset.mem_filter.mp o.property).1
  have h0 := (Finset.mem_filter.mp o.property).2
  let mid : Sites 0 L := ⟨L,by omega⟩
  have reflected : mid.rev=mid := Fin.ext (by change 0+2*L+1-(L+1)=L; omega)
  have npos : 0 < (Finset.univ.filter (fun i : Sites 0 L => i.rev=i)).card :=
    Finset.card_pos.mpr ⟨mid,by simp [reflected]⟩
  have total := unmatched_count h
  change (Finset.univ.filter (fun i : Sites 0 L => i.rev=i)).card + (markers o.val).card = 2 at total
  have hcard : (markers o.val).card ≤ 1 := by omega
  have zfix : blockFlip o.val 0 = 0 := by change (o.val 0).rev=0; simp [h0]
  have zmem : 0 ∈ past o.val x := by simp [past,markers,zfix,pos]
  have hp := Finset.card_pos.mpr ⟨0,zmem⟩
  have hp' := Finset.card_le_card (Finset.filter_subset (fun i : Sites 0 L => i.val < x) (markers o.val))
  change (past o.val x).card ≤ _ at hp'
  have hc : (past o.val x).card=1 := by omega
  rw [boundary_parity o.val h.1 bound cut,hc]

private noncomputable def singleton : Object 0 :=
  ⟨(Finset.card_pos.mp (initial_pos 0)).choose,(Finset.card_pos.mp (initial_pos 0)).choose_spec⟩

private theorem rise_parities {k : ℕ} (l : Letters (k+1)) (t : Fin (2*k+1)) :
    (t ∉ rises l.val.1 → t.val % 2=1) ∧ (t ∉ rises l.val.2 → t.val % 2=1) := by
  let L := 2*(k+1)
  let q := step l singleton
  have h := (mem_total _).mp (Finset.mem_filter.mp q.property).1
  have qr (i : Fin L) : q.val (near i.succ) = upper (l.val.1 i) :=
    act_near singleton.val l.val.1 l.val.2 i
  have qf (i : Fin L) : q.val (far i) = lower (l.val.2 i) :=
    act_far singleton.val l.val.1 l.val.2 i
  constructor
  · intro no
    let i : Fin (0+2*L) := ⟨t.val+1,by dsimp [L]; omega⟩
    have f : i.castSucc = near (m:=0) t.castSucc.succ := Fin.ext rfl
    have g : i.succ = near (m:=0) t.succ.succ := Fin.ext rfl
    have no' : i ∉ rises q.val := by
      intro up
      have lt := (Finset.mem_filter.mp up).2
      rw [f,g,qr,qr] at lt
      apply no
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.lt_of_add_lt_add_left lt⟩
    have hh := odd_boundary q (x:=i.val+1) (by omega) (by have := i.isLt; omega)
      ((boundary_at_descent q.val h.1 i).mpr no')
    change (t.val+1+1)%2=1 at hh
    omega
  · intro no
    let i : Fin (0+2*L) := ⟨L+1+t.val,by dsimp [L]; omega⟩
    have f : i.castSucc = far (m:=0) t.castSucc := Fin.ext (by dsimp [i,far,L]; omega)
    have g : i.succ = far (m:=0) t.succ := Fin.ext (by dsimp [i,far]; omega)
    have no' : i ∉ rises q.val := by
      intro up
      have lt := (Finset.mem_filter.mp up).2
      rw [f,g,qf,qf] at lt
      exact no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)
    have hh := odd_boundary q (x:=i.val+1) (by omega) (by have := i.isLt; omega)
      ((boundary_at_descent q.val h.1 i).mpr no')
    change (2*(k+1)+1+t.val+1)%2=1 at hh
    omega

private def leftIndex {k : ℕ} (i : Fin k) : Fin (2*k+1) := ⟨2*i.val+1,by omega⟩
private def rightIndex {k : ℕ} (i : Fin k) : Fin (2*k+1) := ⟨2*k-(2*i.val+1),by omega⟩

private theorem separate {k : ℕ} (l : Letters (k+1)) (i : Fin k) :
    leftIndex i ∉ rises l.val.1 → rightIndex i ∉ rises l.val.2 → False := by
  intro no no'
  let d := 2*i.val+2
  apply l.property.2.2.1 d (by dsimp [d]; omega) (by dsimp [d]; omega)
  constructor
  · intro t ht
    have lo : t ≤ (leftIndex i).castSucc := by change t.val ≤ 2*i.val+1; dsimp [d] at ht; omega
    have bound := (prefix_preserved l.property.1 _ no t).mpr lo
    change 2*(k+1)-((l.val.1 t).val+1) ≤ 2*i.val+1 at bound
    dsimp [d]
    omega
  · intro t ht
    have hi : ¬ t ≤ (rightIndex i).castSucc := by change ¬ t.val ≤ 2*k-(2*i.val+1); dsimp [d] at ht; omega
    have bound := mt (prefix_preserved l.property.2.1 _ no' t).mp hi
    change ¬ 2*(k+1)-((l.val.2 t).val+1) ≤ 2*k-(2*i.val+1) at bound
    dsimp [d]
    omega

private def digit {k : ℕ} (l : Letters (k+1)) (i : Fin k) : Option Bool :=
  if leftIndex i ∈ rises l.val.1 then
    if rightIndex i ∈ rises l.val.2 then none else some false
  else some true

private theorem digit_injective {k : ℕ} : Function.Injective (digit (k:=k)) := by
  intro l l' eq
  have left (i : Fin k) : leftIndex i ∈ rises l.val.1 ↔ leftIndex i ∈ rises l'.val.1 := by
    have h := congrFun eq i
    simp only [digit] at h
    split_ifs at h <;> simp_all
  have right (i : Fin k) : rightIndex i ∈ rises l.val.2 ↔ rightIndex i ∈ rises l'.val.2 := by
    have h := congrFun eq i
    have h1 := separate l i
    have h2 := separate l' i
    simp only [digit] at h
    split_ifs at h <;> simp_all
  apply Subtype.ext
  apply Prod.ext
  · apply equal_of_rises l.property.1 l'.property.1
    apply Finset.ext
    intro t
    have ht : t.val < 2*k+1 := t.isLt
    by_cases p : t.val%2=1
    · let i : Fin k := ⟨t.val/2,by omega⟩
      have et : t=leftIndex i := Fin.ext (by dsimp [i,leftIndex]; omega)
      exact et ▸ left i
    · exact iff_of_true (by by_contra h; exact p ((rise_parities l t).1 h))
        (by by_contra h; exact p ((rise_parities l' t).1 h))
  · apply equal_of_rises l.property.2.1 l'.property.2.1
    apply Finset.ext
    intro t
    have ht : t.val < 2*k+1 := t.isLt
    by_cases p : t.val%2=1
    · let i : Fin k := ⟨k-1-t.val/2,by omega⟩
      have et : t=rightIndex i := Fin.ext (by dsimp [i,rightIndex]; omega)
      exact et ▸ right i
    · exact iff_of_true (by by_contra h; exact p ((rise_parities l t).2 h))
        (by by_contra h; exact p ((rise_parities l' t).2 h))

/-- The collar code uses at most one ternary digit for each proper
boundary between doubled sites. The types counted here consist of actual
pairs of permutations with a transitive return map. -/
theorem letters_card_le (k : ℕ) : Fintype.card (Letters (k+1)) ≤ 3^k := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (digit_injective (k:=k))

end CyclicEndpoints.Collar

#print axioms CyclicEndpoints.Collar.letters_card_le
