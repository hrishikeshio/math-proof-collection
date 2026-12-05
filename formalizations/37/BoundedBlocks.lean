import RationalDerangements

/-! Direct sums, first invariant cuts, and bounded-component permutation classes. -/
noncomputable section
namespace VatterBlocks
open VatterRange

def Cut {n : ℕ} (p : Perm n) (a : ℕ) := ∀ i : Fin n, i.val < a ↔ (p i).val < a

theorem cut_zero {n} (p : Perm n) : Cut p 0 := by intro i; simp
theorem cut_end {n} (p : Perm n) : Cut p n := fun i => iff_of_true i.isLt (p i).isLt

def atom {n} (p : Perm n) := ∀ a, 0 < a → a < n → ¬Cut p a

/-- Every position is bracketed by invariant cuts whose distance is at most L. -/
def bounded (L n : ℕ) : Set (Perm n) := {p | ∀ i : Fin n, ∃ a b,
    a ≤ i.val ∧ i.val < b ∧ b ≤ n ∧ b ≤ a+L ∧ Cut p a ∧ Cut p b}

private def imageSelector {n k} {σ : Perm k} {π : Perm n} (f : Fin k ↪o Fin n)
    (hf : ∀ i j, σ i < σ j ↔ π (f i) < π (f j)) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => π (f (σ.symm i))) (by
    intro i j hij
    exact (hf _ _).mp (by simpa using hij))

theorem cut_select {n k} {σ : Perm k} {π : Perm n} (f : Fin k ↪o Fin n)
    (hf : ∀ i j, σ i < σ j ↔ π (f i) < π (f j)) (a : ℕ) (ha : Cut π a) :
    Cut σ (small f a).card := by
  let g := imageSelector f hf
  have hdiag (i : Fin k) : g (σ i)=π (f i) := by change π (f (σ.symm (σ i))) = _; rw [σ.symm_apply_apply]
  have eq : (small f a).card=(small g a).card := by
    apply Finset.card_bij (fun i _ => σ i)
    · intro i hi
      simpa [small,hdiag,←(ha (f i))] using hi
    · intro i _ j _ e
      exact σ.injective e
    · intro i hi
      refine ⟨σ.symm i,?_,σ.apply_symm_apply i⟩
      have h := (ha (f (σ.symm i))).mpr
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,h (by change (g i).val < a; simpa [small] using hi)⟩
  intro i
  calc i.val < (small f a).card ↔ (f i).val < a := cut_spec _ _ _
       _ ↔ (g (σ i)).val < a := by rw [hdiag]; exact ha _
       _ ↔ (σ i).val < (small f a).card := by rw [eq]; exact (cut_spec _ _ _).symm

theorem bounded_closed (L : ℕ) : IsClass (bounded L) := by
  rintro k n σ π hp ⟨f,hf⟩ i
  obtain ⟨a,b,hai,hib,_,hw,ha,hb⟩ := hp (f i)
  have hab : a+(b-a)=b := by omega
  have h₁ := cut_spec f a i
  have h₂ := cut_spec f b i
  obtain ⟨_,hb',_,h₃⟩ := cut_bounds f a (b-a)
  rw [hab] at hb' h₃
  exact ⟨(small f a).card,(small f b).card,by omega,by omega,h₃,by omega,
    cut_select f hf a ha,cut_select f hf b hb⟩

theorem bounded_displacement {L n : ℕ} {π : Perm n} (hp : π ∈ bounded L n) (i : Fin n) :
    (π i).val  <  i.val+L ∧ i.val  <  (π i).val+L := by
  obtain ⟨a,b,hai,hib,_,hw,ha,hb⟩ := hp i
  have aa := ha i
  have bb := hb i
  omega

/-- The direct sum encoded using an actual common index n, with the first
block having length a and the second n-a. -/
def splitIndex {n a : ℕ} (ha : a ≤ n) : Fin n ≃ (Fin a ⊕ Fin (n-a)) where
  toFun i := if h : i.val < a then .inl ⟨i.val,h⟩ else .inr ⟨i.val-a,by have := i.isLt; omega⟩
  invFun
    | .inl i => ⟨i.val,i.isLt.trans_le ha⟩
    | .inr i => ⟨a+i.val,by have := i.isLt; omega⟩
  left_inv i := by
    by_cases h : i.val < a
    · simp [h]
    · simp only [dif_neg h]
      apply Fin.ext
      dsimp
      omega
  right_inv := by
    rintro (x|x)
    · simp [x.isLt]
    · simp

def join {n a : ℕ} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) : Perm n :=
  (splitIndex ha).trans ((Equiv.sumCongr p q).trans (splitIndex ha).symm)

theorem join_left {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (i : Fin n) (hi : i.val < a) :
    ((join ha p q) i).val=(p ⟨i.val,hi⟩).val := by simp [join,splitIndex,hi]

theorem join_right {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (i : Fin n) (hi : a ≤ i.val) :
    ((join ha p q) i).val=a+(q ⟨i.val-a,by have := i.isLt; omega⟩).val := by simp [join,splitIndex,hi.not_gt]

theorem cut_join {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) : Cut (join ha p q) a := by
  intro i
  by_cases h : i.val < a
  · rw [join_left _ _ _ _ h]
    exact iff_of_true h (p _).isLt
  · rw [join_right _ _ _ _ (by omega)]
    omega

theorem cut_symm {n a} {p : Perm n} (h : Cut p a) : Cut p.symm a := by
  intro i
  simpa using (h (p.symm i)).symm

def leftPart {n a} (ha : a ≤ n) (p : Perm n) (h : Cut p a) : Perm a where
  toFun i := ⟨(p ⟨i.val,i.isLt.trans_le ha⟩).val,(h _).mp i.isLt⟩
  invFun i := ⟨(p.symm ⟨i.val,i.isLt.trans_le ha⟩).val,(cut_symm h _).mp i.isLt⟩
  left_inv i := by simp
  right_inv i := by simp

def rightIndex {n a : ℕ} (ha : a ≤ n) : Fin (n-a) ≃ {i : Fin n // a ≤ i.val} where
  toFun i := ⟨⟨a+i.val,by have := i.isLt; omega⟩,by simp⟩
  invFun x := ⟨x.val.val-a,by have := x.val.isLt; have := x.property; omega⟩
  left_inv i := by apply Fin.ext; simp
  right_inv i := by apply Subtype.ext; apply Fin.ext; dsimp; have := i.property; omega

def rightPart {n a} (ha : a ≤ n) (p : Perm n) (h : Cut p a) : Perm (n-a) :=
  (rightIndex ha).trans ((p.subtypePerm (p:=fun i : Fin n => a ≤ i.val) (by
    intro i; have e := h i; simpa only [← Nat.not_lt] using e.not.symm)).trans (rightIndex ha).symm)

theorem join_parts {n a} (ha : a ≤ n) (p : Perm n) (h : Cut p a) :
    join ha (leftPart ha p h) (rightPart ha p h)=p := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  by_cases hi : i.val < a
  · rw [join_left _ _ _ _ hi]
    rfl
  · rw [join_right _ _ _ _ (by omega)]
    have hpi := h i
    have eq : (⟨a+(i.val-a),by have := i.isLt; omega⟩ : Fin n)=i := Fin.ext (by dsimp; omega)
    change a+((p ⟨a+(i.val-a),_⟩).val-a)=(p i).val
    rw [eq]
    omega

theorem join_left_cut {n a k} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) (hk : k ≤ a) :
    Cut (join ha p q) k ↔ Cut p k := by
  constructor
  · intro h i
    let v : Fin n := ⟨i.val,i.isLt.trans_le ha⟩
    have e := h v
    simpa only [join_left _ _ _ _ (show v.val < a from i.isLt)] using e
  · intro h i
    by_cases hi : i.val < a
    · rw [join_left _ _ _ _ hi]
      exact h ⟨i.val,hi⟩
    · rw [join_right _ _ _ _ (by omega)]
      omega

theorem join_suffix_cut {n a k} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) :
    Cut (join ha p q) (a+k) ↔ Cut q k := by
  constructor
  · intro h i
    let v : Fin n := ⟨a+i.val,by have := i.isLt; omega⟩
    have e := h v
    rw [join_right _ _ _ _ (by dsimp [v]; omega)] at e
    simpa [v] using e
  · intro h i
    by_cases hi : i.val < a
    · rw [join_left _ _ _ _ hi]
      have := (p ⟨i.val,hi⟩).isLt
      omega
    · rw [join_right _ _ _ _ (by omega)]
      have e := h ⟨i.val-a,by have := i.isLt; omega⟩
      dsimp at e
      omega

theorem join_bounded {n a L} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a))
    (haL : a ≤ L) (hq : q ∈ bounded L (n-a)) : join ha p q ∈ bounded L n := by
  intro i
  by_cases hi : i.val < a
  · exact ⟨0,a,Nat.zero_le _,hi,ha,by omega,cut_zero _,cut_join _ _ _⟩
  · let v : Fin (n-a) := ⟨i.val-a,by have := i.isLt; omega⟩
    obtain ⟨u,w,hu,hw,hwn,huw,hcu,hcw⟩ := hq v
    dsimp [v] at hu hw
    exact ⟨a+u,a+w,by omega,by omega,by omega,by omega,(join_suffix_cut _ _ _).mpr hcu,
      (join_suffix_cut _ _ _).mpr hcw⟩

theorem suffix_pattern {n a} (ha : a ≤ n) (p : Perm a) (q : Perm (n-a)) : Contains q (join ha p q) := by
  let f (x : Fin (n-a)) : Fin n := ⟨a+x.val,by have := x.isLt; omega⟩
  have hf : StrictMono f := by intro i j hij; exact Nat.add_lt_add_iff_left.mpr hij
  refine ⟨OrderEmbedding.ofStrictMono f hf,?_⟩
  intro i j
  change (q i).val < (q j).val ↔ ((join ha p q) (f i)).val < ((join ha p q) (f j)).val
  rw [join_right _ _ _ _ (by dsimp [f]; omega),join_right _ _ _ _ (by dsimp [f]; omega)]
  simp [f]

def first {n : ℕ} (hn : 0 < n) (p : Perm n) : ℕ :=
  by classical exact Nat.find (show ∃ a, 0 < a ∧ Cut p a from ⟨n,hn,cut_end _⟩)

theorem first_spec {n : ℕ} (hn : 0 < n) (p : Perm n) :
    0 < first hn p ∧ Cut p (first hn p) := by classical exact Nat.find_spec (show ∃ a, 0<a ∧ Cut p a from ⟨n,hn,cut_end _⟩)

theorem first_le {n : ℕ} (hn : 0 < n) (p : Perm n) {k} (hk : 0 < k) (hc : Cut p k) :
    first hn p ≤ k := by classical exact Nat.find_min' (show ∃ a, 0<a ∧ Cut p a from ⟨n,hn,cut_end _⟩) ⟨hk,hc⟩

theorem first_le_bound {n L : ℕ} (hn : 0 < n) {p : Perm n} (hp : p ∈ bounded L n) :
    first hn p ≤ L := by
  obtain ⟨a,b,ha,hb,_,hd,_,hcut⟩ := hp ⟨0,hn⟩
  exact (first_le hn p hb hcut).trans (by dsimp at ha; omega)

theorem first_join {n a} (hn : 0 < n) (ha : a ≤ n) (hpos : 0 < a) (p : Perm a) (q : Perm (n-a))
    (hap : atom p) : first hn (join ha p q)=a := by
  let i := first hn (join ha p q)
  have hi : i ≤ a := first_le hn _ hpos (cut_join _ _ _)
  obtain ⟨hp,hc⟩ := first_spec hn (join ha p q)
  change 0 < i at hp
  change Cut _ i at hc
  rcases hi.eq_or_lt with he | he
  · exact he
  · exact (hap i hp he ((join_left_cut _ _ _ hi).mp hc)).elim

theorem join_injective {n a : ℕ} (ha : a ≤ n) {p p' : Perm a} {q q' : Perm (n-a)}
    (he : join ha p q=join ha p' q') : p=p' ∧ q=q' := by
  constructor
  · apply Equiv.ext
    intro i
    let v : Fin n := ⟨i.val,i.isLt.trans_le ha⟩
    have e := congrArg (fun π : Perm n => (π v).val) he
    simpa only [join_left _ _ _ _ (show v.val < a from i.isLt), Fin.ext_iff] using e
  · apply Equiv.ext
    intro i
    let v : Fin n := ⟨a+i.val,by have := i.isLt; omega⟩
    have e := congrArg (fun π : Perm n => (π v).val) he
    rw [join_right _ _ _ _ (by dsimp [v]; omega),join_right _ _ _ _ (by dsimp [v]; omega)] at e
    apply Fin.ext
    simpa [v] using e

private theorem factor {n L : ℕ} (hn : 0 < n) {π : Perm n} (hπ : π ∈ bounded L n) :
    ∃ k : Fin L, ∃ hk : k.val+1 ≤ n, ∃ p : Perm (k.val+1),
      ∃ q : Perm (n-(k.val+1)), atom p ∧ q ∈ bounded L _ ∧ join hk p q=π := by
  let a := first hn π
  have ha := (first_spec hn π).1
  have hc := (first_spec hn π).2
  have haL := first_le_bound hn hπ
  have han := first_le hn π hn (cut_end π)
  change 0 < a at ha
  change a ≤ L at haL
  change a ≤ n at han
  let k : Fin L := ⟨a-1,by omega⟩
  have hka : k.val+1=a := by dsimp [k]; omega
  let Good (s : ℕ) := ∃ hs : s ≤ n, ∃ p : Perm s, ∃ q : Perm (n-s),
    atom p ∧ q ∈ bounded L _ ∧ join hs p q=π
  have hgood : Good a := by
    let p := leftPart han π hc
    let q := rightPart han π hc
    have he : join han p q=π := join_parts _ _ _
    refine ⟨han,p,q,?_,bounded_closed L hπ (he ▸ suffix_pattern han p q),he⟩
    intro j hj hja hcut
    have e := (join_left_cut han p q hja.le).mpr hcut
    rw [he] at e
    have hmin := first_le hn π hj e
    change a ≤ j at hmin
    omega
  exact ⟨k, Eq.mpr (congrArg Good hka) hgood⟩

def headTail (L n : ℕ) := (k : Fin L) × ({p : Perm (k.val+1) // atom p} × bounded L (n-(k.val+1)))

private def assemble {L n : ℕ} (h : L ≤ n) (s : headTail L n) : bounded L n :=
  let i := s.fst
  ⟨join (show i.val+1 ≤ n by have := i.isLt; omega) s.snd.1.val s.snd.2.val,
   join_bounded _ _ _ (by have := i.isLt; omega) s.snd.2.property⟩

def factorEquiv {L n : ℕ} (hL : 0 < L) (h : L ≤ n) : headTail L n ≃ bounded L n :=
  Equiv.ofBijective (assemble h) ⟨by
    rintro ⟨i,p,q⟩ ⟨j,p',q'⟩ he
    have hv := congrArg Subtype.val he
    change join _ p.val q.val=join _ p'.val q'.val at hv
    have ei := congrArg (first (hL.trans_le h)) hv
    rw [first_join _ _ (by omega) _ _ p.property, first_join _ _ (by omega) _ _ p'.property] at ei
    obtain rfl : i=j := Fin.ext (by omega)
    obtain ⟨h₁,h₂⟩ := join_injective _ hv
    congr 2 <;> exact Subtype.ext (by assumption),by
    intro π
    obtain ⟨i,hle,p,q,hp,hq,he⟩ := factor (hL.trans_le h) π.property
    exact ⟨⟨i,⟨p,hp⟩,⟨q,hq⟩⟩,Subtype.ext he⟩⟩

def atomCount (k : ℕ) := Nat.card {p : Perm k // atom p}
def blockCount (L n : ℕ) := Nat.card (bounded L n)

theorem block_count_rec {L n : ℕ} (hL : 0 < L) (h : L ≤ n) :
    blockCount L n = ∑ k : Fin L, atomCount (k.val+1)*blockCount L (n-(k.val+1)) := by
  classical
  rw [blockCount, ←Nat.card_congr (factorEquiv hL h)]
  simp [headTail,atomCount,blockCount]

end VatterBlocks
#print axioms VatterBlocks.bounded_closed
#print axioms VatterBlocks.block_count_rec
