import TwoChainBound

/-! The Albert--Brignall--Vatter double-ended fork, with isolated
singleton summands on the two sides to supply multiple digits per length. -/
namespace VatterFork
noncomputable section

/-- The first and last groups of the path are duplicated. The j preceding
groups are singleton summands, as are the labels following the path. -/
def group (j m k : ℕ) : ℕ :=
  if k ≤ j then k else if k ≤ j+m+1 then k-1 else k-2

def active (j m k : ℕ) : Prop := j ≤ group j m k ∧ group j m k ≤ j+m
instance (j m k : ℕ) : Decidable (active j m k) := inferInstanceAs (Decidable (_ ∧ _))

private def offset (j m k : ℕ) : ℤ :=
  if active j m k then (if (group j m k-j)%2=0 then -8 else 8) else 0

def X (j m k : ℕ) : ℤ := 10*(group j m k:ℤ)+(k-group j m k:ℕ)+offset j m k
def Y (j m k : ℕ) : ℤ := 10*(group j m k:ℤ)+(k-group j m k:ℕ)-offset j m k

def edge (j m a b : ℕ) : Prop :=
  active j m a ∧ active j m b ∧ (group j m a+1=group j m b ∨ group j m b+1=group j m a)

private theorem group_le (j m k : ℕ) : group j m k ≤ k ∧ k-group j m k ≤ 2 := by
  unfold group
  split_ifs <;> omega

private theorem ordered_groups {j m a b : ℕ} (h : a < b) :
    group j m a ≤ group j m b ∧ a-group j m a ≤ b-group j m b := by
  simp only [group]
  split_ifs <;> omega

private theorem sorted_scores {j m a b : ℕ} (hab : a < b) :
    (edge j m a b → Discord (X j m) (Y j m) a b) ∧
    (¬edge j m a b → X j m a < X j m b ∧ Y j m a < Y j m b) := by
  have h₁ := group_le j m a
  have h₂ := group_le j m b
  have h₃ := ordered_groups (j:=j) (m:=m) hab
  unfold edge Discord X Y offset active
  split_ifs <;> omega

private theorem coord_ne {j m a b : ℕ} (hab : a < b) :
    X j m a≠X j m b ∧ Y j m a≠Y j m b := by
  obtain ⟨hp,hn⟩ := sorted_scores (j:=j) (m:=m) hab
  by_cases he : edge j m a b
  · rcases hp he with ⟨h,k⟩ | ⟨h,k⟩ <;> omega
  · obtain ⟨h,k⟩ := hn he
    exact ⟨h.ne,k.ne⟩

private theorem X_inj (j m : ℕ) : Function.Injective (X j m) := by
  intro a b h
  rcases lt_trichotomy a b with hab | h' | hba
  · exact ((coord_ne hab).1 h).elim
  · exact h'
  · exact ((coord_ne hba).1 h.symm).elim

private theorem Y_inj (j m : ℕ) : Function.Injective (Y j m) := by
  intro a b h
  rcases lt_trichotomy a b with hab | h' | hba
  · exact ((coord_ne hab).2 h).elim
  · exact h'
  · exact ((coord_ne hba).2 h.symm).elim

private theorem discord_iff (j m a b : ℕ) : Discord (X j m) (Y j m) a b ↔ edge j m a b := by
  by_cases he : edge j m a b
  · refine iff_of_true ?_ he
    have hn : a≠b := by intro eq; subst b; simp [edge] at he
    rcases lt_or_gt_of_ne hn with h | h
    · exact (sorted_scores h).1 he
    · have ee : edge j m b a := ⟨he.2.1,he.1,he.2.2.symm⟩
      exact ((sorted_scores h).1 ee).symm
  · refine iff_of_false ?_ he
    rcases lt_trichotomy a b with h | rfl | h
    · obtain ⟨hx,hy⟩ := (sorted_scores h).2 he
      unfold Discord
      omega
    · simp [Discord]
    · have ee : ¬edge j m b a := fun e => he ⟨e.2.1,e.1,e.2.2.symm⟩
      obtain ⟨hx,hy⟩ := (sorted_scores h).2 ee
      unfold Discord
      omega

/-- Padding total J is fixed. All J+1 allocations use the same fork. -/
def fork (J j m : ℕ) : VatterRange.Perm (J+m+3) :=
  draw (fun k => X j m k.val) (fun k => Y j m k.val)
    ((X_inj j m).comp Fin.val_injective) ((Y_inj j m).comp Fin.val_injective)

private theorem repeat_group {j m a b : ℕ} (h : group j m a=group j m b) (hne : a≠b) :
    group j m a=j ∨ group j m a=j+m := by
  simp only [group] at h ⊢
  split_ifs at * <;> omega

/-- Only the two branching vertices can have three distinct neighbors. -/
private theorem three_neighbors {j m v a b c : ℕ} (ha : edge j m v a)
    (hb : edge j m v b) (hc : edge j m v c) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    group j m v=j+1 ∨ group j m v+1=j+m := by
  have repab := fun h : group j m a=group j m b => repeat_group h hab
  have repac := fun h : group j m a=group j m c => repeat_group h hac
  have repbc := fun h : group j m b=group j m c => repeat_group h hbc
  unfold edge active at ha hb hc
  omega

private theorem spine_group {j m q : ℕ} (hq : q ≤ m) : group j m (j+1+q)=j+q := by
  unfold group
  split_ifs <;> omega

private theorem spine_edge {j m q : ℕ} (hq : q < m) : edge j m (j+1+q) (j+1+(q+1)) := by
  unfold edge active
  rw [spine_group (by omega),spine_group (by omega)]
  omega

private theorem backbone_bound {J j t m M : ℕ} (hj : j ≤ J) (hm : 4 ≤ m) (hM : 4 ≤ M)
    (F : ℕ → ℕ) (hi : ∀ a < J+m+3, ∀ b < J+m+3, F a=F b → a=b)
    (he : ∀ a < J+m+3, ∀ b < J+m+3, edge j m a b → edge t M (F a) (F b)) : M ≤ m := by
  let p (q : ℕ) := group t M (F (j+1+q))
  have moves (q : ℕ) (hq : q < m) : p q+1=p (q+1) ∨ p (q+1)+1=p q :=
    (he _ (by omega) _ (by omega) (spine_edge hq)).2.2
  have reach (q : ℕ) (hq : q ≤ m-2) : p (1+q) ≤ p 1+q ∧ p 1 ≤ p (1+q)+q := by
    induction q with
    | zero => simp
    | succ q ih =>
      have old := ih (by omega)
      have now := moves (1+q) (by omega)
      rw [show 1+(q+1)=(1+q)+1 by omega]
      omega
  have lo : p 1=t+1 ∨ p 1+1=t+M := by
    have a : edge j m (j+1+1) j := by simp only [edge,active,group]; split_ifs <;> omega
    have b : edge j m (j+1+1) (j+1) := by simp only [edge,active,group]; split_ifs <;> omega
    have c := spine_edge (j:=j) (m:=m) (q:=1) (by omega)
    apply three_neighbors (he _ (by omega) _ (by omega) a) (he _ (by omega) _ (by omega) b)
      (he _ (by omega) _ (by omega) c)
    all_goals intro bad; have := hi _ (by omega) _ (by omega) bad; omega
  have high : p (m-1)=t+1 ∨ p (m-1)+1=t+M := by
    let v := j+1+(m-1)
    have a : edge j m v (j+m-1) := by dsimp [v,edge,active,group]; split_ifs <;> omega
    have b : edge j m v (j+m+1) := by dsimp [v,edge,active,group]; split_ifs <;> omega
    have c : edge j m v (j+m+2) := by dsimp [v,edge,active,group]; split_ifs <;> omega
    apply three_neighbors (he _ (by dsimp [v]; omega) _ (by omega) a)
      (he _ (by dsimp [v]; omega) _ (by omega) b)
      (he _ (by dsimp [v]; omega) _ (by omega) c)
    all_goals intro bad; have := hi _ (by omega) _ (by omega) bad; omega
  have hdiff : p 1≠p (m-1) := by
    intro bad
    have hn : F (j+1+1)≠F (j+1+(m-1)) := by
      intro hf
      have := hi _ (by omega) _ (by omega) hf
      omega
    have dup := repeat_group (j:=t) (m:=M) bad hn
    change p 1=t ∨ p 1=t+M at dup
    omega
  have both := reach (m-2) (by omega)
  rw [show 1+(m-2)=m-1 by omega] at both
  omega

private theorem forkTransport {J j t m M : ℕ} (h : VatterRange.Contains (fork J j m) (fork J t M)) :
    ∃ F : Fin (J+m+3) ↪ Fin (J+M+3),
      (∀ i k, X j m i.val < X j m k.val ↔ X t M (F i).val < X t M (F k).val) ∧
      ∀ i k, edge j m i.val k.val ↔ edge t M (F i).val (F k).val := by
  obtain ⟨F,hx,hy⟩ := transport h
  refine ⟨F,hx,?_⟩
  intro i k
  rw [←discord_iff,←discord_iff]
  unfold Discord
  exact or_congr (and_congr (hx i k) (hy k i)) (and_congr (hx k i) (hy i k))

theorem backbone_eq {J j t m M : ℕ} (hj : j ≤ J) (hm : 4 ≤ m) (hM : 4 ≤ M)
    (h : VatterRange.Contains (fork J j m) (fork J t M)) : m=M := by
  obtain ⟨F,_,he⟩ := forkTransport h
  have hlen := Fintype.card_le_of_injective F F.injective
  simp only [Fintype.card_fin] at hlen
  let f (k : ℕ) : ℕ := if hk : k < J+m+3 then (F ⟨k,hk⟩).val else 0
  apply le_antisymm (by omega)
  apply backbone_bound hj hm hM f
  · intro a ha b hb hh
    simp only [f,dif_pos ha,dif_pos hb] at hh
    exact congrArg Fin.val (F.injective (Fin.ext hh))
  · intro a ha b hb hE
    simp only [f,dif_pos ha,dif_pos hb]
    exact (he ⟨a,ha⟩ ⟨b,hb⟩).mp hE

private theorem start_edge (j m : ℕ) (hm : 4 ≤ m) : edge j m j (j+2) := by
  unfold edge active group
  split_ifs <;> omega

private theorem pre_start {j m k : ℕ} : X j m k < X j m j ↔ k < j := by
  by_cases h : k < j
  · have hn : ¬edge j m k j := by
      have hle := (group_le j m k).1
      simp only [edge,active]
      omega
    exact iff_of_true ((sorted_scores h).2 hn).1 h
  · have gk := group_le j m k
    have gj : group j m j=j := by simp [group]
    have gg : j ≤ group j m k := by unfold group; split_ifs <;> omega
    have off : -8 ≤ offset j m k := by unfold offset; split_ifs <;> omega
    have atj : X j m j=10*(j:ℤ)-8 := by simp [X,offset,active,gj]; ring
    rw [atj]
    unfold X
    exact iff_of_false (by omega) h

private theorem padding_le {J j t m : ℕ} (_hj : j ≤ J) (ht : t ≤ J) (hm : 4 ≤ m)
    (h : VatterRange.Contains (fork J j m) (fork J t m)) : j ≤ t := by
  obtain ⟨F,hx,he⟩ := forkTransport h
  let v : Fin (J+m+3) := ⟨t,by omega⟩
  let w : Fin (J+m+3) := ⟨t+2,by omega⟩
  have hs := Finite.surjective_of_injective F.injective
  obtain ⟨v',hv⟩ := hs v
  obtain ⟨w',hw⟩ := hs w
  have e : edge j m v'.val w'.val := (he v' w').mpr (by rw [hv,hw]; exact start_edge t m hm)
  have jv : j ≤ v'.val := e.1.1.trans (group_le _ _ _).1
  let lift (i : Fin j) : Fin (J+m+3) := ⟨i.val,by have := i.isLt; omega⟩
  have below (i : Fin j) : (F (lift i)).val < t := by
    have hi : i.val < v'.val := i.isLt.trans_le jv
    have no : ¬edge j m i.val v'.val := by
      have := (group_le j m i.val).1
      have := i.isLt
      simp only [edge,active]
      omega
    have before := (sorted_scores hi).2 no
    have ht' := (hx (lift i) v').mp before.1
    rw [hv] at ht'
    exact pre_start.mp ht'
  let f (i : Fin j) : Fin t := ⟨(F (lift i)).val,below i⟩
  have hf : Function.Injective f := by
    intro a b ab
    have hF : F (lift a)=F (lift b) := Fin.ext (congrArg (fun x : Fin t => x.val) ab)
    exact Fin.ext (congrArg (fun x : Fin (J+m+3) => x.val) (F.injective hF))
  simpa using Fintype.card_le_of_injective f hf

theorem fork_injective (J m : ℕ) (hm : 4 ≤ m) :
    Function.Injective (fun j : Fin (J+1) => fork J j.val m) := by
  intro x y he
  have refl (π : VatterRange.Perm (J+m+3)) : VatterRange.Contains π π :=
    ⟨(OrderIso.refl _).toOrderEmbedding,fun _ _ => Iff.rfl⟩
  change fork J x.val m = fork J y.val m at he
  have xy : VatterRange.Contains (fork J x.val m) (fork J y.val m) := by rw [he]; exact refl _
  have yx : VatterRange.Contains (fork J y.val m) (fork J x.val m) := by rw [he]; exact refl _
  exact Fin.ext (le_antisymm (padding_le (by omega) (by omega) hm xy)
    (padding_le (by omega) (by omega) hm yx))

theorem fork_twoChains (J j m : ℕ) : fork J j m ∈ twoChains (J+m+3) := by
  apply draw_twoChains _ _ _ _ (fun k => decide (group j m k.val%2=0))
  intro i k he
  have no : ¬edge j m i.val k.val := by
    unfold edge
    by_cases hi : group j m i.val%2=0 <;> by_cases hk : group j m k.val%2=0
    all_goals simp [hi,hk] at he
    all_goals omega
  rcases lt_trichotomy i.val k.val with h | h | h
  · have z := (sorted_scores h).2 no
    exact iff_of_true z.1 z.2
  · simp [h]
  · have no' : ¬edge j m k.val i.val := fun ee => no ⟨ee.2.1,ee.1,ee.2.2.symm⟩
    have z := (sorted_scores h).2 no'
    exact iff_of_false z.1.not_gt z.2.not_gt

end
end VatterFork
#print axioms VatterFork.backbone_eq
#print axioms VatterFork.fork_injective
#print axioms VatterFork.fork_twoChains
