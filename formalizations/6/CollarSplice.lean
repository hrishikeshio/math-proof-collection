import CyclicEndpoints

/-! A two-sided insertion into actual finite permutations. The finite port
map records the first return on the left end after the old orbit is contracted.
Hrishikesh Huilgolkar. -/

namespace CyclicEndpoints.Collar
open Equiv
variable {m L : ℕ}

abbrev Sites (m L : ℕ) := Fin (m+2*L+1)

def near (i : Fin (L+1)) : Sites m L := ⟨i,by omega⟩
def center (i : Fin (m+1)) : Sites m L := ⟨L+i,by omega⟩
def far (i : Fin L) : Sites m L := ⟨m+L+1+i,by omega⟩

def lower (i : Fin L) : Sites m L := near i.castSucc
def upper (i : Fin L) : Sites m L := ⟨m+L+i,by omega⟩

variable (p : Perm (Fin (m+1))) (a b : Perm (Fin L))

def act (x : Sites m L) : Sites m L :=
  if h0 : x.val = 0 then Fin.last (m+2*L)
  else if h1 : x.val ≤ L then upper (a ⟨x.val-1,by omega⟩)
  else if h2 : x.val ≤ L+m then center (p ⟨x.val-L,by omega⟩)
  else lower (b ⟨x.val-(m+L+1),by omega⟩)

@[simp] theorem act_zero : act p a b 0 = Fin.last (m+2*L) := by
  simp [act]

@[simp] theorem act_near (i : Fin L) : act p a b (near i.succ) = upper (a i) := by
  simp [act,near, Nat.succ_le_of_lt i.isLt]

@[simp] theorem act_center {i : Fin (m+1)} (hi : i ≠ 0) :
    act p a b (center (L:=L) i) = center (p i) := by
  have h : 0 < (i:ℕ) := by simpa [Fin.pos_iff_ne_zero] using hi
  simp [act,center,hi,show ¬ L+i.val ≤ L by omega,
    show L+i.val ≤ L+m by omega]

@[simp] theorem act_far (i : Fin L) : act p a b (far i) = lower (b i) := by
  simp [act,far,show ¬m+L+1+i.val ≤ L by omega,
    show ¬m+L+1+i.val ≤ L+m by omega]

theorem surjective (hp : p 0 = Fin.last m) : Function.Surjective (act p a b) := by
  intro y
  by_cases h0 : y.val < L
  · let j : Fin L := ⟨y,h0⟩
    exact ⟨far (b.symm j),by rw [act_far,b.apply_symm_apply]; rfl⟩
  by_cases h1 : y.val < L+m
  · let j : Fin (m+1) := ⟨y.val-L,by omega⟩
    have ne : p.symm j ≠ 0 := by
      intro e
      have H := (p.symm_apply_eq.mp e).trans hp
      have := congrArg Fin.val H
      change y.val-L=m at this
      omega
    exact ⟨center (p.symm j),by rw [act_center p a b ne,p.apply_symm_apply]; apply Fin.ext; dsimp [center,j]; omega⟩
  by_cases h2 : y.val < m+2*L
  · let j : Fin L := ⟨y.val-(m+L),by omega⟩
    exact ⟨near (a.symm j).succ,by rw [act_near,a.apply_symm_apply]; apply Fin.ext; dsimp [upper,j]; omega⟩
  exact ⟨0,by rw [act_zero]; apply Fin.ext; dsimp; omega⟩

noncomputable def wrap (hp : p 0 = Fin.last m) : Perm (Sites m L) :=
  Equiv.ofBijective (act p a b) ((Finite.surjective_iff_bijective).mp (surjective p a b hp))

@[simp] theorem wrap_apply (hp : p 0 = Fin.last m) (x : Sites m L) :
    wrap p a b hp x = act p a b x := rfl

/-- A triple can violate either avoidance condition only if its first value
is lower than its last. In that case every intermediate value must lie between them. -/
theorem avoids_iff_between {n : ℕ} (f : Perm (Fin n)) : Avoids f ↔
    ∀ i j k, i<j → j<k → f i<f k → f i<f j ∧ f j<f k := by
  constructor
  · intro H i j k hij hjk hik
    have hn := H i j k hij hjk
    have h₁ := f.injective.ne hij.ne
    have h₂ := f.injective.ne hjk.ne
    rcases lt_or_gt_of_ne h₁ with hh|hh <;> rcases lt_or_gt_of_ne h₂ with gg|gg <;> grind
  · intro H i j k hij hjk
    exact ⟨fun ⟨hik,hkj⟩ => (H i j k hij hjk hik).2.not_gt hkj,
      fun ⟨hji,hik⟩ => (H i j k hij hjk hik).1.not_gt hji⟩

/-- If all edges of a permutation except possibly one preserve a natural
statistic, the omitted edge does too. This also works for a singleton cycle. -/
theorem missing_edge {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) (v : α) (g : α → ℕ)
    (keep : ∀ i, i ≠ v → g (f i) = g i) : g (f v) = g v := by
  classical
  have h := Equiv.sum_comp f g
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ←Finset.add_sum_erase _ g (Finset.mem_univ v)] at h
  have R : (∑ i ∈ Finset.univ.erase v, g (f i)) = ∑ i ∈ Finset.univ.erase v, g i :=
    Finset.sum_congr rfl (fun i hi => keep i (Finset.mem_erase.mp hi).1)
  rw [R] at h
  omega

theorem constant_of_orbit {α : Type*} [Fintype α] (f : Perm α) (g : α → ℕ)
    (one : ∀ i j, f.SameCycle i j) (keep : ∀ i, g (f i) = g i) (i j : α) : g i = g j := by
  have H (k : ℕ) : g ((f^k) i) = g i := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply,keep,ih]
  obtain ⟨k,hk⟩ := (one i j).exists_nat_pow_eq
  simpa [hk] using (H k).symm

/-- The two auxiliary permutations give the return map at the L+1 left
ports. A return through the old orbit lands at port L. -/
def port (hL : 0<L) (z : Fin (L+1)) : Fin (L+1) :=
  Fin.cases (b ⟨L-1,by omega⟩).castSucc
    (fun i => if hz : (a i).val=0 then Fin.last L else (b ⟨(a i).val-1,by omega⟩).castSucc) z

/-- A single orbit of the return map splices a single old orbit to a single
new orbit. Both orbit hypotheses require the whole finite ground set. -/
theorem wrap_transitive (hp : p 0 = Fin.last m) (hL : 0<L)
    (old : ∀ i j, p.SameCycle i j)
    (cap : ∀ i j, ∃ k : ℕ, ((port a b hL)^[k]) i = j) :
    ∀ x y, (wrap p a b hp).SameCycle x y := by
  classical
  let τ := wrap p a b hp
  let g (x : Sites m L) : ℕ := if τ.SameCycle 0 x then 1 else 0
  have keep₀ (x : Sites m L) : g (τ x) = g x := by simp [g]
  have keep (x : Sites m L) : g (act p a b x) = g x := keep₀ x
  have keepCenter (i : Fin (m+1)) : g (center (p i)) = g (center i) := by
    have except (j : Fin (m+1)) (hj : j ≠ 0) : g (center (p j)) = g (center j) := by
      simpa [act_center p a b hj] using keep (center j)
    rcases eq_or_ne i 0 with rfl | hi
    · exact missing_edge p 0 (fun j => g (center j)) except
    · exact except i hi
  have oldEq : ∀ i j : Fin (m+1), g (center i) = g (center j) :=
    constant_of_orbit p (fun j => g (center j)) old keepCenter
  have farEq (j : Fin L) : g (lower (b j)) = g (far j) := by simpa using keep (far j)
  have portEq (i : Fin (L+1)) : g (near (port a b hL i)) = g (near i) := by
    induction i using Fin.cases with
    | zero =>
      let j : Fin L := ⟨L-1,by omega⟩
      have farTop : far (m:=m) j = Fin.last (m+2*L) := by
        apply Fin.ext; dsimp [far,j]; omega
      calc g (near (port a b hL 0)) = g (lower (b j)) := rfl
           _ = g (far j) := farEq j
           _ = g (near 0) := by rw [farTop]; change _ = g 0; simpa only [act_zero] using keep 0
    | succ i =>
      have hstep : g (upper (a i)) = g (near i.succ) := by simpa using keep (near i.succ)
      by_cases h : (a i).val=0
      · have e₁ : near (m:=m) (Fin.last L) = center (0 : Fin (m+1)) := by
          apply Fin.ext; simp [near,center]
        have e₂ : center (L:=L) (Fin.last m) = upper (m:=m) (a i) := by
          apply Fin.ext; simp [center,upper,h,Nat.add_comm]
        simpa [port,h,e₁,←e₂] using (oldEq 0 (Fin.last m)).trans (e₂ ▸ hstep)
      · let j : Fin L := ⟨(a i).val-1,by omega⟩
        have matchFar : far (m:=m) j = upper (a i) := by
          apply Fin.ext; dsimp [far,upper,j]; omega
        have H := (farEq j).trans (matchFar ▸ hstep)
        simpa only [port,Fin.cases_succ,dif_neg h,lower,j] using H
  have nearEq (i : Fin (L+1)) : g (near i) = g 0 := by
    obtain ⟨k,hk⟩ := cap 0 i
    have e (n : ℕ) : g (near (((port a b hL)^[n]) 0)) = g 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',portEq,ih]
    simpa [hk] using e k
  have allEq (x : Sites m L) : g x = g 0 := by
    by_cases left : x.val ≤ L
    · exact nearEq ⟨x,by omega⟩
    by_cases middle : x.val ≤ L+m
    · let i : Fin (m+1) := ⟨x.val-L,by omega⟩
      have e₁ : x = center i := by apply Fin.ext; dsimp [center,i]; omega
      have e₂ : center (0:Fin (m+1)) = near (m:=m) (Fin.last L) := by
        apply Fin.ext; simp [center,near]
      rw [e₁,oldEq i 0,e₂,nearEq]
    · let j : Fin L := ⟨x.val-(m+L+1),by omega⟩
      have e₁ : x = far j := by apply Fin.ext; dsimp [far,j]; omega
      rw [e₁,←farEq]
      exact nearEq (b j).castSucc
  have hits (x : Sites m L) : τ.SameCycle 0 x := by
    by_contra hn
    simpa [g,hn,Perm.SameCycle.refl τ 0] using allEq x
  exact fun x y => (hits x).symm.trans (hits y)

private theorem sector_bounds (hp : p 0 = Fin.last m) (x : Sites m L) :
    (x.val=0 → (act p a b x).val = m+2*L) ∧
    (0<x.val → x.val≤L → m+L ≤ (act p a b x).val) ∧
    (L<x.val → x.val≤L+m → L ≤ (act p a b x).val ∧ (act p a b x).val < m+L) ∧
    (L+m<x.val → (act p a b x).val < L) := by
  refine ⟨fun hx => ?_,fun hx hy => ?_,fun hx hy => ?_,fun hx => ?_⟩
  · have hh : x = 0 := Fin.ext hx
    simp [hh]
  · let i : Fin L := ⟨x.val-1,by omega⟩
    have hh : x = near i.succ := by apply Fin.ext; dsimp [near,i]; omega
    simp [hh,upper]
  · let i : Fin (m+1) := ⟨x.val-L,by omega⟩
    have hi : i ≠ 0 := by
      intro e
      have := congrArg Fin.val e
      change x.val-L=0 at this
      omega
    have hm : p i ≠ Fin.last m := (hp ▸ p.injective.ne hi)
    have hpi : (p i).val < m := by
      have := mt Fin.ext hm
      change (p i).val ≠ m at this
      omega
    have hh : x = center i := by apply Fin.ext; dsimp [center,i]; omega
    rw [hh,act_center p a b hi]
    dsimp only [center]
    omega
  · let j : Fin L := ⟨x.val-(m+L+1),by omega⟩
    have hh : x = far j := by apply Fin.ext; dsimp [far,j]; omega
    rw [hh,act_far]
    exact (b j).isLt

theorem wrap_avoids (hp : p 0 = Fin.last m) (hp' : Avoids p) (ha : Avoids a) (hb : Avoids b) :
    Avoids (wrap p a b hp) := by
  apply (avoids_iff_between _).mpr
  intro i j k hij hjk hik
  have ij : i.val < j.val := hij
  have jk : j.val < k.val := hjk
  have ik : (act p a b i).val < (act p a b k).val := hik
  have ci := sector_bounds p a b hp i
  have ck := sector_bounds p a b hp k
  have common : (0 < i.val ∧ k.val≤L) ∨ (L < i.val ∧ k.val≤L+m) ∨ L+m < i.val := by
    have := (act p a b k).isLt
    omega
  change act p a b i < act p a b j ∧ act p a b j < act p a b k
  rcases common with ⟨lo,up⟩ | ⟨lo,up⟩ | lo
  · have rep (x : Sites m L) (hx : 0<x.val) (hy : x.val≤L) :
        ∃ v : Fin L, x = near v.succ := by
      refine ⟨⟨x.val-1,by omega⟩,Fin.ext ?_⟩
      dsimp [near]; omega
    obtain ⟨i,rfl⟩ := rep i lo (by omega)
    obtain ⟨j,rfl⟩ := rep j (by omega) (by omega)
    obtain ⟨k,rfl⟩ := rep k (by omega) up
    simp only [act_near] at ik ⊢
    simp only [upper,near,Fin.lt_def,Fin.val_succ] at ij jk ik ⊢
    have H := (avoids_iff_between a).mp ha i j k (by exact_mod_cast (show i.val<j.val by omega))
      (by exact_mod_cast (show j.val<k.val by omega)) (by exact_mod_cast (show (a i).val<(a k).val by omega))
    change (a i).val < (a j).val ∧ (a j).val < (a k).val at H
    omega
  · have rep (x : Sites m L) (hx : L<x.val) (hy : x.val≤L+m) :
        ∃ v : Fin (m+1), v≠0 ∧ x = center v := by
      let v : Fin (m+1) := ⟨x.val-L,by omega⟩
      refine ⟨v,?_,Fin.ext (by dsimp [center,v]; omega)⟩
      intro he
      have := congrArg Fin.val he
      change x.val-L=0 at this
      omega
    obtain ⟨i,hi,rfl⟩ := rep i lo (by omega)
    obtain ⟨j,hj,rfl⟩ := rep j (by omega) (by omega)
    obtain ⟨k,hk,rfl⟩ := rep k (by omega) up
    simp only [act_center p a b hi,act_center p a b hj,act_center p a b hk] at ik ⊢
    simp only [center,Fin.lt_def] at ij jk ik ⊢
    have H := (avoids_iff_between p).mp hp' i j k (by exact_mod_cast (show i.val<j.val by omega))
      (by exact_mod_cast (show j.val<k.val by omega)) (by exact_mod_cast (show (p i).val<(p k).val by omega))
    change (p i).val < (p j).val ∧ (p j).val < (p k).val at H
    omega
  · have rep (x : Sites m L) (hx : L+m<x.val) :
        ∃ v : Fin L, x = far v := by
      refine ⟨⟨x.val-(m+L+1),by omega⟩,Fin.ext ?_⟩
      dsimp [far]; omega
    obtain ⟨i,rfl⟩ := rep i lo
    obtain ⟨j,rfl⟩ := rep j (by omega)
    obtain ⟨k,rfl⟩ := rep k (by omega)
    simp only [act_far] at ik ⊢
    simp only [far,lower,near,Fin.val_castSucc,Fin.lt_def] at ij jk ik ⊢
    have H := (avoids_iff_between b).mp hb i j k (by exact_mod_cast (show i.val<j.val by omega))
      (by exact_mod_cast (show j.val<k.val by omega)) (by exact_mod_cast (show (b i).val<(b k).val by omega))
    exact H

end CyclicEndpoints.Collar
