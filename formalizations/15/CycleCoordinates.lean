import Mathlib

/-! Orbit coordinates that order an arbitrary conjugacy class representative.
The height of a point is its forward distance to the selected point of its own cycle. -/
noncomputable section
namespace CyclicDescents
open Equiv Equiv.Perm
variable {α : Type*}

def mark (p : Perm α) (x : α) : α := (Quotient.mk (SameCycle.setoid p) x).out

theorem same_mark {p : Perm α} {x y : α} (h : p.SameCycle x y) : mark p x = mark p y :=
  congrArg Quotient.out (Quotient.sound (s:=SameCycle.setoid p) h)

theorem cycle_mark (p : Perm α) (x : α) : p.SameCycle x (mark p x) :=
  (Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid p) x)).symm :
    (SameCycle.setoid p).r x (mark p x))

@[simp] theorem mark_apply (p : Perm α) (x : α) : mark p (p x)=mark p x :=
  same_mark (sameCycle_apply_left.mpr SameCycle.rfl)

@[simp] theorem mark_mark (p : Perm α) (x : α) : mark p (mark p x)=mark p x :=
  same_mark (cycle_mark p x).symm

variable [Fintype α] [LinearOrder α]

def distance (p : Perm α) (x : α) : ℕ := Nat.find (cycle_mark p x).exists_nat_pow_eq

theorem hit (p : Perm α) (x : α) : (p^distance p x) x = mark p x :=
  Nat.find_spec (cycle_mark p x).exists_nat_pow_eq

theorem distance_eq_zero {p : Perm α} {x : α} : distance p x=0 ↔ x=mark p x := by
  constructor
  · intro h; simpa only [h,pow_zero,one_apply] using hit p x
  · intro h
    apply Nat.eq_zero_of_le_zero
    exact Nat.find_min' _ (show (p^0) x=mark p x by simpa using h)

theorem distance_step {p : Perm α} {x : α} (h : x≠mark p x) :
    distance p (p x)+1=distance p x := by
  have hd : distance p x≠0 := fun he => h (distance_eq_zero.mp he)
  have hs : (p^(distance p (p x)+1)) x=mark p x := by
    rw [pow_succ,mul_apply,hit,mark_apply]
  have hle : distance p x ≤ distance p (p x)+1 := Nat.find_min' _ hs
  have hb : (p^(distance p x-1)) (p x)=mark p (p x) := by
    rw [←mul_apply,←pow_succ,show distance p x-1+1=distance p x by omega,hit,mark_apply]
  have hle' : distance p (p x) ≤ distance p x-1 := Nat.find_min' _ hb
  omega

theorem mark_of_fixed {p : Perm α} {x : α} (h : p x=x) : x=mark p x := by
  rw [←hit p x]; exact (pow_apply_eq_self_of_apply_eq_self h _).symm

theorem recover_point {p : Perm α} {x y : α} (hm : mark p x=mark p y)
    (hd : distance p x=distance p y) : x=y := by
  apply (p^distance p x).injective
  conv_rhs => rw [hd,hit]
  rw [hit,hm]

private def priority (p : Perm α) (reverse : Bool) (x : α) : ℤ :=
  if reverse then -(distance p (p (mark p x)) : ℤ) else (distance p (p (mark p x)) : ℤ)

private def cycleKey (p : Perm α) (reverse : Bool) (x : α) : ℤ ×ₗ α :=
  toLex (priority p reverse x,mark p x)

def labelKey (p : Perm α) (reverse : Bool) (x : α) : ℕ ×ₗ (ℤ ×ₗ (ℤ ×ₗ α)) :=
  toLex ((if p x=x then 0 else 1),toLex (-(distance p x : ℤ),cycleKey p reverse x))

private theorem cycleKey_apply (p : Perm α) (r : Bool) (x : α) :
    cycleKey p r (p x)=cycleKey p r x := by simp [cycleKey,priority]

theorem labelKey_injective (p : Perm α) (r : Bool) : Function.Injective (labelKey p r) := by
  intro x y he
  have h := congrArg (fun v : ℕ ×ₗ (ℤ ×ₗ (ℤ ×ₗ α)) => (ofLex (ofLex (ofLex v).2).2).2) he
  have hd := congrArg (fun v : ℕ ×ₗ (ℤ ×ₗ (ℤ ×ₗ α)) => (ofLex (ofLex v).2).1) he
  change mark p x=mark p y at h
  change -(distance p x : ℤ) = -(distance p y : ℤ) at hd
  exact recover_point h (by omega)

/-- The fixed points and the unmarked moving points form an increasing sequence
when labels are read in the new order. -/
theorem ordered_prefix {p : Perm α} {r : Bool} {x y : α}
    (hx : p x=x ∨ x≠mark p x) (hy : p y=y ∨ y≠mark p y)
    (h : labelKey p r x < labelKey p r y) : labelKey p r (p x) < labelKey p r (p y) := by
  by_cases hfx : p x=x <;> by_cases hfy : p y=y
  · simpa only [hfx,hfy] using h
  · have hfy' : p (p y)≠p y := fun he => hfy (p.injective he)
    simp [labelKey,hfx,hfy',Prod.Lex.toLex_lt_toLex]
  · simp [labelKey,hfx,hfy,Prod.Lex.toLex_lt_toLex] at h
  · have hfx' : p (p x)≠p x := fun he => hfx (p.injective he)
    have hfy' : p (p y)≠p y := fun he => hfy (p.injective he)
    have ha := distance_step (hx.resolve_left hfx)
    have hb := distance_step (hy.resolve_left hfy)
    simp [labelKey,hfx,hfy,hfx',hfy',Prod.Lex.toLex_lt_toLex,cycleKey_apply] at h ⊢
    rcases h with h | ⟨h,hkey⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,hkey⟩

theorem ordered_marks {p : Perm α} {x y : α} (hx : p x≠x) (hy : p y≠y)
    (hmx : x=mark p x) (hmy : y=mark p y) (h : labelKey p true x < labelKey p true y) :
    labelKey p true (p x) < labelKey p true (p y) := by
  have hx' : p (p x)≠p x := fun he => hx (p.injective he)
  have hy' : p (p y)≠p y := fun he => hy (p.injective he)
  have hd := distance_eq_zero.mpr hmx
  have he := distance_eq_zero.mpr hmy
  simp [labelKey,hx,hy,hd,he,Prod.Lex.toLex_lt_toLex] at h
  simp [labelKey,hx',hy',Prod.Lex.toLex_lt_toLex,cycleKey_apply]
  have h' := h
  simp [cycleKey,priority,←hmx,←hmy,Prod.Lex.toLex_lt_toLex] at h'
  rcases h' with hh|⟨hh,_⟩
  · exact Or.inl hh
  · exact Or.inr ⟨hh,h⟩

#print axioms ordered_prefix
#print axioms ordered_marks

def isMark (p : Perm α) (x : α) : Prop := p x≠x ∧ x=mark p x
noncomputable def marks (p : Perm α) : Finset α := by
  classical exact Finset.univ.filter (isMark p)
omit [LinearOrder α] in
@[simp] theorem mem_marks {p : Perm α} {x : α} : x∈marks p ↔ isMark p x := by
  classical simp [marks]

theorem card_marks (p : Perm α) : (marks p).card=p.cycleFactorsFinset.card := by
  classical
  let g : marks p → p.cycleFactorsFinset := fun x =>
    ⟨p.cycleOf x,cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (mem_marks.mp x.prop).1)⟩
  have hginj : Function.Injective g := by
    intro x y h
    have he : p.cycleOf x = p.cycleOf y := congrArg Subtype.val h
    have hx := mem_marks.mp x.prop
    have hy := mem_marks.mp y.prop
    have hs := (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr hx.1) (mem_support.mpr hy.1)).2 he
    exact Subtype.ext (hx.2.trans ((same_mark hs).trans hy.2.symm))
  have hgonto : Function.Surjective g := by
    intro c
    obtain ⟨w,hw⟩ := (mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
    have he := (p.eq_cycleOf_of_mem_cycleFactorsFinset_iff c c.prop w).2 hw
    have ht : p.cycleOf (mark p w)=c := (cycle_mark p w).cycleOf_eq.symm.trans he.symm
    have hmf : mark p w∈p.support := cycleOf_mem_cycleFactorsFinset_iff.mp (ht ▸ c.prop)
    refine ⟨⟨mark p w,mem_marks.mpr ⟨mem_support.mp hmf,(mark_mark _ _).symm⟩⟩,Subtype.ext ht⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective g ⟨hginj,hgonto⟩)

theorem before_mark (p : Perm α) (r : Bool) {x y : α} (hx : x∉marks p) (hy : y∈marks p) :
    labelKey p r x < labelKey p r y := by
  obtain ⟨hfy,hmy⟩ := mem_marks.mp hy
  have hdy := distance_eq_zero.mpr hmy
  by_cases hfx : p x=x
  · simp [labelKey,hfx,hfy,Prod.Lex.toLex_lt_toLex]
  · have hdx : distance p x≠0 := fun h => hx (mem_marks.mpr ⟨hfx,distance_eq_zero.mp h⟩)
    simp [labelKey,hfx,hfy,hdy,Prod.Lex.toLex_lt_toLex]
    omega

variable {n : ℕ}

private def keyRangeIso (p : Perm (Fin n)) (r : Bool) : Fin n ≃o Set.range (labelKey p r) :=
  monoEquivOfFin _ (by
    rw [Fintype.card_congr (Equiv.ofInjective _ (labelKey_injective p r)).symm,Fintype.card_fin])

def relabel (p : Perm (Fin n)) (r : Bool) : Perm (Fin n) :=
  (Equiv.ofInjective _ (labelKey_injective p r)).trans (keyRangeIso p r).symm.toEquiv

theorem relabel_lt (p : Perm (Fin n)) (r : Bool) {x y : Fin n} :
    relabel p r x < relabel p r y ↔ labelKey p r x < labelKey p r y :=
  (keyRangeIso p r).symm.lt_iff_lt

theorem relabel_position (p : Perm (Fin n)) (r : Bool) (x : Fin n) :
    (relabel p r x).val < n-p.cycleFactorsFinset.card ↔ x∉marks p := by
  classical
  let e := relabel p r
  let U := (marks p)ᶜ.map e.toEmbedding
  have hU (y : Fin n) : e y ∈ U ↔ y∉marks p := by simp [U]
  have hcard : U.card=n-p.cycleFactorsFinset.card := by simp only [U,Finset.card_map,Finset.card_compl,Fintype.card_fin,card_marks]
  have hcut (a b : Fin n) (ha : a∈U) (hb : b∉U) : a<b := by
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    apply (relabel_lt p r).2 (before_mark p r ((hU a).mp ha) _)
    by_contra h; exact hb ((hU b).2 h)
  change (e x).val < n-p.cycleFactorsFinset.card ↔ _
  rw [←hcard,←hU]
  by_cases hx : e x∈U
  · have hs : Finset.Iic (e x) ⊆ U := by
      intro y hy; by_contra hn; exact (hcut _ _ hx hn).not_ge (Finset.mem_Iic.mp hy)
    have h := Finset.card_le_card hs
    rw [Fin.card_Iic] at h
    exact ⟨fun _ => hx,fun _ => by omega⟩
  · have hs : U ⊆ Finset.Iio (e x) := fun a ha => Finset.mem_Iio.mpr (hcut a _ ha hx)
    have h := Finset.card_le_card hs
    rw [Fin.card_Iio] at h
    exact iff_of_false (by omega) hx

def canonical (p : Perm (Fin n)) (r : Bool) : Perm (Fin n) := (relabel p r).permCongr p
theorem canonical_conjugate (p : Perm (Fin n)) (r : Bool) : IsConj p (canonical p r) :=
  isConj_iff.mpr ⟨relabel p r,rfl⟩
@[simp] theorem canonical_apply (p : Perm (Fin n)) (r : Bool) (x : Fin n) :
    canonical p r (relabel p r x)=relabel p r (p x) := by simp [canonical]
theorem canonical_prefix (p : Perm (Fin n)) (r : Bool) :
    StrictMonoOn (canonical p r) {i : Fin n | i.val < n-p.cycleFactorsFinset.card} := by
  rintro a ha b hb hab
  obtain ⟨x,rfl⟩ := (relabel p r).surjective a
  obtain ⟨y,rfl⟩ := (relabel p r).surjective b
  rw [canonical_apply,canonical_apply,relabel_lt]
  have h {z : Fin n} (hz : z∉marks p) : p z=z ∨ z≠mark p z := by
    by_cases h : p z=z
    · exact Or.inl h
    · exact Or.inr (fun hh => hz (mem_marks.mpr ⟨h,hh⟩))
  exact ordered_prefix (h ((relabel_position p r _).1 ha)) (h ((relabel_position p r _).1 hb))
    ((relabel_lt p r).1 hab)

theorem canonical_suffix (p : Perm (Fin n)) :
    StrictMonoOn (canonical p true) {i : Fin n | n-p.cycleFactorsFinset.card ≤ i.val} := by
  rintro a ha b hb hab
  obtain ⟨x,rfl⟩ := (relabel p true).surjective a
  obtain ⟨y,rfl⟩ := (relabel p true).surjective b
  have h {z : Fin n} (h : n-p.cycleFactorsFinset.card≤(relabel p true z).val) : isMark p z := by
    apply mem_marks.mp
    by_contra hh
    exact h.not_gt ((relabel_position p true z).2 hh)
  rw [canonical_apply,canonical_apply,relabel_lt]
  exact ordered_marks (h ha).1 (h hb).1 (h ha).2 (h hb).2 ((relabel_lt p true).1 hab)

#print axioms canonical_prefix
#print axioms canonical_suffix

/-- Without a fixed point, the last image precedes the first image in the
canonical ordering that puts a longest cycle's mark last. -/
theorem canonical_seam {k : ℕ} (p : Perm (Fin (k+1))) (hf : ∀ x, p x≠x) :
    canonical p false (Fin.last k) < canonical p false 0 := by
  let e := relabel p false
  let a := e.symm 0
  let b := e.symm (Fin.last k)
  let c := p.symm a
  have ha : e a=0 := e.apply_symm_apply _
  have hb : e b=Fin.last k := e.apply_symm_apply _
  have hc : p c=a := p.apply_symm_apply _
  have hmin (x : Fin (k+1)) : ¬labelKey p false x < labelKey p false a := by
    intro h; have hh : e x<e a := (relabel_lt _ _).2 h
    rw [ha] at hh; exact (Fin.not_lt_zero _ hh)
  have hmax (x : Fin (k+1)) : ¬labelKey p false b < labelKey p false x := by
    intro h; have hh : e b<e x := (relabel_lt _ _).2 h
    rw [hb] at hh; exact (Fin.le_last _).not_gt hh
  have hlt {x y : Fin (k+1)} (hd : distance p y < distance p x) :
      labelKey p false x < labelKey p false y := by
    simp [labelKey,hf,Prod.Lex.toLex_lt_toLex]
    exact Or.inl hd
  have hcm : c=mark p c := by
    by_contra hn
    have hd := distance_step hn
    rw [hc] at hd
    exact hmin c (hlt (by omega))
  have hbm : b=mark p b := by
    by_contra hn
    exact hmax c (before_mark _ _ (fun h => hn (mem_marks.mp h).2) (mem_marks.mpr ⟨hf c,hcm⟩))
  have hab : distance p a ≤ distance p (p b) := by
    by_contra! hn
    apply hmax c
    have hb' := distance_eq_zero.mpr hbm
    have hc' := distance_eq_zero.mpr hcm
    simp [labelKey,hf,hb',hc',Prod.Lex.toLex_lt_toLex,cycleKey,priority,←hbm,←hcm]
    exact Or.inl (by simpa only [hc] using hn)
  have ham : a≠mark p a := by
    intro h
    have h' : p c=c := by calc
      p c = mark p (p c) := by simpa only [hc] using h
      _ = mark p c := mark_apply p c
      _ = c := hcm.symm
    exact hf c h'
  have hd := distance_step ham
  rw [←ha,←hb]
  change canonical p false (relabel p false b)<canonical p false (relabel p false a)
  rw [canonical_apply,canonical_apply,relabel_lt]
  exact hlt (by omega)

#print axioms canonical_seam
end CyclicDescents
