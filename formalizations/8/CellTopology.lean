import Mathlib

/-! Ismailescu's rectangle conjecture. Components of a continuous arrangement
whose interior graph set is the union of two diagonal grids. -/
namespace RectangleCells

open Set
noncomputable section

abbrev Plane := ℝ × ℝ

def rawComplement (l r m : ℝ) (g : Plane → Prop) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (-1) (m+1) ∧ ¬g p}

def diamond (l r : ℝ) (i j : ℤ) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ |p.1-(j:ℝ)|+|p.2-(i:ℝ)|<1}

def lowerBand (l r : ℝ) (low : ℝ → ℝ) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (-1) (low p.1)}

def upperBand (l r m : ℝ) (high : ℝ → ℝ) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (high p.1) (m+1)}

def onGrid (p : Plane) : Prop :=
  ∃ k : ℤ, p.1+p.2=2*(k:ℝ) ∨ p.1-p.2=2*(k:ℝ)

structure GridData (l r : ℝ) (m : ℕ) (g : Plane → Prop) (low high : ℝ → ℝ) : Prop where
  lowContinuous : Continuous low
  highContinuous : Continuous high
  lowNonneg : ∀ x ∈ Ioo l r, 0 ≤ low x
  highLe : ∀ x ∈ Ioo l r, high x ≤ (m:ℝ)
  lowGraph : ∀ x ∈ Ioo l r, g (x,low x)
  highGraph : ∀ x ∈ Ioo l r, g (x,high x)
  between : ∀ p : Plane, p.1 ∈ Ioo l r → g p → low p.1 ≤ p.2 ∧ p.2 ≤ high p.1
  grid : ∀ p : Plane, p.1 ∈ Ioo l r → p.2 ∈ Icc 0 (m:ℝ) → (g p ↔ onGrid p)

private def band (l r : ℝ) (f h : ℝ → ℝ) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (f p.1) (h p.1)}

private theorem band_preconnected {l r : ℝ} {f h : ℝ → ℝ} (hf : Continuous f)
    (hh : Continuous h) (hfh : ∀ x ∈ Ioo l r, f x < h x) : IsPreconnected (band l r f h) := by
  let chart := fun p : Plane => (p.1, f p.1 + p.2*(h p.1-f p.1))
  have hc : Continuous chart := by unfold chart; fun_prop
  have he : chart '' ((Ioo l r) ×ˢ (Ioo (0:ℝ) 1)) = band l r f h := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨a,u⟩,⟨ha,hu⟩,he⟩
      change (a,f a+u*(h a-f a))=(x,y) at he
      injection he with h₁ h₂
      subst x
      subst y
      have hv := sub_pos.mpr (hfh a ha)
      change _ ∧ _ < _ ∧ _ < _
      exact ⟨ha,by linarith only [mul_pos hu.1 hv],by nlinarith only [mul_pos (sub_pos.mpr hu.2) hv]⟩
    · intro hy
      obtain ⟨hx,h₁,h₂⟩ := hy
      have hv := sub_pos.mpr (hfh x hx)
      refine ⟨(x,(y-f x)/(h x-f x)),⟨hx,div_pos (sub_pos.mpr h₁) hv,?_⟩,?_⟩
      · apply (div_lt_one hv).2; linarith
      · change (x,f x+(y-f x)/(h x-f x)*(h x-f x))=(x,y)
        rw [div_mul_cancel₀ _ hv.ne']; congr 1; ring
  rw [←he]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image chart hc.continuousOn

private theorem stays_below {X : Type*} [TopologicalSpace X] {S : Set X} {f h : X → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hne : ∀ z ∈ S, f z ≠ h z) {p : X} (hp : p ∈ S)
    (h₀ : f p < h p) {z : X} (hz : z ∈ connectedComponentIn S p) : f z < h z := by
  by_contra! he
  obtain ⟨y,hy,hy'⟩ := isPreconnected_connectedComponentIn.intermediate_value₂
    (mem_connectedComponentIn hp) hz hf.continuousOn hh.continuousOn h₀.le he
  exact hne y (connectedComponentIn_subset S p hy) hy'

private theorem graph_ne {l r m : ℝ} {g : Plane → Prop} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo l r, g (x,f x)) (z : Plane) (hz : z ∈ rawComplement l r m g) :
    z.2 ≠ f z.1 := by
  intro he
  apply hz.2.2
  simpa only [←he] using hf z.1 hz.1

theorem lower_component {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {p : Plane} (hp : p ∈ lowerBand l r low) :
    connectedComponentIn (rawComplement l r m g) p = lowerBand l r low := by
  have hsub : lowerBand l r low ⊆ rawComplement l r m g := by
    intro z hz
    have hH := H.between (z.1,low z.1) hz.1 (H.lowGraph _ hz.1)
    refine ⟨hz.1,⟨hz.2.1,by linarith only [hz.2.2,hH.2,H.highLe _ hz.1]⟩,?_⟩
    exact fun hh => (hz.2.2.not_ge (H.between z hz.1 hh).1)
  have hconn : IsPreconnected (lowerBand l r low) :=
    band_preconnected continuous_const H.lowContinuous
      (fun x hx => by linarith [H.lowNonneg x hx])
  apply Set.Subset.antisymm _ (hconn.subset_connectedComponentIn hp hsub)
  intro z hz
  have hm := connectedComponentIn_subset _ _ hz
  exact ⟨hm.1,hm.2.1.1,stays_below continuous_snd (H.lowContinuous.comp continuous_fst)
    (graph_ne H.lowGraph) (hsub hp) hp.2.2 hz⟩

theorem upper_component {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {p : Plane} (hp : p ∈ upperBand l r m high) :
    connectedComponentIn (rawComplement l r m g) p = upperBand l r m high := by
  have hsub : upperBand l r m high ⊆ rawComplement l r m g := by
    intro z hz
    have hH := H.between (z.1,high z.1) hz.1 (H.highGraph _ hz.1)
    refine ⟨hz.1,⟨by linarith only [hz.2.1,hH.1,H.lowNonneg _ hz.1],hz.2.2⟩,?_⟩
    exact fun hh => hz.2.1.not_ge (H.between z hz.1 hh).2
  have hconn : IsPreconnected (upperBand l r m high) :=
    band_preconnected H.highContinuous continuous_const
      (fun x hx => by linarith [H.highLe x hx])
  apply Set.Subset.antisymm _ (hconn.subset_connectedComponentIn hp hsub)
  intro z hz
  have hm := connectedComponentIn_subset _ _ hz
  exact ⟨hm.1,stays_below (H.highContinuous.comp continuous_fst) continuous_snd
    (fun y hy => (graph_ne H.highGraph y hy).symm) (hsub hp) hp.2.1 hz,hm.2.1.2⟩

theorem component_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {s : Set X} {p : X} (hp : p ∈ s) :
    connectedComponentIn (h '' s) (h p) = h '' (connectedComponentIn s p) :=
  (h.image_connectedComponentIn hp).symm

private def tile (l r : ℝ) (k h : ℤ) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ p.1+p.2 ∈ Ioo (2*(k:ℝ)) (2*((k:ℝ)+1)) ∧
    p.1-p.2 ∈ Ioo (2*(h:ℝ)) (2*((h:ℝ)+1))}

private theorem tile_diamond {l r : ℝ} (k h : ℤ) :
    tile l r k h = diamond l r (k-h) (k+h+1) := by
  ext ⟨x,y⟩
  simp only [tile,diamond,mem_ofPred_eq,Int.cast_add,Int.cast_sub,Int.cast_one,mem_Ioo]
  constructor
  · rintro ⟨hx,h₁,h₂⟩
    refine ⟨hx,?_⟩
    rcases le_total 0 (x-((k:ℝ)+h+1)) with hu | hu <;>
      rcases le_total 0 (y-((k:ℝ)-h)) with hv | hv <;>
      simp only [abs_of_nonneg,abs_of_nonpos,hu,hv] <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  · rintro ⟨hx,hz⟩
    refine ⟨hx,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      linarith only [hz,le_abs_self (x-((k:ℝ)+h+1)),neg_le_abs (x-((k:ℝ)+h+1)),
        le_abs_self (y-((k:ℝ)-h)),neg_le_abs (y-((k:ℝ)-h))]

private theorem tile_connected {l r : ℝ} (k h : ℤ) : IsPreconnected (tile l r k h) := by
  let fx : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let fy : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  have H := ((convex_Ioo l r).linear_preimage fx).inter
    (((convex_Ioo (2*(k:ℝ)) (2*((k:ℝ)+1))).linear_preimage (fx+fy)).inter
    ((convex_Ioo (2*(h:ℝ)) (2*((h:ℝ)+1))).linear_preimage (fx-fy)))
  exact H.isPreconnected

private theorem tile_avoids_grid {l r : ℝ} {k h : ℤ} {z : Plane} (hz : z ∈ tile l r k h) :
    ¬ onGrid z := by
  rintro ⟨j,he|he⟩
  · obtain ⟨ha,hb⟩ := hz.2.1
    rw [he] at ha hb
    have hl : (k:ℝ)<j := by linarith
    have hu : (j:ℝ)<k+1 := by linarith
    norm_cast at hl hu
    omega
  · obtain ⟨ha,hb⟩ := hz.2.2
    rw [he] at ha hb
    have hl : (h:ℝ)<j := by linarith
    have hu : (j:ℝ)<h+1 := by linarith
    norm_cast at hl hu
    omega

private theorem in_some_tile {l r : ℝ} {p : Plane} (hx : p.1 ∈ Ioo l r) (hn : ¬onGrid p) :
    ∃ k h, p ∈ tile l r k h := by
  let k := ⌊(p.1+p.2)/2⌋
  let h := ⌊(p.1-p.2)/2⌋
  refine ⟨k,h,hx,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have ha : (k:ℝ) ≤ (p.1+p.2)/2 := Int.floor_le _
    have he : p.1+p.2 ≠ 2*(k:ℝ) := fun he => hn ⟨k,Or.inl he⟩
    exact lt_of_le_of_ne (by linarith) (Ne.symm he)
  · have ha : (p.1+p.2)/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    linarith
  · have ha : (h:ℝ) ≤ (p.1-p.2)/2 := Int.floor_le _
    have he : p.1-p.2 ≠ 2*(h:ℝ) := fun he => hn ⟨h,Or.inr he⟩
    exact lt_of_le_of_ne (by linarith) (Ne.symm he)
  · have ha : (p.1-p.2)/2 < (h:ℝ)+1 := Int.lt_floor_add_one _
    linarith

private theorem compare_in_set {C : Set Plane} (hC : IsPreconnected C) {u v : Plane → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hne : ∀ z ∈ C, u z ≠ v z)
    {p z : Plane} (hp : p ∈ C) (hz : z ∈ C) (ha : u p < v p) : u z < v z := by
  by_contra! he
  obtain ⟨y,hy,hy'⟩ := hC.intermediate_value₂ hp hz hu.continuousOn hv.continuousOn ha.le he
  exact hne y hy hy'

private theorem tile_persists {C : Set Plane} (hC : IsPreconnected C)
    {l r : ℝ} (hx : ∀ z ∈ C, z.1 ∈ Ioo l r) (hgrid : ∀ z ∈ C, ¬onGrid z)
    {p : Plane} (hp : p ∈ C) {k h : ℤ} (ht : p ∈ tile l r k h) : C ⊆ tile l r k h := by
  intro z hz
  have hp' (j : ℤ) (y : Plane) (hy : y ∈ C) : y.1+y.2 ≠ 2*(j:ℝ) := fun he => hgrid y hy ⟨j,Or.inl he⟩
  have hm' (j : ℤ) (y : Plane) (hy : y ∈ C) : y.1-y.2 ≠ 2*(j:ℝ) := fun he => hgrid y hy ⟨j,Or.inr he⟩
  refine ⟨hx z hz,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact compare_in_set hC continuous_const (continuous_fst.add continuous_snd)
      (fun y hy => (hp' k y hy).symm) hp hz ht.2.1.1
  · apply compare_in_set hC (continuous_fst.add continuous_snd) continuous_const _ hp hz ht.2.1.2
    intro y hy; simpa using hp' (k+1) y hy
  · exact compare_in_set hC continuous_const (continuous_fst.sub continuous_snd)
      (fun y hy => (hm' h y hy).symm) hp hz ht.2.2.1
  · apply compare_in_set hC (continuous_fst.sub continuous_snd) continuous_const _ hp hz ht.2.2.2
    intro y hy; simpa using hm' (h+1) y hy

private theorem middle_indices {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {p : Plane} {k h : ℤ} (hp : p ∈ tile l r k h)
    (hlo : low p.1 < p.2) (hhi : p.2 < high p.1) : 1 ≤ k-h ∧ k-h < (m:ℤ) := by
  have hd := hp
  rw [tile_diamond] at hd
  obtain ⟨hx,hh⟩ := hd
  have h₀ := H.lowNonneg p.1 hx
  have h₁ := H.highLe p.1 hx
  have hlow := H.lowGraph p.1 hx
  have hhigh := H.highGraph p.1 hx
  have Hlo : low p.1≤(m:ℝ) := (H.between (p.1,low p.1) hx hlow).2.trans h₁
  have Hhi : 0≤high p.1 := h₀.trans (H.between (p.1,high p.1) hx hhigh).1
  constructor
  · by_contra! he
    have hle : ((k-h:ℤ):ℝ) ≤ 0 := by exact_mod_cast (show k-h≤0 by omega)
    have hdin : (p.1,low p.1) ∈ diamond l r (k-h) (k+h+1) := by
      refine ⟨hx,?_⟩
      change |p.1-_|+|low p.1-((k-h:ℤ):ℝ)|<1
      rw [abs_of_nonneg (show 0 ≤ low p.1-((k-h:ℤ):ℝ) by linarith)]
      linarith only [hh,hlo,le_abs_self (p.2-((k-h:ℤ):ℝ))]
    rw [←tile_diamond] at hdin
    exact tile_avoids_grid hdin ((H.grid (p.1,low p.1) hx ⟨h₀,Hlo⟩).1 hlow)
  · by_contra! he
    have hle : (m:ℝ) ≤ ((k-h:ℤ):ℝ) := by exact_mod_cast he
    have hdin : (p.1,high p.1) ∈ diamond l r (k-h) (k+h+1) := by
      refine ⟨hx,?_⟩
      change |p.1-_|+|high p.1-((k-h:ℤ):ℝ)|<1
      rw [abs_of_nonpos (show high p.1-((k-h:ℤ):ℝ)≤0 by linarith)]
      linarith only [hh,hhi,neg_le_abs (p.2-((k-h:ℤ):ℝ))]
    rw [←tile_diamond] at hdin
    exact tile_avoids_grid hdin ((H.grid (p.1,high p.1) hx ⟨Hhi,h₁⟩).1 hhigh)

private theorem inside_raw {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {k h : ℤ} (hb : 1≤k-h ∧ k-h<(m:ℤ)) :
    tile l r k h ⊆ rawComplement l r m g := by
  intro z hz
  have hd := hz
  rw [tile_diamond] at hd
  have hl : (1:ℝ) ≤ ((k-h:ℤ):ℝ) := by exact_mod_cast hb.1
  have hu : ((k-h:ℤ):ℝ)+1≤(m:ℝ) := by exact_mod_cast (show k-h+1≤(m:ℤ) by omega)
  have hY := hd.2
  have hdist : |z.2-((k-h:ℤ):ℝ)|<1 := by linarith only [hY,abs_nonneg (z.1-((k+h+1:ℤ):ℝ))]
  rw [abs_lt] at hdist
  have hinside : z.2 ∈ Icc 0 (m:ℝ) := ⟨by linarith [hdist.1],by linarith [hdist.2]⟩
  exact ⟨hd.1,⟨by linarith [hinside.1],by linarith [hinside.2]⟩,fun hg =>
    tile_avoids_grid hz ((H.grid z hd.1 hinside).1 hg)⟩

/-- Every actual component has exactly one of the stated geometric forms. -/
theorem classify_component {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {p : Plane} (hp : p ∈ rawComplement l r m g) :
    connectedComponentIn (rawComplement l r m g) p = lowerBand l r low ∨
    connectedComponentIn (rawComplement l r m g) p = upperBand l r m high ∨
    ∃ i j : ℤ, 1 ≤ i ∧ i < (m:ℤ) ∧ Odd (i+j) ∧
      connectedComponentIn (rawComplement l r m g) p = diamond l r i j := by
  rcases lt_or_gt_of_ne (graph_ne H.lowGraph p hp) with hl | hl
  · exact Or.inl (lower_component H ⟨hp.1,hp.2.1.1,hl⟩)
  rcases lt_or_gt_of_ne (graph_ne H.highGraph p hp) with hu | hu
  swap
  · exact Or.inr (Or.inl (upper_component H ⟨hp.1,hu,hp.2.1.2⟩))
  let C := connectedComponentIn (rawComplement l r m g) p
  have hsub : C ⊆ rawComplement l r m g := connectedComponentIn_subset _ _
  have hgrid (z : Plane) (hz : z ∈ C) : ¬onGrid z := by
    have hm := hsub hz
    have hll := stays_below (H.lowContinuous.comp continuous_fst) continuous_snd
      (fun y hy => (graph_ne H.lowGraph y hy).symm) hp hl hz
    have huu := stays_below continuous_snd (H.highContinuous.comp continuous_fst) (graph_ne H.highGraph) hp hu hz
    exact fun hg => hm.2.2 ((H.grid z hm.1 ⟨(H.lowNonneg _ hm.1).trans hll.le,
      huu.le.trans (H.highLe _ hm.1)⟩).2 hg)
  obtain ⟨k,h,ht⟩ := in_some_tile hp.1 (hgrid p (mem_connectedComponentIn hp))
  have hb := middle_indices H ht hl hu
  refine Or.inr (Or.inr ⟨k-h,k+h+1,hb.1,hb.2,⟨k,by ring⟩,?_⟩)
  rw [←tile_diamond k h]
  apply Set.Subset.antisymm
  · exact tile_persists (C:=C) isPreconnected_connectedComponentIn (fun z hz => (hsub hz).1)
      hgrid (mem_connectedComponentIn hp) ht
  · exact (tile_connected k h).subset_connectedComponentIn ht (inside_raw H hb)

#print axioms classify_component

/-- Two open diamonds of the parity grid with a common point have the same center. -/
theorem diamond_center_unique {l r : ℝ} {i j a b : ℤ} {p : Plane}
    (h₁ : Odd (i+j)) (h₂ : Odd (a+b)) (hp : p ∈ diamond l r i j)
    (hq : p ∈ diamond l r a b) : i=a ∧ j=b := by
  obtain ⟨k,hk⟩ := h₁
  obtain ⟨t,ht⟩ := h₂
  have hp' : p ∈ tile l r k (k-i) := by
    rw [tile_diamond,show k-(k-i)=i by omega,show k+(k-i)+1=j by omega]; exact hp
  have hq' : p ∈ tile l r t (t-a) := by
    rw [tile_diamond,show t-(t-a)=a by omega,show t+(t-a)+1=b by omega]; exact hq
  have interval_unique (z : ℝ) (u v : ℤ)
      (hu : 2*(u:ℝ)<z ∧ z<2*((u:ℝ)+1)) (hv : 2*(v:ℝ)<z ∧ z<2*((v:ℝ)+1)) : u=v := by
    have hlt : (u:ℝ)<(v:ℝ)+1 := by linarith only [hu.1,hv.2]
    have hgt : (v:ℝ)<(u:ℝ)+1 := by linarith only [hv.1,hu.2]
    norm_cast at hlt hgt; omega
  have := interval_unique _ _ _ hp'.2.1 hq'.2.1
  have := interval_unique _ _ _ hp'.2.2 hq'.2.2
  omega

theorem diamond_subset_raw {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {i j : ℤ} (hi : 1 ≤ i) (him : i < (m:ℤ))
    (hij : Odd (i+j)) : diamond l r i j ⊆ rawComplement l r m g := by
  obtain ⟨k,hk⟩ := hij
  have he : tile l r k (k-i)=diamond l r i j := by
    rw [tile_diamond,show k-(k-i)=i by omega,show k+(k-i)+1=j by omega]
  rw [←he]
  exact inside_raw H ⟨by omega,by omega⟩

end
end RectangleCells
