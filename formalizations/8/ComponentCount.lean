import CellTopology

/-! Count the actual connected components by their two boundary bands and
the parity-indexed centers of the clipped diamonds. -/
noncomputable section
namespace Slicing
open Set RectangleCells

def regions (s : Set Plane) : Set (Set Plane) :=
  {C | ∃ p ∈ s, connectedComponentIn s p = C}

theorem regions_image (e : Plane ≃ₜ Plane) (s : Set Plane) :
    regions (e '' s) = (fun C => e '' C) '' regions s := by
  ext C
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,(component_image e hp).symm⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,component_image e hp⟩

theorem regions_ncard_image (e : Plane ≃ₜ Plane) (s : Set Plane) :
    (regions (e '' s)).ncard = (regions s).ncard := by
  rw [regions_image, ncard_image_of_injective _ e.injective.image_injective]

private abbrev Pos (N : ℕ) := Fin (2*N-1) × Fin (N+1)
private abbrev Label (N : ℕ) := Option (Option (Pos N))
private def row {N : ℕ} (v : Pos N) : ℤ := v.1.val+1
private def col {N : ℕ} (v : Pos N) : ℤ := 2*v.2.val+(v.1.val:ℤ)%2
private def cell {N : ℕ} (low high : ℝ → ℝ) : Label N → Set Plane
  | none => lowerBand (1/2) ((2*N:ℕ)+1/2:ℝ) low
  | some none => upperBand (1/2) ((2*N:ℕ)+1/2:ℝ) (2*N:ℕ) high
  | some (some v) => diamond (1/2) ((2*N:ℕ)+1/2:ℝ) (row v) (col v)

private theorem indices {N : ℕ} (v : Pos N) :
    1 ≤ row v ∧ row v < (2*N:ℕ) ∧ 0 ≤ col v ∧ col v ≤ (2*N:ℕ)+1 ∧ Odd (row v+col v) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := v
  simp only [row,col]
  refine ⟨by omega,by omega,by omega,by omega,⟨(a:ℤ)/2+(a:ℤ)%2+b,by omega⟩⟩

private theorem find_indices {N : ℕ} {i j : ℤ} (hi : 1 ≤ i) (him : i < (2*N:ℕ))
    (hj : 0 ≤ j) (hjm : j ≤ (2*N:ℕ)+1) (hij : Odd (i+j)) :
    ∃ v : Pos N, row v=i ∧ col v=j := by
  obtain ⟨k,hk⟩ := hij
  refine ⟨(⟨(i-1).toNat,by omega⟩,⟨(j/2).toNat,by omega⟩),?_,?_⟩ <;>
    simp only [row,col] <;> omega

private theorem sample {N : ℕ} (hn : 2 ≤ N) (v : Pos N) :
    ∃ x : ℝ, (x,(row v:ℝ)) ∈ diamond (1/2) ((2*N:ℕ)+1/2:ℝ) (row v) (col v) := by
  obtain ⟨_,_,hl,hr,_⟩ := indices v
  have hN : (4:ℝ) ≤ (2*N:ℕ) := by exact_mod_cast (show 4 ≤ 2*N by omega)
  by_cases h₁ : col v=0
  · refine ⟨3/4,?_⟩
    simp only [diamond,mem_ofPred_eq,h₁,Int.cast_zero,sub_zero,sub_self,abs_zero,add_zero,mem_Ioo]
    constructor
    · constructor <;> linarith
    · norm_num
  by_cases h₂ : col v=(2*N:ℕ)+1
  · refine ⟨(2*N:ℕ)+1/4,?_⟩
    simp only [diamond,mem_ofPred_eq,h₂,Int.cast_add,Int.cast_one,Int.cast_natCast,
      sub_self,abs_zero,add_zero,mem_Ioo]
    exact ⟨⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · have ha : (1:ℝ) ≤ col v := by exact_mod_cast (show 1≤col v by omega)
    have hb : (col v:ℝ) ≤ (2*N:ℕ) := by exact_mod_cast (show col v≤(2*N:ℕ) by omega)
    refine ⟨col v,?_⟩
    change _ ∧ |(col v:ℝ)-(col v:ℝ)|+|(row v:ℝ)-(row v:ℝ)|<1
    exact ⟨⟨by linarith,by linarith⟩,by simp⟩

private theorem cell_injective {N : ℕ} (hn : 2 ≤ N) {low high : ℝ → ℝ}
    (hL : ∀ x, low x ≤ 1) (hU : ∀ x, (2*N:ℕ)-1 ≤ high x)
    (h0 : ∀ x, 0 ≤ low x) :
    Function.Injective (cell (N:=N) low high) := by
  let M : ℝ := (2*N:ℕ)
  have hm : 4 ≤ M := by dsimp [M]; exact_mod_cast (show 4≤2*N by omega)
  have hLU : cell (N:=N) low high none ≠ cell (N:=N) low high (some none) := by
    intro he
    have hp : ((1:ℝ),(-1/2:ℝ)) ∈ cell (N:=N) low high none :=
      ⟨⟨by norm_num,by change (1:ℝ)<M+1/2; linarith⟩,by norm_num,by linarith [h0 1]⟩
    rw [he] at hp
    have hh := hp.2.1
    have hu : M-1 ≤ high 1 := hU _
    change high 1 < -1/2 at hh
    linarith
  have both (v : Pos N) :
      cell (N:=N) low high (some (some v)) ≠ cell (N:=N) low high none ∧
      cell (N:=N) low high (some (some v)) ≠ cell (N:=N) low high (some none) := by
    obtain ⟨x,hx⟩ := sample hn v
    obtain ⟨hi,hi',_,_,_⟩ := indices v
    have hr : (1:ℝ) ≤ row v := by exact_mod_cast hi
    have hs : (row v:ℝ) ≤ (2*N:ℕ)-1 := by exact_mod_cast (show row v ≤ (2*N:ℕ)-1 by omega)
    change (x,(row v:ℝ)) ∈ cell (N:=N) low high (some (some v)) at hx
    constructor <;> intro he <;> rw [he] at hx
    · exact (not_lt_of_ge ((hL x).trans hr)) hx.2.2
    · exact (not_lt_of_ge (hs.trans (hU x))) hx.2.1
  intro a b he
  rcases a with _ | (_ | v) <;> rcases b with _ | (_ | w)
  · rfl
  · exact (hLU he).elim
  · exact ((both w).1 he.symm).elim
  · exact (hLU he.symm).elim
  · rfl
  · exact ((both w).2 he.symm).elim
  · exact ((both v).1 he).elim
  · exact ((both v).2 he).elim
  · obtain ⟨x,hx⟩ := sample hn v
    have hy : (x,(row v:ℝ)) ∈ cell (N:=N) low high (some (some w)) := he ▸ hx
    obtain ⟨hi,hj⟩ := diamond_center_unique (indices v).2.2.2.2 (indices w).2.2.2.2 hx hy
    congr 2
    apply Prod.ext <;> apply Fin.ext
    · unfold row at hi; omega
    · unfold row at hi; unfold col at hj; omega

theorem raw_component_count {N : ℕ} (hn : 2 ≤ N) {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData (1/2) ((2*N:ℕ)+1/2:ℝ) (2*N) g low high)
    (hL : ∀ x, low x ≤ 1) (hU : ∀ x, (2*N:ℕ)-1 ≤ high x) (h0 : ∀ x, 0 ≤ low x) :
    (regions (rawComplement (1/2) ((2*N:ℕ)+1/2:ℝ) (2*N:ℕ) g)).ncard = 1+N*(2*N+1) := by
  let M : ℝ := (2*N:ℕ)
  have hm : 4 ≤ M := by dsimp [M]; exact_mod_cast (show 4≤2*N by omega)
  let s := rawComplement (1/2) (M+1/2) M g
  have he : regions s = range (cell (N:=N) low high) := by
    ext C
    constructor
    · rintro ⟨p,hp,rfl⟩
      rcases classify_component H hp with hl|hu|⟨i,j,hi,hm',ho,hc⟩
      · exact ⟨none,hl.symm⟩
      · exact ⟨some none,hu.symm⟩
      · have hmem := mem_connectedComponentIn hp
        change p ∈ connectedComponentIn s p at hmem
        rw [hc] at hmem
        have hx := hmem.1
        have hd : |p.1-(j:ℝ)|<1 := by linarith only [hmem.2,abs_nonneg (p.2-(i:ℝ))]
        obtain ⟨hxl,hxr⟩ := abs_lt.mp hd
        have hj : 0 ≤ j := by
          by_contra! hh
          have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j≤ -1 by omega)
          linarith only [hx.1,hxr,hj']
        have hj' : j ≤ (2*N:ℕ)+1 := by
          by_contra! hh
          have hv : (2*N:ℕ)+2 ≤ (j:ℝ) := by exact_mod_cast (show (2*N:ℕ)+2 ≤ j by omega)
          linarith only [hx.2,hxl,hv]
        obtain ⟨v,h₁,h₂⟩ := find_indices hi hm' hj hj' ho
        exact ⟨some (some v),by simpa only [cell,h₁,h₂] using hc.symm⟩
    · rintro ⟨u,rfl⟩
      have hx : (1:ℝ) ∈ Ioo (1/2) (M+1/2) := ⟨by norm_num,by linarith⟩
      rcases u with _ | (_ | v)
      · have hp : ((1:ℝ),(-1/2:ℝ)) ∈ lowerBand (1/2) (M+1/2) low :=
          ⟨hx,by norm_num,by linarith [h0 1]⟩
        have hr : ((1:ℝ),(-1/2:ℝ)) ∈ s := by
          refine ⟨hx,⟨by norm_num,by change (-1/2:ℝ)<M+1; linarith⟩,?_⟩
          intro hg; have hh := (H.between _ hx hg).1; exact (not_le_of_gt hp.2.2) hh
        exact ⟨_,hr,lower_component H hp⟩
      · have hp : ((1:ℝ),M+1/2) ∈ upperBand (1/2) (M+1/2) M high :=
          ⟨hx,by have hh : high 1 ≤ M := H.highLe _ hx; linarith,by linarith⟩
        have hr : ((1:ℝ),M+1/2) ∈ s := by
          refine ⟨hx,⟨by change (-1:ℝ)<M+1/2; linarith,by change M+1/2<M+1; linarith⟩,?_⟩
          intro hg; exact (not_le_of_gt hp.2.1) (H.between _ hx hg).2
        exact ⟨_,hr,upper_component H hp⟩
      · obtain ⟨x,hx'⟩ := sample hn v
        obtain ⟨hi,hi',_,_,ho⟩ := indices v
        have hp := diamond_subset_raw H hi hi' ho hx'
        refine ⟨_,hp,?_⟩
        have hc := mem_connectedComponentIn hp
        rcases classify_component H hp with h|h|⟨i,j,_,_,ho',he⟩
        · rw [h] at hc
          have hr : (1:ℝ) ≤ row v := by exact_mod_cast hi
          exact (not_lt_of_ge ((hL x).trans hr) hc.2.2).elim
        · rw [h] at hc
          have hs : (row v:ℝ) ≤ (2*N:ℕ)-1 := by exact_mod_cast (show row v ≤ (2*N:ℕ)-1 by omega)
          exact (not_lt_of_ge (hs.trans (hU x)) hc.2.1).elim
        · rw [he] at hc
          obtain ⟨rfl,rfl⟩ := diamond_center_unique ho ho' hx' hc
          exact he
  change (regions s).ncard = _
  rw [he,ncard_range_of_injective (cell_injective hn hL hU h0),Nat.card_eq_fintype_card]
  simp only [Label,Pos,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  have h : 2*N-1+1=2*N := by omega
  nlinarith

#print axioms raw_component_count
end Slicing
