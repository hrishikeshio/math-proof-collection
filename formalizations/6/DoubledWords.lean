import CollarLanguage

/-! Inflating each site of a reverse-layered permutation by an increasing
pair. The aligned internal cuts on the two sides are exactly the doubled
cuts of the original two words. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {k : ℕ}

def half (i : Fin (2*k)) : Fin k := ⟨i.val/2,by omega⟩
def pair (j : Fin k) (bit : Fin 2) : Fin (2*k) := ⟨2*j.val+bit.val,by omega⟩
def bit (i : Fin (2*k)) : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩

@[simp] theorem half_pair (j : Fin k) (b : Fin 2) : half (pair j b)=j :=
  Fin.ext (by dsimp [half,pair]; omega)
@[simp] theorem bit_pair (j : Fin k) (b : Fin 2) : bit (pair j b)=b :=
  Fin.ext (by dsimp [bit,pair]; omega)
@[simp] theorem pair_half (i : Fin (2*k)) : pair (half i) (bit i)=i :=
  Fin.ext (by dsimp [pair,half,bit]; omega)

def inflate (a : Perm (Fin k)) : Perm (Fin (2*k)) where
  toFun i := pair (a (half i)) (bit i)
  invFun i := pair (a.symm (half i)) (bit i)
  left_inv i := by simp
  right_inv i := by simp

@[simp] theorem inflate_pair (a : Perm (Fin k)) (j : Fin k) (b : Fin 2) :
    inflate a (pair j b) = pair (a j) b := by simp [inflate]

private theorem pair_lt {i j : Fin k} {u v : Fin 2} :
    pair i u < pair j v ↔ i < j ∨ (i=j ∧ u<v) := by
  change 2*i.val+u.val<2*j.val+v.val ↔ i.val<j.val ∨ (i=j ∧ u.val<v.val)
  rw [Fin.ext_iff]
  have := u.isLt
  have := v.isLt
  omega

theorem inflate_avoids {a : Perm (Fin k)} (av : Avoids a) : Avoids (inflate a) := by
  apply (avoids_iff_between _).mpr
  intro i j l ij jl il
  conv at ij => lhs; rw [←pair_half i]
  conv at ij => rhs; rw [←pair_half j]
  conv at jl => lhs; rw [←pair_half j]
  conv at jl => rhs; rw [←pair_half l]
  change pair (a (half i)) (bit i) < pair (a (half l)) (bit l) at il
  change pair (a (half i)) (bit i)<pair (a (half j)) (bit j) ∧
      pair (a (half j)) (bit j)<pair (a (half l)) (bit l)
  simp only [pair_lt,a.injective.eq_iff] at ij jl il ⊢
  rcases ij with ij|⟨eq,bitI⟩ <;> rcases jl with jl|⟨eq',bitJ⟩
  · have h := (avoids_iff_between _).mp av _ _ _ ij jl (il.resolve_right (fun e => (ij.trans jl).ne e.1))
    exact ⟨Or.inl h.1,Or.inl h.2⟩
  · rw [eq'] at ij ⊢
    exact ⟨Or.inl (il.resolve_right fun e => ij.ne e.1),Or.inr ⟨rfl,bitJ⟩⟩
  · rw [←eq] at jl ⊢
    exact ⟨Or.inr ⟨rfl,bitI⟩,Or.inl (il.resolve_right fun e => jl.ne e.1)⟩
  · exact ⟨Or.inr ⟨eq,bitI⟩,Or.inr ⟨eq',bitJ⟩⟩

theorem joint_double (a b : Perm (Fin k)) (d : ℕ) :
    joint (inflate a) (inflate b) (2*d) ↔ joint a b d := by
  constructor
  · rintro ⟨left,right⟩
    constructor
    · intro i hi
      have h := left (pair i 0) (by change 2*i.val+0 < 2*d; omega)
      rw [inflate_pair] at h
      change 2*k ≤ 2*(a i).val+0+2*d at h
      omega
    · intro i hi
      have h := right (pair i 0) (by change 2*k ≤ 2*i.val+0+2*d; omega)
      rw [inflate_pair] at h
      change 2*(b i).val+0<2*d at h
      omega
  · rintro ⟨left,right⟩
    constructor
    · intro i hi
      have h := left (half i) (by change i.val/2 < d; omega)
      change 2*k ≤ 2*(a (half i)).val+i.val%2+2*d
      omega
    · intro i hi
      have h := right (half i) (by change k ≤ i.val/2+d; omega)
      change 2*(b (half i)).val+i.val%2<2*d
      omega

theorem joint_even {a b : Perm (Fin k)} {d : ℕ} (hd : d < 2*k)
    (cut : joint (inflate a) (inflate b) d) : d%2=0 := by
  by_contra ne
  let j : Fin k := ⟨d/2,by omega⟩
  let i := pair j 0
  have l := cut.1 i (by change 2*(d/2)+0<d; omega)
  change 2*k ≤ (inflate a (pair j 0)).val + d at l
  rw [inflate_pair] at l
  change 2*k ≤ 2*(a j).val+0+d at l
  -- The site sharing i's pair also occupies the upper image interval.
  have imageSize : (Finset.univ.filter (fun t : Fin (2*k) => 2*k ≤ t.val+d)).card=d := by
    have eq : Finset.univ.filter (fun t : Fin (2*k) => 2*k ≤ t.val+d) =
        Finset.univ.image (fun x : Fin d => (⟨2*k-d+x.val,by omega⟩ : Fin (2*k))) := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · intro h
        exact ⟨⟨t.val-(2*k-d),by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨x,rfl⟩
        dsimp
        omega
    rw [eq,Finset.card_image_of_injective _ (fun u v e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))]
    simp
  let src := Finset.univ.filter (fun t : Fin (2*k) => t.val<d)
  let dst := Finset.univ.filter (fun t : Fin (2*k) => 2*k ≤ t.val+d)
  have srcSize : src.card=d := by
    have e : src=Finset.Iio (⟨d,hd⟩ : Fin (2*k)) := by ext; simp [src,Fin.lt_def]
    rw [e,Fin.card_Iio]
  have all : src.map (inflate a).toEmbedding ⊆ dst := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,cut.1 t (Finset.mem_filter.mp ht).2⟩
  have same : src.map (inflate a).toEmbedding = dst := Finset.eq_of_subset_of_card_le all (by
    rw [Finset.card_map,srcSize]; exact imageSize.le)
  let t := pair j 1
  have hit : inflate a t ∈ dst := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change 2*k ≤ (inflate a (pair j 1)).val+d
    rw [inflate_pair]
    change 2*k ≤ 2*(a j).val+1+d
    omega
  rw [←same] at hit
  obtain ⟨t',ht,eq⟩ := Finset.mem_map.mp hit
  have e : t'=t := (inflate a).injective eq
  have h := (Finset.mem_filter.mp ht).2
  rw [e] at h
  change 2*(d/2)+1<d at h
  omega

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.joint_even
