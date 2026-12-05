import BounceGrid
import FlattenHeight
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
namespace Slicing
open Set Filter
open scoped Topology

abbrev Curve (N : ℕ) := Bool × Fin N
def idx {N : ℕ} (i : Fin N) : ℤ := i.val+1
def raw (N : ℕ) (c : Curve N) (t : ℝ) := if c.1 then peak N (idx c.2) t else valley (idx c.2) t
theorem idx_pos {N : ℕ} (i : Fin N) : 1 ≤ idx i := by unfold idx; omega
theorem idx_le {N : ℕ} (i : Fin N) : idx i ≤ N := by have := i.isLt; unfold idx; omega
private theorem idx_inj {N : ℕ} {i j : Fin N} (h : idx i=idx j) : i=j := by
  unfold idx at h; apply Fin.ext; omega

theorem raw_graph_iff {N : ℕ} {t y : ℝ} : rawGraph N t y ↔ ∃ c : Curve N, raw N c t=y := by
  constructor
  · rintro ⟨i,hi,hi',hv⟩
    let j : Fin N := ⟨(i-1).toNat,by omega⟩
    have hj : idx j=i := by unfold idx j; simp; omega
    rcases hv with h|h
    · exact ⟨(false,j),by simpa [raw,hj] using h.symm⟩
    · exact ⟨(true,j),by simpa [raw,hj] using h.symm⟩
  · rintro ⟨⟨b,j⟩,rfl⟩
    exact ⟨idx j,idx_pos _,idx_le _,by cases b <;> simp [raw]⟩

theorem raw_cont (N : ℕ) (c : Curve N) : Continuous (raw N c) := by
  rcases c with ⟨b,i⟩; cases b
  · change Continuous (fun t : ℝ => |t-2*(idx i:ℝ)|); fun_prop
  · change Continuous (fun t : ℝ => width N - |t-2*(idx i:ℝ)|); fun_prop

private theorem left_valley {N : ℕ} (i : Fin N) : valley (idx i) (1/2)=2*(idx i:ℝ)-1/2 := by
  have ha : (1:ℝ) ≤ idx i := by exact_mod_cast idx_pos i
  unfold valley; rw [abs_of_nonpos (by linarith : 1/2-2*(idx i:ℝ) ≤ 0)]; ring

theorem raw_endpoints {N : ℕ} (c : Curve N) :
    raw N c (width N+1/2)=width N-raw N c (1/2) := by
  rcases c with ⟨b,i⟩
  have hi : (idx i:ℝ) ≤ N := by exact_mod_cast idx_le i
  have hr : 0 ≤ width N+1/2-2*(idx i:ℝ) := by unfold width; linarith
  have hp : (1:ℝ) ≤ idx i := by exact_mod_cast idx_pos i
  have hl : 1/2-2*(idx i:ℝ) ≤ 0 := by linarith
  cases b <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true,peak,valley,abs_of_nonneg hr,abs_of_nonpos hl] <;> ring

theorem at_left_inj (N : ℕ) : Function.Injective (fun c : Curve N => raw N c (1/2)) := by
  rintro ⟨b,i⟩ ⟨d,j⟩ eq
  cases b <;> cases d <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true,peak,left_valley,width] at eq
  · congr 1; apply idx_inj; exact_mod_cast (show (idx i:ℝ)=idx j by linarith)
  · have h : 4*idx i+4*idx j=4*(N:ℤ)+2 := by exact_mod_cast (show 4*(idx i:ℝ)+4*(idx j:ℝ)=4*(N:ℝ)+2 by linarith)
    omega
  · have h : 4*idx i+4*idx j=4*(N:ℤ)+2 := by exact_mod_cast (show 4*(idx i:ℝ)+4*(idx j:ℝ)=4*(N:ℝ)+2 by linarith)
    omega
  · congr 1; apply idx_inj; exact_mod_cast (show (idx i:ℝ)=idx j by linarith)

private theorem mixed_alt {N : ℕ} (i j : Fin N) {t : ℝ}
    (h : valley (idx i) t+valley (idx j) t=width N) :
    2*t=2*(idx i:ℝ)+2*(idx j:ℝ)-width N ∨
    2*t=2*(idx i:ℝ)+2*(idx j:ℝ)+width N := by
  have hi : (1:ℝ) ≤ idx i := by exact_mod_cast idx_pos i
  have hj : (1:ℝ) ≤ idx j := by exact_mod_cast idx_pos j
  have hI : (idx i:ℝ) ≤ N := by exact_mod_cast idx_le i
  have hJ : (idx j:ℝ) ≤ N := by exact_mod_cast idx_le j
  unfold valley width at *
  grind [abs_of_nonneg,abs_of_nonpos]

private theorem valleys_unique {N : ℕ} {i j : Fin N} (hne : i≠j) {t s : ℝ}
    (ht : valley (idx i) t=valley (idx j) t) (hs : valley (idx i) s=valley (idx j) s) : t=s := by
  have hij : (idx i:ℝ) ≠ idx j := by exact_mod_cast (fun he => hne (idx_inj he) : idx i ≠ idx j)
  have H {z : ℝ} (hz : valley (idx i) z=valley (idx j) z) : 2*z=2*(idx i:ℝ)+2*(idx j:ℝ) := by
    rcases abs_eq_abs.mp hz with he|he
    · exfalso; apply hij; linarith
    · linarith
  linarith [H ht,H hs]

private theorem mixed_unique {N : ℕ} (i j : Fin N) {t s : ℝ}
    (ht : t ∈ Ioo (1/2) (width N+1/2)) (hs : s ∈ Ioo (1/2) (width N+1/2))
    (he : valley (idx i) t+valley (idx j) t=width N)
    (he' : valley (idx i) s+valley (idx j) s=width N) : t=s := by
  rcases ht with ⟨ht,ht'⟩; rcases hs with ⟨hs,hs'⟩
  rcases mixed_alt i j he with H|H <;> rcases mixed_alt i j he' with J|J <;> linarith

theorem intersection_unique {N : ℕ} {c d : Curve N} (hne : c≠d) {t s : ℝ}
    (ht : t ∈ Ioo (1/2) (width N+1/2)) (hs : s ∈ Ioo (1/2) (width N+1/2))
    (he : raw N c t=raw N d t) (he' : raw N c s=raw N d s) : t=s := by
  rcases c with ⟨b,i⟩; rcases d with ⟨d,j⟩
  cases b <;> cases d <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true,peak] at he he'
  · exact valleys_unique (i:=i) (j:=j) (fun hij => hne (by rw [hij])) he he'
  · exact mixed_unique i j ht hs (by linarith) (by linarith)
  · exact mixed_unique i j ht hs (by linarith) (by linarith)
  · exact valleys_unique (i:=i) (j:=j) (fun hij => hne (by rw [hij])) (by linarith) (by linarith)

private def plusIndex (N : ℕ) (c : Curve N) : ℤ := if c.1 then N-idx c.2 else -idx c.2
private def minusIndex (N : ℕ) (c : Curve N) : ℤ := if c.1 then N+idx c.2 else idx c.2

private theorem plus_inj (N : ℕ) : Function.Injective (plusIndex N) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have := idx_pos i; have := idx_pos j; have := idx_le i; have := idx_le j
  cases b <;> cases c <;> simp only [plusIndex,Bool.false_eq_true,ite_false,ite_true] at h
  · congr 1; apply idx_inj; omega
  · omega
  · omega
  · congr 1; apply idx_inj; omega

private theorem minus_inj (N : ℕ) : Function.Injective (minusIndex N) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have := idx_pos i; have := idx_pos j; have := idx_le i; have := idx_le j
  cases b <;> cases c <;> simp only [minusIndex,Bool.false_eq_true,ite_false,ite_true] at h
  · congr 1; exact idx_inj h
  · omega
  · omega
  · congr 1; apply idx_inj; omega

private theorem slopes (N : ℕ) (c : Curve N) (t : ℝ) :
    raw N c t=t+2*(plusIndex N c:ℝ) ∨ raw N c t= -t+2*(minusIndex N c:ℝ) := by
  rcases c with ⟨b,i⟩
  cases b <;> simp only [raw,peak,valley,width,plusIndex,minusIndex,Bool.false_eq_true,ite_false,ite_true,
    Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_natCast] <;>
    rcases le_total 0 (t-2*(idx i:ℝ)) with ht|ht
  · left; rw [abs_of_nonneg ht]; ring
  · right; rw [abs_of_nonpos ht]; ring
  · right; rw [abs_of_nonneg ht]; ring
  · left; rw [abs_of_nonpos ht]; ring

theorem no_triple {N : ℕ} {a b c : Curve N} (hab : a≠b) (hbc : b≠c) (hac : a≠c) (t : ℝ) :
    ¬(raw N a t=raw N b t ∧ raw N b t=raw N c t) := by
  rintro ⟨h₁,h₂⟩
  have P {u v : Curve N} (hne : u≠v) : (plusIndex N u:ℝ) ≠ plusIndex N v := by
    exact_mod_cast (fun h => hne (plus_inj N h) : plusIndex N u ≠ plusIndex N v)
  have Q {u v : Curve N} (hne : u≠v) : (minusIndex N u:ℝ) ≠ minusIndex N v := by
    exact_mod_cast (fun h => hne (minus_inj N h) : minusIndex N u ≠ minusIndex N v)
  rcases slopes N a t with H|H <;> rcases slopes N b t with I|I <;> rcases slopes N c t with J|J <;>
    first | apply P hab; linarith | apply P hbc; linarith | apply P hac; linarith |
            apply Q hab; linarith | apply Q hbc; linarith | apply Q hac; linarith

private theorem root_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a<b)
    (hs : f a * f b < 0) : ∃ t ∈ Ioo a b, f t=0 := by
  rcases mul_neg_iff.mp hs with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le,ha.le⟩
    exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun H => ha.ne' (H ▸ he)),lt_of_le_of_ne ht.2 (fun H => hb.ne (H ▸ he))⟩,he⟩
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le,hb.le⟩
    exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun H => ha.ne (H ▸ he)),lt_of_le_of_ne ht.2 (fun H => hb.ne' (H ▸ he))⟩,he⟩

/-- With a single intersection, reversed endpoint orders force a proper crossing on every
pair of points straddling it, including arbitrarily close points. -/
theorem proper_crossing {N : ℕ} (hN : 0<N) (c d : Curve N) (hne : c≠d) :
    ∃ t ∈ Ioo (1/2) (width N+1/2), raw N c t=raw N d t ∧
    (∀ s ∈ Icc (1/2) (width N+1/2), raw N c s=raw N d s → s=t) ∧
    ∀ u ∈ Ico (1/2) t, ∀ v ∈ Ioc t (width N+1/2),
      (raw N c u-raw N d u)*(raw N c v-raw N d v)<0 := by
  let f := fun x => raw N c x-raw N d x
  have hf : Continuous f := (raw_cont _ _).sub (raw_cont _ _)
  have hleft : f (1/2)≠0 := fun h => hne (at_left_inj N (sub_eq_zero.mp h))
  have hv : f (width N+1/2) = -f (1/2) := by dsimp [f]; rw [raw_endpoints,raw_endpoints]; ring
  have hright : f (width N+1/2)≠0 := by rw [hv]; exact neg_ne_zero.mpr hleft
  have hp : f (1/2)*f (width N+1/2)<0 := by rw [hv]; nlinarith [sq_pos_of_ne_zero hleft]
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  obtain ⟨t,ht,he⟩ := root_between hf (show 1/2<width N+1/2 by unfold width; linarith) hp
  have hu {s : ℝ} (hs : s ∈ Icc (1/2) (width N+1/2)) (he' : f s=0) : s=t := by
    have h₁ : 1/2<s := lt_of_le_of_ne hs.1 (fun e => hleft (e ▸ he'))
    have h₂ : s<width N+1/2 := lt_of_le_of_ne hs.2 (fun e => hright (e ▸ he'))
    exact intersection_unique hne ⟨h₁,h₂⟩ ht (sub_eq_zero.mp he') (sub_eq_zero.mp he)
  refine ⟨t,ht,sub_eq_zero.mp he,fun s hs hh => hu hs (sub_eq_zero.mpr hh),?_⟩
  intro u hU v hV
  have hA : 0<f (1/2)*f u := by
    rcases lt_trichotomy (f (1/2)*f u) 0 with hh|hh|hh
    · obtain ⟨z,hz,hfz⟩ := root_between hf (lt_of_le_of_ne hU.1 (by rintro rfl; nlinarith [sq_nonneg (f (1/2))])) hh
      have := hu ⟨hz.1.le,(hz.2.trans hU.2).le.trans ht.2.le⟩ hfz; linarith [hz.2,hU.2]
    · have := hu ⟨hU.1,hU.2.le.trans ht.2.le⟩ ((mul_eq_zero.mp hh).resolve_left hleft); linarith [hU.2]
    · exact hh
  have hB : 0<f v*f (width N+1/2) := by
    rcases lt_trichotomy (f v*f (width N+1/2)) 0 with hh|hh|hh
    · obtain ⟨z,hz,hfz⟩ := root_between hf (lt_of_le_of_ne hV.2 (by intro heq; rw [heq] at hh; nlinarith [sq_nonneg (f (width N+1/2))])) hh
      have := hu ⟨ht.1.le.trans (hV.1.trans hz.1).le,hz.2.le⟩ hfz; linarith [hz.1,hV.1]
    · have := hu ⟨ht.1.le.trans hV.1.le,hV.2⟩ ((mul_eq_zero.mp hh).resolve_right hright); linarith [hV.1]
    · exact hh
  change f u*f v<0
  rcases mul_pos_iff.mp hA with hA|hA <;> rcases mul_pos_iff.mp hB with hB|hB <;>
    first | exact mul_neg_of_pos_of_neg hA.2 hB.1 | exact mul_neg_of_neg_of_pos hA.2 hB.1 |
            linarith [hA.1,hB.2]

private theorem abs_comp_flat {f : ℝ → ℝ} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => f |t|) 0 0 := by
  let g := fun t => f |t|
  have hr : HasDerivWithinAt g 0 (Ici 0) 0 :=
    h.hasDerivWithinAt.congr (fun z hz => by simp [g,abs_of_nonneg (show 0 ≤ z from hz)]) (by simp [g])
  have hneg : HasDerivAt (fun z : ℝ => f (-z)) 0 0 := by
    have hh : HasDerivAt f 0 (-(0:ℝ)) := by simpa using h
    simpa [Function.comp_def] using hh.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have hl : HasDerivWithinAt g 0 (Iic 0) 0 :=
    hneg.hasDerivWithinAt.congr (fun z hz => by simp [g,abs_of_nonpos (show z ≤ 0 from hz)]) (by simp [g])
  simpa using hl.union hr

def smoothRaw (N : ℕ) (c : Curve N) (t : ℝ) := height (width N) (raw N c t)

theorem smooth_diff {N : ℕ} (hm : 0<width N) (c : Curve N) : Differentiable ℝ (smoothRaw N c) := by
  rcases c with ⟨b,i⟩
  let m := width N
  have hm' : 0<m := hm
  let a : ℝ := 2*idx i
  have aux {f : ℝ → ℝ} (hd : Differentiable ℝ f) (h0 : HasDerivAt f 0 0) :
      Differentiable ℝ (fun t => f |t-a|) := by
    intro t
    by_cases h : t-a=0
    · have HH : DifferentiableAt ℝ (fun u => f |u|) (t-a) := by rw [h]; exact (abs_comp_flat h0).differentiableAt
      change DifferentiableAt ℝ ((fun u : ℝ => f |u|) ∘ (fun u : ℝ => u-a)) t
      exact HH.comp t (show DifferentiableAt ℝ (fun u : ℝ => u-a) t from differentiableAt_id.sub_const a)
    · exact (hd _).comp t ((hasDerivAt_abs h).differentiableAt.comp t (differentiableAt_id.sub_const _))
  cases b
  · change Differentiable ℝ (fun t => height m |t-a|)
    apply aux (fun y => (height_deriv m y).differentiableAt)
    simpa only [density_zero hm'] using height_deriv m 0
  · change Differentiable ℝ (fun t => height m (m-|t-a|))
    apply aux (f:=fun z => height m (m-z)) (fun y => (height_deriv _ _).differentiableAt.comp y
      (differentiableAt_id.const_sub m))
    have hh := (height_deriv m (m-0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_sub m)
    simpa [Function.comp_def,density_end hm'] using hh

theorem smooth_regular {N : ℕ} (hm : 0<width N) (c : Curve N) {t : ℝ}
    (ht : t ∈ Icc (1/2) (width N+1/2)) (hne : t≠2*(idx c.2:ℝ)) :
    deriv (smoothRaw N c) t≠0 := by
  rcases c with ⟨b,i⟩
  change t≠2*(idx i:ℝ) at hne
  let a : ℝ := 2*idx i
  have h0 : t-a≠0 := sub_ne_zero.mpr hne
  have hh := (hasDerivAt_abs h0).comp t ((hasDerivAt_id t).sub_const a)
  have hs : (SignType.sign (t-a):ℝ) ≠ 0 := by rcases lt_or_gt_of_ne h0 with hh|hh <;> simp [hh]
  have he := (raw_bounds (idx_pos i) (idx_le i) ht.1 ht.2).2
  change |t-a|<width N at he
  have ha := abs_pos.mpr h0
  cases b
  · have H := (height_deriv (width N) |t-a|).comp t hh
    change deriv (fun t => height (width N) |t-a|) t≠0
    simp only [Function.comp_def,id_eq] at H; rw [H.deriv]; exact mul_ne_zero (density_pos hm ha.ne' he.ne).ne' (mul_ne_zero hs one_ne_zero)
  · have H := (height_deriv (width N) (width N-|t-a|)).comp t (hh.const_sub (width N))
    change deriv (fun t => height (width N) (width N-|t-a|)) t≠0
    simp only [Function.comp_def,id_eq] at H; rw [H.deriv]; apply mul_ne_zero
    · exact (density_pos hm (by linarith) (by linarith)).ne'
    · exact neg_ne_zero.mpr (mul_ne_zero hs one_ne_zero)

end Slicing

