import Mathlib

/-!
# Rational moment certificate for the fixed-perimeter tetrahedron problem

Hrishikesh Huilgolkar. East, Hendriksen and Park's Conjectures 4.1 and
4.2 specify the denominator 229024. Jandhyala derived the marked
broken-stick integral and published earlier numerical estimates. The
quadrature below uses weights and nodes that are exact rationals.

https://arxiv.org/pdf/2112.00899#page=12
https://vamshij.com/research/broken-stick-feynman/
-/

namespace TetrahedronQuadrature

open MeasureTheory

def denominator : ℕ := 2^48
abbrev Node := ℕ × ℕ

def rows : ℕ → List Node
  | 1 => [(0, 591910442177), (20394096570140, 7855732659897), (57402238269128, 19843659957574), (106173460405681, 32194695440651), (159727371755434, 40219393836633), (210393241795673, 40386963967884), (250914255771584, 31485225131399), (275496052482938, 15072403037690)]
  | 3 => [(0, 24594616727), (29605908763559, 1165121068553), (69789134001009, 5606529172950), (118541430057031, 13952769915533), (169723893314622, 23511120660709), (216827465021338, 29059360029358), (253852444886425, 25928167418163), (276089175547445, 13342327802401)]
  | 4 => [(0, 6515624477), (34178698260147, 532930815344), (75537593111667, 3301379741993), (124092876736322, 9776184559759), (174121554495899, 18653473947250), (219621850368059, 25162214501732), (255118373189927, 23774985742502), (276343663823029, 12617307303960)]
  | 5 => [(0, 1951953724), (38693724659093, 265272014165), (81010426867206, 2049146928710), (129278727216050, 7079281029963), (178181713320017, 15097321446231), (222182290840120, 22034489597406), (256272846629132, 21927352541193), (276575172653133, 11966606406070)]
  | 6 => [(0, 646177649), (43133630436800, 141569538342), (86223250798292, 1329616390719), (134134111579147, 5272836510069), (181942413872753, 12431368128761), (224537286687276, 19486141342650), (257330025219818, 20327163667485), (276786681779272, 11379402422120)]
  | 7 => [(0, 232463312), (47486230374351, 80097851857), (91191209378141, 896032841361), (138689728459428, 4024036934828), (185436076729812, 10390913903377), (226710840322977, 17382029708496), (258301758172782, 18929781415529), (276980676844008, 10846869705962)]
  | _ => []

def exponents : List ℕ := [1,3,4,5,6,7]

/-- The rule for weight x^(d/2), applied to the k-th power of 1-x. -/
def nodeMoment (k : ℕ) (item : Node) : ℚ :=
  ((item.2:ℚ)/denominator) * (1-(item.1:ℚ)/denominator)^k
def ruleMoment (d k : ℕ) : ℚ := ((rows d).map (nodeMoment k)).sum

/-- Exact beta moments after the change of variable x = y². -/
def moment (d : ℕ) : ℕ → ℚ
  | 0 => 2/(d+2:ℚ)
  | k+1 => moment d k*(2*(k+1))/(d+2+2*(k+1))

private lemma moment_nonneg (d k : ℕ) : 0 ≤ moment d k := by
  induction k with
  | zero => simp only [moment]; positivity
  | succ k ih => simp only [moment]; positivity

private lemma moment_decreases (d : ℕ) : Antitone (moment d) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [moment,div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (moment_nonneg d k) (show 0 ≤ (d:ℚ)+2 by positivity)]

private def valid (d : ℕ) : Bool :=
  ((List.range 56).all fun k => decide (moment d k ≤ ruleMoment d k)) &&
  ((rows d).all fun x => decide (x.1 ≤ denominator)) &&
  (((rows d).getD 0 (0,0)).1 == 0) &&
  decide (moment d 55 ≤ ((rows d).getD 0 (0,0)).2 / (denominator:ℚ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem valid_rules : exponents.all valid = true := by decide +kernel

theorem moment_bound (d k : ℕ) (hd : d ∈ exponents) : moment d k ≤ ruleMoment d k := by
  have h := List.all_eq_true.mp valid_rules d hd
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  by_cases hk : k < 56
  · exact of_decide_eq_true (List.all_eq_true.mp h.1.1.1 k (List.mem_range.mpr hk))
  · have hm := moment_decreases d (show 55 ≤ k by omega)
    apply le_trans (le_trans hm h.2)
    have members := h.1.1.2
    have hz := h.1.2
    cases he : rows d with
    | nil =>
      simp [ruleMoment,he]
    | cons a tail =>
      rw [he] at members hz
      rw [ruleMoment,he]
      simp only [List.getD_cons_zero] at hz ⊢
      change (a.2:ℚ)/denominator ≤ nodeMoment k a+(tail.map (nodeMoment k)).sum
      have hn : 0 ≤ (tail.map (nodeMoment k)).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
        have hv' : v.1 ≤ denominator := of_decide_eq_true (List.all_eq_true.mp members v (by simp [hv]))
        have hr : (v.1:ℚ)/denominator ≤ 1 := (div_le_one (by norm_num [denominator])).mpr (by exact_mod_cast hv')
        unfold nodeMoment
        exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hr) _)
      simpa [nodeMoment,hz] using le_add_of_nonneg_right (a:=(a.2:ℚ)/denominator) hn

def density (d k : ℕ) (x : ℝ) := 2*x^(d+1)*(1-x^2)^k

/-- The numerical moment bound applies to the genuine weighted integral. -/
theorem moment_integral (d k : ℕ) : ∫ x in (0:ℝ)..1, density d k x = (moment d k : ℝ) := by
  induction k with
  | zero =>
    simp only [density,pow_zero,mul_one,intervalIntegral.integral_const_mul,integral_pow,moment]
    norm_num
    ring
  | succ k ih =>
    let A : ℝ := d+2+2*(k+1)
    let B : ℝ := 2*(k+1)
    let F (x : ℝ) := 2*x^(d+2)*(1-x^2)^(k+1)
    have hdv (x : ℝ) : HasDerivAt F (A*density d (k+1) x-B*density d k x) x := by
      dsimp [F,A,B,density]
      convert! (((hasDerivAt_pow (d+2) x).const_mul (2:ℝ)).mul
        (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_pow 2 x)).pow (k+1))) using 1
      push_cast
      simp only [Pi.pow_apply,Pi.sub_apply,pow_succ]
      ring
    have hint (i : ℕ) : IntervalIntegrable (density d i) volume 0 1 := by
      apply Continuous.intervalIntegrable; unfold density; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdv x)
      (((hint (k+1)).const_mul _).sub ((hint k).const_mul _))
    rw [intervalIntegral.integral_sub ((hint (k+1)).const_mul _) ((hint k).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,ih] at h
    simp [F] at h
    simp only [moment,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one]
    apply (eq_div_iff (by positivity)).mpr
    dsimp [A,B] at h
    linarith

open Finset

noncomputable def nodeEval (R : List Node) (f : ℝ → ℝ) : ℝ :=
  (R.map fun x => ((x.2:ℝ)/denominator)*f ((x.1:ℝ)/denominator)).sum
def powerPoly (c : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, c j*(1-x)^j

private lemma node_eval_mono {R : List Node} {f g : ℝ → ℝ}
    (h : ∀ u ∈ R, f ((u.1:ℝ)/denominator) ≤ g ((u.1:ℝ)/denominator)) :
    nodeEval R f ≤ nodeEval R g := by
  induction R with
  | nil => rfl
  | cons a tail ih =>
    simp only [nodeEval,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)) (by positivity))
      (ih (fun u hu => h u (by simp [hu])))

private lemma node_power (d j : ℕ) :
    nodeEval (rows d) (fun x => (1-x)^j) = (ruleMoment d j:ℝ) := by
  unfold nodeEval ruleMoment
  induction rows d with
  | nil => simp
  | cons a l ih => simp [nodeMoment,ih]

private lemma distrib_rule (d : ℕ) (c : ℕ → ℝ) (m : ℕ) :
    nodeEval (rows d) (powerPoly c m) = ∑ j ∈ range m, c j*(ruleMoment d j:ℝ) := by
  have hu (R : List Node) : nodeEval R (powerPoly c m) =
      ∑ j ∈ range m, c j*nodeEval R (fun x => (1-x)^j) := by
    induction R with
    | nil => simp [nodeEval]
    | cons a l ih =>
      change (a.2:ℝ)/denominator*powerPoly c m ((a.1:ℝ)/denominator) +
        nodeEval l (powerPoly c m) = _
      rw [ih]
      simp only [nodeEval,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,powerPoly,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
  simpa only [node_power] using hu (rows d)

theorem polynomial_upper (d m : ℕ) (hd : d ∈ exponents) (c : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ c j) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*powerPoly c m (y^2)) ≤ nodeEval (rows d) (powerPoly c m) := by
  have he (y : ℝ) : 2*y^(d+1)*powerPoly c m (y^2) =
      ∑ j ∈ range m, c j*density d j y := by
    rw [powerPoly,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold density
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    apply Continuous.intervalIntegrable; unfold density; fun_prop),distrib_rule]
  apply Finset.sum_le_sum
  intro j _
  rw [intervalIntegral.integral_const_mul,moment_integral]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast moment_bound d j hd) (hc j)

/-- An exact cubature upper rule for uniform limits from below of
nonnegative linear combinations of the powers of 1-x. -/
theorem upper_of_approximants (d : ℕ) (hd : d ∈ exponents) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Icc 0 1))
    (approx : ∀ ε : ℝ, 0 < ε → ∃ m c, (∀ j, 0 ≤ c j) ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
      powerPoly c m x ≤ f x ∧ f x ≤ powerPoly c m x+ε) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*f (y^2)) ≤ nodeEval (rows d) f := by
  have h := List.all_eq_true.mp valid_rules d hd
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hnode (u : Node) (hu : u ∈ rows d) : (u.1:ℝ)/denominator ∈ Set.Icc (0:ℝ) 1 := by
    have ha : u.1 ≤ denominator := of_decide_eq_true (List.all_eq_true.mp h.1.1.2 u hu)
    exact ⟨by positivity,(div_le_one (by norm_num [denominator])).mpr (by exact_mod_cast ha)⟩
  have hy (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) : y^2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,by nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (add_nonneg hy.1 zero_le_one)]⟩
  have hi : IntervalIntegrable (fun y : ℝ => 2*y^(d+1)*f (y^2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (by fun_prop : ContinuousOn (fun y : ℝ => 2*y^(d+1)) _).mul (hc.comp (by fun_prop) hy)
  by_contra! ht
  set ε := ((∫ y in (0:ℝ)..1, 2*y^(d+1)*f (y^2))-nodeEval (rows d) f)/4 with hε
  obtain ⟨m,c,hn,ha⟩ := approx ε (by rw [hε]; linarith)
  have hpoly := polynomial_upper d m hd c hn
  have hr := node_eval_mono (fun u hu => (ha _ (hnode u hu)).1)
  have hp : IntervalIntegrable (fun y : ℝ => 2*y^(d+1)*powerPoly c m (y^2)) volume 0 1 := by
    apply Continuous.intervalIntegrable; unfold powerPoly; fun_prop
  have hdif : (∫ y in (0:ℝ)..1, 2*y^(d+1)*f (y^2)) ≤
      ∫ y in (0:ℝ)..1, (2*y^(d+1)*powerPoly c m (y^2)+2*ε) := by
    apply intervalIntegral.integral_mono_on zero_le_one hi (hp.add (intervalIntegrable_const))
    intro y hyy
    have hh := (ha _ (hy y hyy)).2
    have hpow := pow_le_one₀ hyy.1 hyy.2 (n:=d+1)
    have hpos : 0 ≤ ε := by rw [hε]; linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (pow_nonneg hyy.1 (d+1)),
      mul_nonneg (sub_nonneg.mpr hpow) hpos]
  rw [intervalIntegral.integral_add hp intervalIntegrable_const,intervalIntegral.integral_const] at hdif
  simp only [sub_zero,one_smul] at hdif
  linarith

open Polynomial Filter
open scoped Topology

private def PolyPos (p : ℝ[X]) := ∀ k, 0 ≤ p.coeff k
private structure PositiveApprox (f : ℝ → ℝ) : Prop where
  bounded : ∃ K : ℝ, 0<K ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ K
  approach (ε : ℝ) (hε : 0<ε) : ∃ p : ℝ[X], PolyPos p ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
    0 ≤ p.eval (1-x) ∧ p.eval (1-x) ≤ f x ∧ f x ≤ p.eval (1-x)+ε

private lemma approx_one : PositiveApprox (fun _ => 1) := by
  refine ⟨⟨1,zero_lt_one,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩,?_⟩
  intro ε hε
  exact ⟨1,fun k => by rw [coeff_one]; split <;> norm_num,fun x hx => by simp [hε.le]⟩

private lemma approx_mul {f g : ℝ → ℝ} (hf : PositiveApprox f) (hg : PositiveApprox g) :
    PositiveApprox (fun x => f x*g x) := by
  obtain ⟨K,hK,hfK⟩ := hf.bounded
  obtain ⟨L,hL,hgL⟩ := hg.bounded
  refine ⟨⟨K*L,mul_pos hK hL,fun x hx => ⟨mul_nonneg (hfK x hx).1 (hgL x hx).1,
    mul_le_mul (hfK x hx).2 (hgL x hx).2 (hgL x hx).1 hK.le⟩⟩,?_⟩
  intro ε he
  let η := ε/(K+L)
  have hη : 0<η := div_pos he (by positivity)
  have hid : η*(K+L)=ε := by dsimp [η]; field_simp
  obtain ⟨p,hp,ha⟩ := hf.approach η hη
  obtain ⟨q,hq,hb⟩ := hg.approach η hη
  refine ⟨p*q,fun k => ?_,?_⟩
  · rw [coeff_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp _) (hq _))
  · intro x hx
    obtain ⟨pp,pa,pb⟩ := ha x hx
    obtain ⟨qp,qa,qb⟩ := hb x hx
    rw [eval_mul]
    refine ⟨mul_nonneg pp qp,mul_le_mul pa qa qp (hfK x hx).1,?_⟩
    have l := mul_le_mul (sub_le_iff_le_add'.mpr pb) (hgL x hx).2 (hgL x hx).1 hη.le
    have r := mul_le_mul (sub_le_iff_le_add'.mpr qb) (pa.trans (hfK x hx).2) pp hη.le
    nlinarith only [l,r,hid]

private lemma approx_reciprocal (a b : ℝ) (ha : 0<a) (hb : 0≤b) :
    PositiveApprox (fun x => 1/(a+b*x)) := by
  have hK (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      0 < a+b*x ∧ 1/(a+b*x) ≤ 1/a :=
    ⟨by positivity [hx.1],one_div_le_one_div_of_le ha (le_add_of_nonneg_right (mul_nonneg hb hx.1))⟩
  refine ⟨⟨1/a,by positivity,fun x hx => ⟨(one_div_pos.mpr (hK x hx).1).le,(hK x hx).2⟩⟩,?_⟩
  intro ε he
  let t := b/(a+b)
  have ht : 0≤t := div_nonneg hb (by positivity)
  have ht' : t<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one ht ht'
  obtain ⟨m,hm⟩ := (hlim.eventually_lt_const (mul_pos he ha)).exists
  let p : ℝ[X] := ∑ j ∈ range m, monomial j (t^j/(a+b))
  refine ⟨p,?_,?_⟩
  · intro k
    simp only [p,finsetSum_coeff,coeff_monomial]
    apply Finset.sum_nonneg
    intro i _
    split <;> positivity
  · intro x hx
    let y := t*(1-x)
    have hy : 0≤y := mul_nonneg ht (sub_nonneg.mpr hx.2)
    have hyt : y ≤ t := by dsimp [y]; nlinarith only [mul_nonneg ht hx.1]
    have hyl : y<1 := hyt.trans_lt ht'
    have hp : p.eval (1-x)=(∑ j ∈ range m, y^j)/(a+b) := by
      simp only [p,eval_finsetSum,eval_monomial,Finset.sum_div,y,mul_pow]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have htId : t*(a+b)=b := by dsimp [t]; field_simp
    have hyId : (1-y)*(a+b)=a+b*x := by dsimp [y]; linear_combination (x-1)*htId
    have hdiff : 1/(a+b*x)-p.eval (1-x)=y^m/(a+b*x) := by
      rw [hp,geom_sum_eq (ne_of_lt hyl)]
      field_simp [(hK x hx).1.ne',sub_ne_zero.mpr (ne_of_lt hyl),show a+b≠0 by positivity]
      nlinarith only [hyId,congrArg (fun z => z*y^m) hyId]
    have hxa := (hK x hx).1
    have h0 : 0 ≤ p.eval (1-x) := by rw [hp]; positivity
    refine ⟨h0,sub_nonneg.mp (hdiff.symm ▸ div_nonneg (pow_nonneg hy m) hxa.le),?_⟩
    have hm' : y^m/(a+b*x) ≤ ε := (div_le_iff₀ hxa).mpr (by
      have hyy := pow_le_pow_left₀ hy hyt m
      nlinarith only [hyy,hm,mul_nonneg he.le (mul_nonneg hb hx.1)])
    linarith

/-- Products of positive reciprocal affine factors admit the exact upper
rule. Repeated factors implement arbitrary positive integral powers. -/
theorem upper_reciprocal_factors (d : ℕ) (hd : d ∈ exponents) (L : List (ℝ×ℝ))
    (hL : ∀ v ∈ L, 0 < v.1 ∧ 0 ≤ v.2) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*(L.map fun v => 1/(v.1+v.2*y^2)).prod) ≤
      nodeEval (rows d) (fun x => (L.map fun v => 1/(v.1+v.2*x)).prod) := by
  have h (l : List (ℝ×ℝ)) (hl : ∀ v ∈ l, 0 < v.1 ∧ 0 ≤ v.2) :
      PositiveApprox (fun x => (l.map fun v => 1/(v.1+v.2*x)).prod) ∧
      ContinuousOn (fun x => (l.map fun v => 1/(v.1+v.2*x)).prod) (Set.Icc 0 1) := by
    induction l with
    | nil => exact ⟨approx_one,continuousOn_const⟩
    | cons a l ih =>
      have ha := hl a (by simp)
      obtain ⟨hn,hc⟩ := ih (fun v hv => hl v (by simp [hv]))
      refine ⟨approx_mul (approx_reciprocal _ _ ha.1 ha.2) hn,?_⟩
      apply ContinuousOn.mul _ hc
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      exact (add_pos_of_pos_of_nonneg ha.1 (mul_nonneg ha.2 hx.1)).ne'
  obtain ⟨h₁,h₂⟩ := h L hL
  apply upper_of_approximants d hd _ h₂
  intro ε hε
  obtain ⟨p,hp,hh⟩ := h₁.approach ε hε
  refine ⟨p.natDegree+1,p.coeff,hp,fun x hx => ?_⟩
  simpa only [powerPoly,←eval_eq_sum_range] using (hh x hx).2

#print axioms moment_integral
#print axioms upper_reciprocal_factors

open Matrix
open scoped Matrix ComplexOrder

/-- A positive semidefinite matrix pencil with a positive definite sum
has no nonreal determinant zero. This handles all individual variable
sections of the weighted spanning-tree determinant. -/
theorem pencil_zeros {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A+B).PosDef)
    (z : ℂ) (hz : (A+z • B).det=0) : z.im=0 ∧ z.re≤0 := by
  obtain ⟨v,hv,he⟩ := (Matrix.exists_mulVec_eq_zero_iff (M:=A+z • B)).mpr hz
  let a := star v ⬝ᵥ (A *ᵥ v)
  let b := star v ⬝ᵥ (B *ᵥ v)
  have ha : 0 ≤ a := hA.dotProduct_mulVec_nonneg v
  have hb : 0 ≤ b := hB.dotProduct_mulVec_nonneg v
  have hab : 0 < a+b := by
    have h := hAB.dotProduct_mulVec_pos hv
    rwa [Matrix.add_mulVec,dotProduct_add] at h
  have eqn : a+z*b=0 := by
    have hh := congrArg (fun x => star v ⬝ᵥ x) he
    simpa [Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,a,b] using hh
  obtain ⟨har,hai⟩ := Complex.nonneg_iff.mp ha
  obtain ⟨hbr,hbi⟩ := Complex.nonneg_iff.mp hb
  have hr := congrArg Complex.re eqn
  have hi := congrArg Complex.im eqn
  have hsum := (Complex.pos_iff.mp hab).1
  simp only [Complex.add_re,Complex.mul_re,Complex.zero_re,←hbi,mul_zero,sub_zero] at hr hsum
  simp only [Complex.add_im,Complex.mul_im,Complex.zero_im,←hai,←hbi,mul_zero,zero_add] at hi
  have hb' : 0 < b.re := by by_contra! h; have : b.re=0 := le_antisymm h hbr; rw [this] at hr hsum; linarith
  refine ⟨(mul_eq_zero.mp hi).resolve_right hb'.ne',?_⟩
  by_contra! h
  linarith only [hr,har,mul_pos h hb']

private lemma split_negative_roots (p : ℝ[X]) (h0 : 0 < p.eval 0)
    (hh : ∀ z : ℂ, aeval z p=0 → z.im=0 ∧ z.re < 0) :
    ∃ l : List (ℝ×ℝ), (∀ v ∈ l, 0<v.1 ∧ 0≤v.2) ∧
      ∀ x : ℝ, p.eval x = (l.map fun v => v.1+v.2*x).prod := by
  generalize hd : p.natDegree=n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : n=0
    · have he := Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hz)
      rw [he,eval_C] at h0
      refine ⟨[(p.coeff 0,0)],by simpa using h0,fun x => ?_⟩
      rw [he,eval_C]
      simp
    have hp : p≠0 := by intro h; simp [h] at h0
    obtain ⟨z,hz'⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (by
      rw [degree_eq_natDegree hp]; exact_mod_cast (show p.natDegree≠0 by omega))
    obtain ⟨hi,hr⟩ := hh z hz'
    have he : (z.re:ℂ)=z := by apply Complex.ext <;> simp [hi]
    have hroot : p.IsRoot z.re := by
      have h : aeval (z.re:ℂ) p=0 := by rwa [he]
      change p.eval₂ Complex.ofRealHom (Complex.ofRealHom z.re)=0 at h
      rw [eval₂_at_apply] at h
      exact Complex.ofReal_eq_zero.mp h
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hroot
    have hqz : q≠0 := by intro h; simp [hq,h] at hp
    have deg := natDegree_mul (X_sub_C_ne_zero z.re) hqz
    rw [←hq,natDegree_X_sub_C,hd] at deg
    have hq0 : 0<q.eval 0 := by
      rw [hq,eval_mul,eval_sub,eval_X,eval_C,zero_sub] at h0
      exact pos_of_mul_pos_right h0 (by linarith)
    obtain ⟨l,hl,hval⟩ := ih q.natDegree (by omega) q hq0
      (fun y hy => hh y (by rw [hq,map_mul,hy,mul_zero])) rfl
    refine ⟨(-z.re,1)::l,?_,fun x => ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact ⟨by dsimp; linarith,zero_le_one⟩
      · exact hl v h
    · rw [hq,eval_mul,eval_sub,eval_X,eval_C,hval]
      simp only [List.map_cons,List.prod_cons,one_mul]; ring

theorem upper_negative_root_polynomial {d : ℕ} (hd : d ∈ exponents)
    (p : ℝ[X]) (h0 : 0 < p.eval 0) (hroots : ∀ z : ℂ, aeval z p=0 → z.im=0 ∧ z.re<0) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*(1/p.eval (y^2))) ≤
      nodeEval (rows d) (fun x => 1/p.eval x) := by
  obtain ⟨l,hl,hval⟩ := split_negative_roots p h0 hroots
  have hh (x : ℝ) : 1/p.eval x=(l.map fun v => 1/(v.1+v.2*x)).prod := by
    rw [hval]
    clear hval hl
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.prod_cons,one_div,_root_.mul_inv_rev] at ih ⊢; rw [ih,mul_comm]
  simpa only [hh] using upper_reciprocal_factors d hd l hl

/-- The finite weighted rule dominates a reciprocal polynomial of the
type arising after removal of the monomial at zero in a matrix pencil. -/
theorem upper_pencil_polynomial {m d r : ℕ} (hd : d ∈ exponents)
    (p : ℝ[X]) (h0 : 0 < p.eval 0)
    (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A+B).PosDef)
    (hpencil : ∀ z : ℂ, z^r*aeval z p=(A+z • B).det) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*(1/p.eval (y^2))) ≤
      nodeEval (rows d) (fun x => 1/p.eval x) := by
  apply upper_negative_root_polynomial hd p h0
  intro z hz
  obtain ⟨hi,hr⟩ := pencil_zeros A B hA hB hAB z (by rw [←hpencil,hz,mul_zero])
  refine ⟨hi,lt_of_le_of_ne hr ?_⟩
  intro h
  have he : z=0 := Complex.ext (by simpa) (by simpa)
  subst z
  have hz' : p.eval₂ Complex.ofRealHom (Complex.ofRealHom 0)=0 := hz
  rw [eval₂_at_apply] at hz'
  exact h0.ne' (Complex.ofReal_eq_zero.mp hz')

#print axioms upper_pencil_polynomial

def unit : ℕ := 2^65
def positiveCeiling (a b : ℕ) := (a+(b-1))/b
def tensor (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (d : ℕ) : ℕ :=
  (((rows 5).map fun (x,u) => (((rows 6).map fun (y,v) =>
    (((rows d).map fun (z,w) => (((rows 4).map fun (t,g) =>
      let h := f x y z t
      let B := denominator
      let e := ((((B+x)*B+x*y)*B+x*y*z)*B+x*y*z*t)*B
      let e' := x*y*z*t
      let n := u*v*w*g*unit*B^28
      (((rows 1).map fun (s,b) =>
        positiveCeiling (n*b) ((h.1*B+h.2*s)^2*(e+e'*s)^3))).sum
      )).sum)).sum)).sum)).sum

def s0 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*y*((z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*t)))))+(y*y*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v0 : tensor s0 3 = 338296642579484 := by decide +kernel

def s1 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*t)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)+(t*t)))))+(y*y*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v1 : tensor s1 3 = 330612373899133 := by decide +kernel

def s2 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*y*((z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*y*((z*denominator*denominator*((t*t)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v2 : tensor s2 3 = 337268490317085 := by decide +kernel

def s3 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*t)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*y*((z*denominator*denominator*((t*denominator)+(t*t)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v3 : tensor s3 3 = 326484845398193 := by decide +kernel

def s4 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)+(t*t)))))+(y*y*((z*denominator*denominator*((t*t)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v4 : tensor s4 3 = 327273361777458 := by decide +kernel

def s5 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*t)))))+(y*y*((z*denominator*denominator*((t*denominator)+(t*t)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v5 : tensor s5 3 = 324172932232145 := by decide +kernel

def s6 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v6 : tensor s6 7 = 269514443803470 := by decide +kernel

def s7 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v7 : tensor s7 7 = 260953930531887 := by decide +kernel

def s8 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v8 : tensor s8 7 = 255799943382828 := by decide +kernel

def s9 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v9 : tensor s9 7 = 238258266365285 := by decide +kernel

def s10 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v10 : tensor s10 7 = 238689900962216 := by decide +kernel

def s11 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v11 : tensor s11 7 = 229585564316721 := by decide +kernel

def s12 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v12 : tensor s12 7 = 266070441456809 := by decide +kernel

def s13 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v13 : tensor s13 7 = 251923767772495 := by decide +kernel

def s14 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))+(y*y*((z*z*denominator*((t*denominator)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v14 : tensor s14 7 = 253294101919355 := by decide +kernel

def s15 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v15 : tensor s15 7 = 232964830697532 := by decide +kernel

def s16 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v16 : tensor s16 7 = 220873432825302 := by decide +kernel

def s17 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v17 : tensor s17 7 = 214451299640643 := by decide +kernel

def s18 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v18 : tensor s18 7 = 253477493813966 := by decide +kernel

def s19 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v19 : tensor s19 7 = 247882690743712 := by decide +kernel

def s20 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v20 : tensor s20 7 = 234246981366261 := by decide +kernel

def s21 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v21 : tensor s21 7 = 220764177009706 := by decide +kernel

def s22 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v22 : tensor s22 7 = 218910875895377 := by decide +kernel

def s23 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v23 : tensor s23 7 = 210892800320801 := by decide +kernel

def s24 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v24 : tensor s24 7 = 224603823378805 := by decide +kernel

def s25 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v25 : tensor s25 7 = 221791746837371 := by decide +kernel

def s26 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v26 : tensor s26 7 = 217952343506044 := by decide +kernel

def s27 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v27 : tensor s27 7 = 213549847823612 := by decide +kernel

def s28 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v28 : tensor s28 7 = 206105950156803 := by decide +kernel

def s29 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v29 : tensor s29 7 = 204502849685694 := by decide +kernel

/-- Sum of the upper-directed rational tensor evaluations for the 30 labeled sectors. -/
def tensorTotal : ℕ := tensor s0 3+tensor s1 3+tensor s2 3+tensor s3 3+tensor s4 3+tensor s5 3+tensor s6 7+tensor s7 7+tensor s8 7+tensor s9 7+tensor s10 7+tensor s11 7+tensor s12 7+tensor s13 7+tensor s14 7+tensor s15 7+tensor s16 7+tensor s17 7+tensor s18 7+tensor s19 7+tensor s20 7+tensor s21 7+tensor s22 7+tensor s23 7+tensor s24 7+tensor s25 7+tensor s26 7+tensor s27 7+tensor s28 7+tensor s29 7
private theorem add_checked (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 : ℕ)
    (h0 : a0 = 338296642579484)
    (h1 : a1 = 330612373899133)
    (h2 : a2 = 337268490317085)
    (h3 : a3 = 326484845398193)
    (h4 : a4 = 327273361777458)
    (h5 : a5 = 324172932232145)
    (h6 : a6 = 269514443803470)
    (h7 : a7 = 260953930531887)
    (h8 : a8 = 255799943382828)
    (h9 : a9 = 238258266365285)
    (h10 : a10 = 238689900962216)
    (h11 : a11 = 229585564316721)
    (h12 : a12 = 266070441456809)
    (h13 : a13 = 251923767772495)
    (h14 : a14 = 253294101919355)
    (h15 : a15 = 232964830697532)
    (h16 : a16 = 220873432825302)
    (h17 : a17 = 214451299640643)
    (h18 : a18 = 253477493813966)
    (h19 : a19 = 247882690743712)
    (h20 : a20 = 234246981366261)
    (h21 : a21 = 220764177009706)
    (h22 : a22 = 218910875895377)
    (h23 : a23 = 210892800320801)
    (h24 : a24 = 224603823378805)
    (h25 : a25 = 221791746837371)
    (h26 : a26 = 217952343506044)
    (h27 : a27 = 213549847823612)
    (h28 : a28 = 206105950156803)
    (h29 : a29 = 204502849685694) :
    a0+a1+a2+a3+a4+a5+a6+a7+a8+a9+a10+a11+a12+a13+a14+a15+a16+a17+a18+a19+a20+a21+a22+a23+a24+a25+a26+a27+a28+a29 = 7591170150416193 := by omega
set_option maxHeartbeats 20000000 in
theorem tensorTotal_exact : tensorTotal = 7591170150416193 :=
  add_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29

/-- Packed cubature value, including the 24 orders in each sector and the
normalization 8/π. Every summand was rounded upwards at scale 2^65. -/
noncomputable def cubatureUpper : ℝ := 8*24*tensorTotal/(Real.pi*unit)
theorem certified_upper_below_prediction : cubatureUpper < 2880/(229024:ℝ) := by
  unfold cubatureUpper
  rw [tensorTotal_exact]
  apply (div_lt_div_iff₀ (mul_pos Real.pi_pos (by norm_num [unit])) (by norm_num)).mpr
  have hp := Real.pi_gt_d6
  norm_num [unit] at *
  linarith

#print axioms tensorTotal_exact
#print axioms certified_upper_below_prediction
/-- The same tensor product before upward rounding, scaled by `unit`.
The first four coordinates use homogeneous degrees 1,2,3,2. In the last
coordinate the two tree numerators are the constant and linear terms.
The tree denominator is 2^(48·9) and the denominator of the six-term
edge sum is 2^(48·5). The product of five node weights accounts for
the remaining five powers in the factor 2^(48·28). -/
noncomputable def exactScaled (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (d : ℕ) : ℝ :=
  (((rows 5).map fun (x,u) => (((rows 6).map fun (y,v) =>
    (((rows d).map fun (z,w) => (((rows 4).map fun (t,g) =>
      let h := f x y z t
      let B := denominator
      let e := ((((B+x)*B+x*y)*B+x*y*z)*B+x*y*z*t)*B
      let e' := x*y*z*t
      let n := u*v*w*g*unit*B^28
      (((rows 1).map fun (s,b) =>
        ((n*b:ℕ):ℝ) / (((h.1*B+h.2*s)^2*(e+e'*s)^3:ℕ):ℝ))).sum
      )).sum)).sum)).sum)).sum

private theorem bound_up (n b : ℕ) : (n:ℝ)/b ≤ (positiveCeiling n b : ℝ) := by
  by_cases hh : b = 0
  · simp [hh,positiveCeiling]
  have hb : 0 < b := by omega
  apply (div_le_iff₀ (by exact_mod_cast hb : 0<(b:ℝ))).mpr
  have hd := Nat.div_add_mod (n+(b-1)) b
  have hm := Nat.mod_lt (n+(b-1)) hb
  have hx : n ≤ positiveCeiling n b * b := by
    dsimp [positiveCeiling]; rw [Nat.mul_comm]; omega
  exact_mod_cast hx

private lemma list_cast_sum {α : Type*} (ls : List α) {a : α → ℝ} {b : α → ℕ}
    (h : ∀ v ∈ ls, a v ≤ (b v : ℝ)) : (ls.map a).sum ≤ ((ls.map b).sum:ℕ) := by
  induction ls with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add (h v (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem directed_rounding (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (d : ℕ) :
    exactScaled f d ≤ (tensor f d : ℝ) := by
  unfold exactScaled tensor
  apply list_cast_sum
  rintro ⟨x,u⟩ _
  apply list_cast_sum
  rintro ⟨y,v⟩ _
  apply list_cast_sum
  rintro ⟨z,w⟩ _
  apply list_cast_sum
  rintro ⟨t,g⟩ _
  apply list_cast_sum
  rintro ⟨s,b⟩ _
  exact bound_up _ _

private def allRules : List ((ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) × ℕ) := [
    (s0, 3),
    (s1, 3),
    (s2, 3),
    (s3, 3),
    (s4, 3),
    (s5, 3),
    (s6, 7),
    (s7, 7),
    (s8, 7),
    (s9, 7),
    (s10, 7),
    (s11, 7),
    (s12, 7),
    (s13, 7),
    (s14, 7),
    (s15, 7),
    (s16, 7),
    (s17, 7),
    (s18, 7),
    (s19, 7),
    (s20, 7),
    (s21, 7),
    (s22, 7),
    (s23, 7),
    (s24, 7),
    (s25, 7),
    (s26, 7),
    (s27, 7),
    (s28, 7),
    (s29, 7)]

/-- The actual rational cubature value, with all divisions exact in ℝ
and with the multiplicities and the 8/π normalization restored. -/
noncomputable def exactCubature : ℝ :=
  8*24*((allRules.map fun p => exactScaled p.1 p.2).sum)/(Real.pi*unit)

private theorem normalize_le {a b : ℝ} (h : a ≤ b) :
    8*24*a/(Real.pi*unit) ≤ 8*24*b/(Real.pi*unit) :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
    (mul_nonneg Real.pi_pos.le (by exact_mod_cast Nat.zero_le unit))

attribute [local irreducible] tensor exactScaled in
set_option maxHeartbeats 6000000 in
theorem exact_cubature_below_prediction :
    exactCubature < 2880/(229024:ℝ) := by
  have h := list_cast_sum allRules (a:=fun p => exactScaled p.1 p.2)
    (b:=fun p => tensor p.1 p.2) (fun p _ => directed_rounding p.1 p.2)
  have hs : (allRules.map fun p => tensor p.1 p.2).sum = tensorTotal := by
    simp only [allRules,tensorTotal,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,Nat.add_assoc]
  rw [hs] at h
  exact lt_of_le_of_lt (normalize_le h) certified_upper_below_prediction

#print axioms directed_rounding
#print axioms exact_cubature_below_prediction
end TetrahedronQuadrature

/-!
# Exact sector multiplicities in the tetrahedral spanning-tree integral

Hrishikesh Huilgolkar. The edge order is 01, 02, 03, 12, 13, 23.
The first Symanzik polynomial is the sum of the complements of spanning
trees. A three-edge complement is a spanning tree exactly when the
excluded triple is not the three edges incident to one vertex. The
matrix below is the reduced Laplacian after identifying the planar
dual by mapping every edge to the opposite edge.
-/
namespace TetrahedronSectors
open Matrix
def triples : List (ℕ×ℕ×ℕ) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),(1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]
def starMasks : List ℕ := [7, 25, 42, 52]
def starAt (o : List ℕ) (t : ℕ×ℕ×ℕ) : Bool :=
  starMasks.contains (2^o.getD t.1 0+2^o.getD t.2.1 0+2^o.getD t.2.2 0)
def signature (o : List ℕ) : ℕ :=
  ((triples.zipIdx).map fun (t,i) => if starAt o t then 2^i else 0).sum
def representatives : List (ℕ × List ℕ) := [
  (278657, [0, 1, 2, 3, 4, 5]),
  (270593, [0, 1, 2, 3, 5, 4]),
  (163969, [0, 1, 2, 4, 3, 5]),
  (98561, [0, 1, 2, 4, 5, 3]),
  (139777, [0, 1, 2, 5, 3, 4]),
  (82433, [0, 1, 2, 5, 4, 3]),
  (528418, [0, 1, 3, 2, 4, 5]),
  (526402, [0, 1, 3, 2, 5, 4]),
  (528404, [0, 1, 3, 4, 2, 5]),
  (526360, [0, 1, 3, 4, 5, 2]),
  (525380, [0, 1, 3, 5, 2, 4]),
  (525352, [0, 1, 3, 5, 4, 2]),
  (163874, [0, 1, 4, 2, 3, 5]),
  (98370, [0, 1, 4, 2, 5, 3]),
  (278548, [0, 1, 4, 3, 2, 5]),
  (270360, [0, 1, 4, 3, 5, 2]),
  (81988, [0, 1, 4, 5, 2, 3]),
  (139304, [0, 1, 4, 5, 3, 2]),
  (133634, [0, 1, 5, 2, 3, 4]),
  (70146, [0, 1, 5, 2, 4, 3]),
  (263428, [0, 1, 5, 3, 2, 4]),
  (263304, [0, 1, 5, 3, 4, 2]),
  (69892, [0, 1, 5, 4, 2, 3]),
  (133256, [0, 1, 5, 4, 3, 2]),
  (18960, [0, 5, 1, 2, 3, 4]),
  (12816, [0, 5, 1, 2, 4, 3]),
  (34080, [0, 5, 1, 3, 2, 4]),
  (33984, [0, 5, 1, 3, 4, 2]),
  (12576, [0, 5, 1, 4, 2, 3]),
  (18624, [0, 5, 1, 4, 3, 2])]
def histogram (xs : List ℕ) (k : ℕ) := xs.count k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem all_six_edge_orders :
    let keys := representatives.map Prod.fst
    let orders := (List.range 6).permutations'
    let codes := orders.map signature
    orders.length=720 ∧ keys.length=30 ∧ keys.Nodup ∧
    (representatives.all fun kv => signature kv.2==kv.1)=true ∧
    (keys.all fun k => histogram codes k==24)=true ∧
    (codes.all fun k => keys.contains k)=true := by decide +kernel

def treeSum {K : Type*} [CommRing K] (a b c d e f : K) : K := a*b*d+a*b*e+a*b*f+a*c*d+a*c*e+a*c*f+a*d*f+a*e*f+b*c*d+b*c*e+b*c*f+b*d*e+b*e*f+c*d*e+c*d*f+d*e*f
def laplacian {K : Type*} [CommRing K] (a b c d e f : K) : Matrix (Fin 3) (Fin 3) K :=
  !![b+c+f, -c, -b; -c, a+c+e, -a; -b, -a, a+b+d]

theorem det_laplacian {K : Type*} [CommRing K] (a b c d e f : K) :
    (laplacian a b c d e f).det=treeSum a b c d e f := by
  simp [laplacian,treeSum,Matrix.det_fin_three]
  ring

def byOrder {K : Type*} [CommRing K] (o : List ℕ) (values : ℕ → K) : K :=
  ((triples.filter fun t => !starAt o t).map
    fun t => values t.1 * values t.2.1 * values t.2.2).sum

theorem identity_order {K : Type*} [CommRing K] (a b c d e f : K) :
    byOrder [0,1,2,3,4,5] (fun i => [a,b,c,d,e,f].getD i 0) = treeSum a b c d e f := by
  simp [byOrder,triples,starAt,starMasks,treeSum,List.getD]
  ring
#print axioms all_six_edge_orders
#print axioms det_laplacian

abbrev Triple := ℕ×ℕ×ℕ
def terms (o : List ℕ) := triples.filter (fun t => !starAt o t)
def expAt (t : Triple) (j : ℕ) :=
  (if j ≤ t.1 then 1 else 0)+(if j ≤ t.2.1 then 1 else 0)+(if j ≤ t.2.2 then 1 else 0)
def minimum (o : List ℕ) (j : ℕ) := ((terms o).map (fun t => expAt t j)).foldr min 3
private lemma foldmin_le {l : List ℕ} {u : ℕ} (hu : u∈l) : l.foldr min 3 ≤ u := by
  induction l with
  | nil => simp at hu
  | cons a l ih =>
    rcases List.mem_cons.mp hu with rfl|hh
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hh)

variable {K : Type*} [CommSemiring K]
def factorMin (o : List ℕ) (x : Fin 5 → K) := ∏ j, x j ^ minimum o (j.val+1)
def fullMon (t : Triple) (x : Fin 5 → K) := ∏ j, x j ^ expAt t (j.val+1)
def reducedMon (o : List ℕ) (t : Triple) (x : Fin 5 → K) :=
  ∏ j, x j ^ (expAt t (j.val+1)-minimum o (j.val+1))
def reducedTree (o : List ℕ) (x : Fin 5 → K) := ((terms o).map fun t => reducedMon o t x).sum

theorem extract_minimum_powers (o : List ℕ) (x : Fin 5 → K) :
    ((terms o).map fun t => fullMon t x).sum = factorMin o x * reducedTree o x := by
  have key (t : Triple) (ht : t∈terms o) : fullMon t x=factorMin o x*reducedMon o t x := by
    rw [fullMon,factorMin,reducedMon,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hm : minimum o (j.val+1) ≤ expAt t (j.val+1) :=
      foldmin_le (List.mem_map.mpr ⟨t,ht,rfl⟩)
    rw [←pow_add,Nat.add_sub_of_le hm]
  unfold reducedTree
  let M := factorMin o x
  have aux (l : List Triple) (hl : ∀ t∈l, t∈terms o) :
      (l.map fun t => fullMon t x).sum=M*(l.map fun t => reducedMon o t x).sum := by
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons,List.sum_cons,mul_add]
      rw [key t (hl t (by simp)),ih (fun v hv => hl v (by simp [hv]))]
  exact aux _ (fun _ ht => ht)

private def constantPresent (o : List ℕ) : Bool :=
  (terms o).any fun t => (List.range 5).all fun j => expAt t (j+1)==minimum o (j+1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem has_constants :
    (representatives.all fun r => constantPresent r.2)=true := by decide +kernel

theorem reducedTree_ge_one {o : List ℕ} {code : ℕ} (ho : (code,o)∈representatives)
    (x : Fin 5 → ℝ) (hx : ∀ j, 0 ≤ x j) : 1 ≤ reducedTree o x := by
  have h := List.all_eq_true.mp has_constants (code,o) ho
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp h
  have hone : reducedMon o t x=1 := by
    unfold reducedMon
    apply Finset.prod_eq_one
    intro j _
    have hi := of_decide_eq_true (List.all_eq_true.mp he j.val (List.mem_range.mpr j.isLt))
    rw [hi,Nat.sub_self,pow_zero]
  have hn (v : Triple) : 0 ≤ reducedMon o v x := Finset.prod_nonneg (fun j _ => pow_nonneg (hx j) _)
  change 1 ≤ ((terms o).map fun v => reducedMon o v x).sum
  have aux (l : List Triple) (hm : t∈l) : 1 ≤ (l.map fun v => reducedMon o v x).sum := by
    induction l with
    | nil => simp at hm
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hm with rfl|hh
      · rw [hone]
        exact le_add_of_nonneg_right (List.sum_nonneg (fun v hv => by
          obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv; exact hn w))
      · exact (ih hh).trans (le_add_of_nonneg_left (hn _))
  exact aux _ ht

open scoped ComplexOrder
private noncomputable def atom (v : Fin 3 → ℂ) := vecMulVec v (star v)
private noncomputable def off (a b c : ℝ) :=
  a • atom ![0,1,-1] + b • atom ![1,0,-1] + c • atom ![1,-1,0]
private theorem decomposition (a b c d e f : ℝ) :
    laplacian (a:ℂ) b c d e f =
      off a b c+diagonal ![(f:ℂ),(e:ℂ),(d:ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacian,off,atom,vecMulVec,diagonal,Complex.real_smul]

private theorem off_psd {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (off a b c).PosSemidef :=
  (((posSemidef_vecMulVec_self_star _).smul ha).add
    ((posSemidef_vecMulVec_self_star _).smul hb)).add ((posSemidef_vecMulVec_self_star _).smul hc)

theorem laplacian_psd {a b c d e f : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hd : 0≤d) (he : 0≤e) (hf : 0≤f) : (laplacian (a:ℂ) b c d e f).PosSemidef := by
  rw [decomposition]
  apply (off_psd ha hb hc).add
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> simpa

theorem laplacian_pd {a b c d e f : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hd : 0<d) (he : 0<e) (hf : 0<f) : (laplacian (a:ℂ) b c d e f).PosDef := by
  rw [decomposition]
  apply Matrix.PosDef.posSemidef_add (off_psd ha hb hc)
  apply PosDef.diagonal
  intro i
  fin_cases i <;> simpa

/-- Linearity of the reduced Laplacian in all edge weights. A slice in
one ordered sector variable multiplies a suffix of the weights by z. -/
theorem pencil_linearity (a b c d e f A B C D E F z : ℂ) :
    laplacian (a+z*A) (b+z*B) (c+z*C) (d+z*D) (e+z*E) (f+z*F) =
      laplacian a b c d e f + z • laplacian A B C D E F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [laplacian] <;> ring

#print axioms laplacian_pd
end TetrahedronSectors

namespace TetrahedronSectors
open Polynomial TetrahedronQuadrature
open scoped Matrix ComplexOrder

def sixTree (v : Fin 6 → ℂ) := treeSum (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
private def sixLap (v : Fin 6 → ℝ) := laplacian ((v 0):ℂ) (v 1) (v 2) (v 3) (v 4) (v 5)

/-- A coordinate slice of the K4 spanning-tree polynomial has only
nonpositive real roots when all edge weights are positive at x=1. -/
theorem tree_section_zeros (v w : Fin 6 → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∀ i, 0 < v i+w i) (z : ℂ)
    (hzero : sixTree (fun i => (v i:ℂ)+z*(w i:ℂ))=0) :
    z.im=0 ∧ z.re≤0 := by
  have ha : (sixLap v).PosSemidef := laplacian_psd (hv _) (hv _) (hv _) (hv _) (hv _) (hv _)
  have hb : (sixLap w).PosSemidef := laplacian_psd (hw _) (hw _) (hw _) (hw _) (hw _) (hw _)
  have he (t : ℂ) : (sixLap v+t • sixLap w).det=sixTree (fun i => (v i:ℂ)+t*(w i:ℂ)) := by
    unfold sixLap sixTree
    rw [←pencil_linearity,det_laplacian]
  have hab : (sixLap v+sixLap w).PosDef := by
    have hh := laplacian_pd (hpos 0).le (hpos 1).le (hpos 2).le (hpos 3) (hpos 4) (hpos 5)
    unfold sixLap
    have hl := pencil_linearity (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) 1
    simp only [one_mul,one_smul] at hl
    rw [←hl]
    simpa only [Complex.ofReal_add] using hh
  exact pencil_zeros _ _ ha hb hab z ((he z).trans hzero)

/-- Scalar cubature comparison for the actual kind of sector integrand.
Here `D` is the reduced spanning-tree polynomial and `a+b*x` is the
sum of the normalized edge lengths in that slice. The identity at
`hD` allows the extracted monomial and the other positive ratios. -/
theorem tree_section_integral_upper {d r : ℕ} (hd : d ∈ exponents)
    (D : ℝ[X]) (h0 : 0 < D.eval 0) (v w : Fin 6 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hpos : ∀ i, 0 < v i+w i)
    (constant : ℂ) (hD : ∀ z : ℂ, sixTree (fun i => (v i:ℂ)+z*(w i:ℂ))=
      constant*z^r*aeval z D) (a b : ℝ) (ha : 0<a) (hb : 0≤b) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*(1/(D.eval (y^2)^2*(a+b*y^2)^3))) ≤
      nodeEval (rows d) (fun x => 1/(D.eval x^2*(a+b*x)^3)) := by
  let E : ℝ[X] := C a+C b*X
  let p := D^2*E^3
  have hroot (z : ℂ) (hz : aeval z D=0) : z.im=0 ∧ z.re<0 := by
    obtain ⟨h₁,h₂⟩ := tree_section_zeros v w hv hw hpos z (by rw [hD,hz,mul_zero])
    refine ⟨h₁,lt_of_le_of_ne h₂ ?_⟩
    intro hh
    have he : z=0 := Complex.ext (by simpa) (by simpa)
    subst z
    have hh : D.eval₂ Complex.ofRealHom (Complex.ofRealHom 0)=0 := hz
    rw [eval₂_at_apply] at hh
    exact h0.ne' (Complex.ofReal_eq_zero.mp hh)
  have hroot' (z : ℂ) (hz : aeval z p=0) : z.im=0 ∧ z.re<0 := by
    simp only [p,map_mul,map_pow,mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0),pow_eq_zero_iff (by decide : 3≠0)] at hz
    rcases hz with h|h
    · exact hroot z h
    · change aeval z (C a+C b*X)=0 at h
      simp only [map_add,map_mul,aeval_C,aeval_X] at h
      change (a:ℂ)+(b:ℂ)*z=0 at h
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero,Complex.zero_re,Complex.zero_im] at hr hi
      have hb' : 0 < b := by by_contra! h; have : b=0 := le_antisymm h hb; rw [this] at hr; linarith
      refine ⟨(mul_eq_zero.mp hi).resolve_left hb'.ne',?_⟩
      by_contra! h
      linarith only [ha,hr,mul_nonneg hb h]
  have heval (x : ℝ) : p.eval x=D.eval x^2*(a+b*x)^3 := by simp [p,E]
  have h00 : 0 < p.eval 0 := by rw [heval]; simp; positivity
  simpa only [heval] using upper_negative_root_polynomial hd p h00 hroot'
#print axioms tree_section_integral_upper
end TetrahedronSectors
