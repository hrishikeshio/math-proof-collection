import TableauColoring

/-! Relabeling equal-length cycles, including singleton cycles. -/

namespace TableauColoring
namespace Names

variable {n k : ℕ}

def levels (d : Fin k → ℕ) := Finset.univ.image d
abbrev Level (d : Fin k → ℕ) := ↥(levels d)
def level (d : Fin k → ℕ) (c : Fin k) : Level d :=
  ⟨d c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
abbrev Fiber (d : Fin k → ℕ) (s : Level d) := {c : Fin k // level d c = s}
abbrev GroupOf (d : Fin k → ℕ) := (s : Level d) → Equiv.Perm (Fiber d s)

def name {d : Fin k → ℕ} (g : GroupOf d) (c : Fin k) : Fin k :=
  (g (level d c) ⟨c,rfl⟩).val

private theorem at_fiber {d : Fin k → ℕ} (g : GroupOf d) (s : Level d) (x : Fiber d s) :
    name g x.val = (g s x).val := by
  obtain ⟨c, rfl⟩ := x
  rfl

@[simp] theorem name_one {d : Fin k → ℕ} (c : Fin k) : name (1 : GroupOf d) c = c := rfl

theorem name_mul {d : Fin k → ℕ} (g h : GroupOf d) (c : Fin k) :
    name (g*h) c = name g (name h c) :=
  (at_fiber g (level d c) (h _ ⟨c,rfl⟩)).symm

def perm {d : Fin k → ℕ} (g : GroupOf d) : Equiv.Perm (Fin k) where
  toFun := name g
  invFun := name g⁻¹
  left_inv c := by rw [← name_mul, inv_mul_cancel, name_one]
  right_inv c := by rw [← name_mul, mul_inv_cancel, name_one]

theorem size_name {d : Fin k → ℕ} (g : GroupOf d) (c : Fin k) : d (name g c) = d c :=
  congrArg Subtype.val (g _ ⟨c,rfl⟩).property

def changeSite (p : Equiv.Perm (Fin k)) (x : Site n k) : Site n k := {x with color := p x.color}
def changeMark (p : Equiv.Perm (Fin k)) (x : Fin n × Fin k) := (x.1, p x.2)

private theorem renamed_arrows (p : Equiv.Perm (Fin k)) (c : Fin k) (t : Board (Site n k)) :
    arrows (p c) (project (changeSite p) t) = arrows c t := by
  unfold arrows
  rw [visits_map]
  simp only [visits, Function.comp_def, changeSite, p.injective.eq_iff, List.map_map]
  rfl

theorem rename_mem {d : Fin k → ℕ} {q : Board (Fin n)} {v : Board (Fin n × Fin k)}
    (g : GroupOf d) (hv : v ∈ colorings d q) :
    project (changeMark (perm g)) v ∈ colorings d q := by
  obtain ⟨t, ht, hval, rfl⟩ := mem_colorings.mp hv
  apply mem_colorings.mpr
  refine ⟨project (changeSite (perm g)) t, ?_, ?_, ?_⟩
  · simpa only [project, List.map_map, Function.comp_def, changeSite] using ht
  · refine ⟨?_, ?_⟩
    · simpa only [visible, project, List.map_map, Function.comp_def, changeSite] using hval.1
    · intro c
      obtain ⟨b, rfl⟩ := (perm g).surjective c
      rw [renamed_arrows]
      exact ⟨(hval.2 b).1.trans (size_name g b).symm, (hval.2 b).2⟩
  · simp only [project, List.map_map, Function.comp_def, changeSite, mark, changeMark]

abbrev Named (d : Fin k → ℕ) (q : Board (Fin n)) := ↥(colorings d q)

instance {d : Fin k → ℕ} {q : Board (Fin n)} : MulAction (GroupOf d) (Named d q) where
  smul g v := ⟨project (changeMark (perm g)) v.val, rename_mem g v.property⟩
  one_smul v := by
    apply Subtype.ext
    change project (changeMark (perm (1 : GroupOf d))) v.val = v.val
    have he : @changeMark n k (perm (1 : GroupOf d)) = id := by
      funext x
      cases x
      rfl
    simp [project, he]
  mul_smul g h v := by
    apply Subtype.ext
    change project (changeMark (perm (g * h))) v.val =
      project (changeMark (perm g)) (project (changeMark (perm h)) v.val)
    simp [project, changeMark, perm, List.map_map, Function.comp_def, name_mul]

theorem each_color_occurs {d : Fin k → ℕ} {q : Board (Fin n)} (pos : ∀ c, 0 < d c)
    (v : Named d q) (c : Fin k) : ∃ x ∈ v.val.flatten, x.2 = c := by
  obtain ⟨t, _, hval, hv⟩ := mem_colorings.mp v.property
  have hl := (hval.2 c).1
  have hne : visits Site.color c t ≠ [] := by
    intro h
    simp [arrows, h, (Nat.ne_of_gt (pos c)).symm] at hl
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨ht, hc⟩ := mem_visits.mp hz
  refine ⟨mark z, ?_, hc⟩
  rw [← hv]
  simpa only [project, ← List.map_flatten] using (List.mem_map.mpr ⟨z, ht, rfl⟩ :
    mark z ∈ t.flatten.map mark)

theorem free {d : Fin k → ℕ} {q : Board (Fin n)} (pos : ∀ c, 0 < d c)
    (g : GroupOf d) (v : Named d q) (hg : g • v = v) : g = 1 := by
  have hb : project (changeMark (perm g)) v.val = v.val := congrArg Subtype.val hg
  have hm : v.val.flatten.map (changeMark (perm g)) = v.val.flatten.map id := by
    rw [List.map_id]
    simpa only [List.map_flatten, project] using congrArg List.flatten hb
  funext s
  apply Equiv.ext
  intro x
  apply Subtype.ext
  obtain ⟨p,hp,hc⟩ := each_color_occurs pos v x.val
  have he := congrArg Prod.snd (List.map_inj_left.mp hm p hp)
  change name g p.2 = p.2 at he
  rw [hc, at_fiber g s x] at he
  exact he

/-- The alternative count where all colors of each equal size are identified. -/
abbrev Unnamed (d : Fin k → ℕ) (q : Board (Fin n)) :=
  MulAction.orbitRel.Quotient (GroupOf d) (Named d q)

private theorem card_of_free {G X : Type*} [Group G] [Finite G] [Finite X] [MulAction G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Nat.card X = Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  let : ∀ g : G, Fintype (MulAction.fixedBy X g) := fun _ => Fintype.ofFinite _
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  have hfix (g : G) :
      Fintype.card (MulAction.fixedBy X g) = if g = 1 then Fintype.card X else 0 := by
    split
    · rename_i hg
      subst g
      exact Fintype.card_congr
        { toFun := Subtype.val, invFun := fun x => ⟨x, one_smul _ _⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    · rename_i hg
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun x => hg (hfree _ x.val x.property)⟩
  have hsum := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hh : (∑ g : G, Fintype.card (MulAction.fixedBy X g)) = Fintype.card X := by
    rw [Finset.sum_eq_single (1 : G), hfix, if_pos rfl]
    · intro g _ hg
      rw [hfix, if_neg hg]
    · simp
  rw [hh] at hsum
  simpa only [Nat.card_eq_fintype_card] using hsum

theorem equal_part_factor (d : Fin k → ℕ) (q : Board (Fin n)) (pos : ∀ c, 0 < d c) :
    (colorings d q).card = Nat.card (Unnamed d q) *
      ∏ s : Level d, (Fintype.card (Fiber d s)).factorial := by
  have hs := card_of_free (free (q := q) pos)
  simpa only [Nat.card_eq_fintype_card (α := Named d q), Named, Fintype.card_coe,
    Nat.card_eq_fintype_card (α := GroupOf d), GroupOf, Fintype.card_pi, Fintype.card_perm] using hs

/-- Forget only the colors belonging to one size; every other color keeps its name. -/
def onlyAt (d : Fin k → ℕ) (s : Level d) : Subgroup (GroupOf d) where
  carrier := {g | ∀ i, i ≠ s → g i = 1}
  one_mem' _ _ := rfl
  mul_mem' h₁ h₂ i hi := by simp [Pi.mul_apply, h₁ i hi, h₂ i hi]
  inv_mem' hg i hi := by simp [Pi.inv_apply, hg i hi]

private def atEquiv (d : Fin k → ℕ) (s : Level d) :
    ↥(onlyAt d s) ≃ Equiv.Perm (Fiber d s) where
  toFun g := g.val s
  invFun p := ⟨Pi.mulSingle s p, fun i hi => Pi.mulSingle_eq_of_ne hi _⟩
  left_inv g := by
    apply Subtype.ext
    funext i
    by_cases hi : i = s
    · subst i
      simp
    · simp [Pi.mulSingle_eq_of_ne hi, g.property i hi]
  right_inv p := Pi.mulSingle_eq_same _ _

/-- Taking s = 1 proves the f! multiplier for unnamed fixed points and named
moving colors, including when some moving part sizes coincide. -/
theorem one_size_factor (d : Fin k → ℕ) (q : Board (Fin n)) (pos : ∀ c, 0 < d c)
    (s : Level d) :
    (colorings d q).card =
      Nat.card (MulAction.orbitRel.Quotient (onlyAt d s) (Named d q)) *
        (Fintype.card (Fiber d s)).factorial := by
  have hf (g : onlyAt d s) (v : Named d q) (h : g • v = v) : g = 1 :=
    Subtype.ext (free pos g.val v h)
  have hs := card_of_free hf
  rw [Nat.card_congr (atEquiv d s), Nat.card_eq_fintype_card (α := Equiv.Perm _),
    Fintype.card_perm] at hs
  simpa only [Nat.card_eq_fintype_card (α := Named d q), Named, Fintype.card_coe] using hs

end Names
end TableauColoring

#print axioms TableauColoring.Names.equal_part_factor
#print axioms TableauColoring.Names.one_size_factor
