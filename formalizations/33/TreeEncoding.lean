import RootedTreeDeterminant
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Equivalence between the terminating parent maps and undirected labelled trees -/
noncomputable section
namespace CayleyOverlap
open SimpleGraph
open scoped Classical

variable {V : Type*}
private def arrow (f : V → Option V) : Option V → Option V → Prop
  | none, _ => False
  | some i, p => f i = p

private theorem no_reciprocal (f : V → Option V) (hf : Rooted f) (i j : V)
    (h : f i=some j) : f j ≠ some i := by
  intro hj
  have key (i : V) (a : Acc (parentRel f) i) : ∀ j, f i=some j → f j≠some i := by
    induction a with
    | intro i _ ih =>
      intro j hij hji
      exact ih j hij i hji hij
  exact key i (hf i) j h hj

def parentGraph (f : V → Option V) (hf : Rooted f) : SimpleGraph (Option V) where
  Adj x y := arrow f x y ∨ arrow f y x
  symm.symm _ _ := Or.symm
  loopless.irrefl x := by
    cases x with
    | none => simp [arrow]
    | some i => simpa [arrow] using (fun h => no_reciprocal f hf i i h h : f i ≠ some i)

private theorem own_edge (f : V → Option V) (hf : Rooted f) (i : V) :
    (parentGraph f hf).Adj (some i) (f i) := Or.inl rfl

private theorem graph_connected (f : V → Option V) (hf : Rooted f) : (parentGraph f hf).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨none, ?_⟩
  intro p
  cases p with
  | none => exact Reachable.refl _
  | some i =>
    induction hf i with
    | intro i _ ih =>
      have he := own_edge f hf i
      cases h : f i with
      | none => rw [h] at he; exact he.symm.reachable
      | some j => rw [h] at he; exact (ih j h).trans he.symm.reachable

private theorem parent_eq_of_le {f g : V → Option V} (hf : Rooted f) (hg : Rooted g)
    (hle : parentGraph f hf ≤ parentGraph g hg) : f = g := by
  funext i
  induction hf i with
  | intro i _ ih =>
    have he := hle (own_edge f hf i)
    change g i = f i ∨ arrow g (f i) (some i) at he
    rcases he with h | h
    · exact h.symm
    · cases hj : f i with
      | none => rw [hj] at h; contradiction
      | some j =>
        rw [hj] at h
        change g j = some i at h
        exact (no_reciprocal f hf i j hj ((ih j hj).trans h)).elim

private theorem spanning_parent (T : SimpleGraph (Option V)) (hc : T.Connected) :
    ∃ (f : V → Option V) (hf : Rooted f), parentGraph f hf ≤ T := by
  have step (i : V) : ∃ p, T.Adj (some i) p ∧ T.dist p none < T.dist (some i) none := by
    obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist (some i) none
    have hnon : ¬ w.Nil := fun h => by cases h
    refine ⟨_, w.adj_snd hnon, ?_⟩
    have htail := w.length_tail_add_one hnon
    have hd := SimpleGraph.dist_le w.tail
    omega
  choose f hadj hdist using step
  have hf : Rooted f := by
    intro i
    generalize he : T.dist (some i) none = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      constructor
      intro j hj
      have heq : f i = some j := hj
      have hlt := hdist i
      rw [heq,he] at hlt
      exact ih _ hlt j rfl
  refine ⟨f,hf,?_⟩
  have mono {x y : Option V} : arrow f x y → T.Adj x y := by
    cases x with
    | none => exact False.elim
    | some i => intro h; exact h ▸ hadj i
  intro x y he
  exact he.elim mono (fun hr => (mono hr).symm)

theorem parentGraph_isTree (f : V → Option V) (hf : Rooted f) : (parentGraph f hf).IsTree := by
  apply isTree_of_minimal_connected
  refine ⟨graph_connected f hf,?_⟩
  intro U hU hle
  obtain ⟨g,hg,hgU⟩ := spanning_parent U hU
  obtain rfl := parent_eq_of_le hg hf (hgU.trans hle)
  exact hgU

/-- Orienting edges toward the distinguished vertex none is a bijection; the vertex type need not
be finite for this combinatorial statement. -/
def rootedTreeEquiv : {f : V → Option V // Rooted f} ≃ {T : SimpleGraph (Option V) // T.IsTree} :=
  Equiv.ofBijective (fun f => ⟨parentGraph f.1 f.2, parentGraph_isTree f.1 f.2⟩) (by
    constructor
    · intro f g he
      apply Subtype.ext
      exact parent_eq_of_le f.2 g.2 (le_of_eq (congrArg Subtype.val he))
    · intro T
      obtain ⟨f,hf,hfT⟩ := spanning_parent T.1 T.2.connected
      refine ⟨⟨f,hf⟩,Subtype.ext (le_antisymm hfT ?_)⟩
      exact (isTree_iff_minimal_connected.mp T.2).2 (graph_connected f hf) hfT)

theorem parent_edges {V : Type*} [Fintype V] [DecidableEq V] (f : V → Option V) (hf : Rooted f)
    (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ((parentGraph f hf ⊓ G).edgeFinset).card =
      (Finset.univ.filter (fun i => G.Adj (some i) (f i))).card := by
  classical
  let e (i : V) := s(some i, f i)
  have inj : Function.Injective e := by
    intro i j h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Option.some.inj h.1
    · exact (no_reciprocal f hf i j h.2 h.1.symm).elim
  have eqf : (parentGraph f hf ⊓ G).edgeFinset =
      (Finset.univ.filter (fun i => G.Adj (some i) (f i))).image e := by
    ext w; induction w using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet]
      change ((arrow f x y ∨ arrow f y x) ∧ G.Adj x y) ↔ _
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨hl,ha⟩
        rcases hl with hl|hr
        · cases x with
          | none => contradiction
          | some i => exact ⟨i,hl ▸ ha,congrArg (fun v => s(some i,v)) hl⟩
        · cases y with
          | none => contradiction
          | some i => exact ⟨i,hr ▸ ha.symm,(congrArg (fun v => s(some i,v)) hr).trans Sym2.eq_swap⟩
      · rintro ⟨i,ha,eq⟩
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨Or.inl rfl,ha⟩
        · exact ⟨Or.inr rfl,ha.symm⟩
  rw [eqf, Finset.card_image_of_injective _ inj]

end CayleyOverlap
