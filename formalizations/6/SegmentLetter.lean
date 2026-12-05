import SegmentPorts
import FoldWindow

/-! Extract an actual collar letter from a folded interval between
successive paired cuts. Neither orbit transitivity nor pattern avoidance
of the local standardized permutations is assumed. -/

namespace CyclicEndpoints.Fold
open Equiv Collar
variable {m k x y : ℕ} {p : Perm (Fin (m+1))}
variable (w : Window p (x+1) (2*k)) (z : Window p y (2*k))

private def embedL : Fin (2*k+1) ↪ Fin (m+1) where
  toFun i := ⟨x+i.val,by have f := w.fit; omega⟩
  inj' := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

private def embedR : Fin (2*k+1) ↪ Fin (m+1) :=
  (embedL w).trans Fin.revPerm.toEmbedding

private theorem left_site (j : Fin (2*k)) : embedL w j.succ = w.site j :=
  Fin.ext (by change x+(j.val+1)=x+1+j.val; omega)

variable (placement : x+2*k+y=m+1)
include placement in
private theorem right_site (j : Fin (2*k)) : embedR w j.castSucc = z.site j.rev := by
  apply Fin.ext
  change m+1-(x+j.val+1)=y+(2*k-(j.val+1))
  have := j.isLt
  omega

variable (separated : 2*(x+2*k) < m)
include placement separated in
/-- Boundaries in the first (left) row are offset one site relative to
the second row in folded coordinates. The upper and lower endpoints
of both windows are required to be genuine cuts. The successive-cut
hypothesis is phrased in the original permutation's boundary coordinates. -/
def segment_letter (one : Eligible p) (positive : 0<k)
    (unmarkedL : ∀ i, blockFlip p (w.site i) ≠ w.site i)
    (unmarkedR : ∀ i, blockFlip p (z.site i) ≠ z.site i)
    (successive : ∀ d, 0<d → d<2*k →
      ¬(boundary p (x+1+d) ∧ boundary p (y+(2*k-d)))) : Letters k := by
  let a := w.perm one.1
  let b := z.perm one.1
  refine ⟨⟨a,b⟩,w.avoids one.1,z.avoids one.1,?_,?_,?_⟩
  · intro d hd small hit
    exact successive d hd small ⟨w.prefix_cut one.1 small.le hit.1,z.suffix_cut one.1 small.le hit.2⟩
  · exact (by omega : 0<2*k)
  · have whole : Fin.revPerm * blockFlip p = p := Equiv.ext (fun j => Fin.rev_rev _)
    apply port_from_rows a b Fin.revPerm (blockFlip p) (blockFlip_involutive one.1)
      (by simpa only [whole] using one.2) (embedL w) (embedR w)
    · intro i j eq
      have eff := congrArg Fin.val eq
      change x+i.val=m+1-(x+j.val+1) at eff
      have := i.isLt
      have := j.isLt
      omega
    · intro i
      rfl
    · intro i
      exact Fin.rev_rev _
    · intro i
      change blockFlip p (embedL w i.succ)=embedL w ((w.perm one.1) i).rev.succ
      rw [left_site,left_site,w.perm_rev one.1]
      exact (w.site_flip i).symm
    · intro i
      change blockFlip p (embedR w i.castSucc)=embedR w ((z.perm one.1) i.rev).castSucc
      rw [right_site w z placement,right_site w z placement,z.perm_rev one.1]
      exact (z.site_flip i.rev).symm
    · intro i
      rw [left_site]
      exact unmarkedL i
    · intro i
      rw [right_site w z placement]
      exact unmarkedR i.rev

end CyclicEndpoints.Fold

#print axioms CyclicEndpoints.Fold.segment_letter
