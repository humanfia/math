import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.Deck

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
open Set Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.collisionPairs, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Collisions.lean:11-13, lib 73afa41051ce.
/-- Ordered pairs of distinct parameter points with the same projected image. -/
def collisionPairs (p : X → Y) (d : C(Disk, X)) : Set (Disk × Disk) :=
  {zw | zw.1 ≠ zw.2 ∧ p (d zw.1) = p (d zw.2)}

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
open Set Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {p : X → Y} {d : C(Disk, X)}
variable (hc : ∀ y ∈ range p, Nat.card ↥(p ⁻¹' {y}) = 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.collisionPairs_eq_other, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Collisions.lean:30-45, lib 73afa41051ce.
/-- The off-diagonal equality relation is also the graph of the other-point operation. -/
theorem collisionPairs_eq_other (hi : Function.Injective d) :
    collisionPairs p d = {zw | other hc (d zw.1) = d zw.2} := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨hne, heq⟩
    exact (eq_other hc heq.symm (fun h => hne (hi h).symm)).symm
  · intro h
    change other hc (d z) = d w at h
    refine ⟨?_, ?_⟩
    · intro heq
      change z = w at heq
      subst w
      exact other_ne hc (d z) h
    · change p (d z) = p (d w)
      exact (other_proj hc (d z)).symm.trans (congrArg p h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.no_triple_points, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Collisions.lean:48-52, lib 73afa41051ce.
include hc in
/-- There are no three distinct parameter points over a projected point. -/
theorem no_triple_points (hi : Function.Injective d) {z w u : Disk}
    (hzw : (z, w) ∈ collisionPairs p d) (hzu : (z, u) ∈ collisionPairs p d) : w = u := by
  rw [collisionPairs_eq_other hc hi] at hzw hzu
  exact hi (hzw.symm.trans hzu)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
end

end
