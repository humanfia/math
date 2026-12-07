
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.collisionPairs, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Collisions.lean:14-16, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Collisions.lean (namespace renamed).
/-- Ordered pairs of distinct parameter points with the same projected image. -/
def collisionPairs (p : X → Y) (d : C(Disk, X)) : Set (Disk × Disk) :=
  {zw | zw.1 ≠ zw.2 ∧ p (d zw.1) = p (d zw.2)}

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {p : X → Y} {d : C(Disk, X)}
variable (hc : ∀ y ∈ range p, Nat.card ↥(p ⁻¹' {y}) = 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.collisionSwap, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Collisions.lean:76-83, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Collisions.lean (namespace renamed).
/-- The involution on ordered double points exchanges the two branches. -/
def collisionSwap : collisionPairs p d ≃ₜ collisionPairs p d where
  toFun zw := ⟨(zw.1.2, zw.1.1), zw.2.1.symm, zw.2.2.symm⟩
  invFun zw := ⟨(zw.1.2, zw.1.1), zw.2.1.symm, zw.2.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.collisionSwap_ne, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Collisions.lean:85-87, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Collisions.lean (namespace renamed).
theorem collisionSwap_ne (zw : collisionPairs p d) : collisionSwap zw ≠ zw := by
  intro h
  exact zw.2.1 (congrArg (fun t : collisionPairs p d => t.1.1) h).symm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
