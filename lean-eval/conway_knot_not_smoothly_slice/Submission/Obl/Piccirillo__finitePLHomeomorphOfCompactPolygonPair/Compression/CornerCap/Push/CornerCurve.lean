-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/CornerCurve.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Topology
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.cornerAxis, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/CornerCurve.lean:17-18, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology | open scoped ContDiff
/-- The axis in the corner-coordinate model. -/
def cornerAxis : Set ((ℝ × ℝ) × ℝ) := {z | z.1 = (0, 0)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.cornerAxisHomeomorph, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/CornerCurve.lean:20-29, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology | open scoped ContDiff
/-- The common zero slice of the face heights is a real line. -/
def cornerAxisHomeomorph : cornerAxis ≃ₜ ℝ where
  toFun z := z.val.2
  invFun t := ⟨((0, 0), t), rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext z.property.symm rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
