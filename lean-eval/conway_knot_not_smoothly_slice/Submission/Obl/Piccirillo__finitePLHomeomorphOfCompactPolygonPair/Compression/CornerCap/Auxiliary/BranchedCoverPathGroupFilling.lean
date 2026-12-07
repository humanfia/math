-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/BranchedCoverPathGroupFilling.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BranchedCoverPathGroupFilling
section

open Set Topology
variable {X ι : Type*} [TopologicalSpace X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_branched_cover_path_group_filling.subspacePreimageHomeomorph, obligation o043, Submission/Obl/hs_branched_cover_path_group_filling/FiniteFillingTopology.lean:24-35, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     public import LeanPool.HopfProblem.Foundations.Core4
--     public import LeanPool.HopfProblem.Foundations.SplitGroupExtension
--     public import Submission.Obl.hs_branched_cover_path_group_filling.TwoOpenFilling
--     in `LeanPool.HopfProblem.Threefold.SpecialPeriods8` and `SpecialPeriods10`.
--   where it stands there: section | section | namespace Submission.Obl.hs_branched_cover_path_group_filling | open Set Topology Mathoverflow1973 | open Mathoverflow1973.FundamentalGroupVanKampen | variable {X ι : Type*} [TopologicalSpace X]
/-- Flatten a nested subspace. Adapted from the private
`LeanPool.HopfProblem.Threefold.SpecialPeriods8` declaration
`SpecialPeriods.Threefold.subspacePreimageHomeomorph`, which cannot be used
in an exposed definition. -/
def subspacePreimageHomeomorph {A B : Set X} (hBA : B ⊆ A) :
    ↥((Subtype.val : A → X) ⁻¹' B) ≃ₜ B where
  toFun z := ⟨z.val.val, z.property⟩
  invFun z := ⟨⟨z.val, hBA z.property⟩, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.BranchedCoverPathGroupFilling
