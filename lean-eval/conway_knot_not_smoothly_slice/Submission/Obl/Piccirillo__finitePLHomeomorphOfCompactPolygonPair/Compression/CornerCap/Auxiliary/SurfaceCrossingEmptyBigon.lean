-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SurfaceCrossingEmptyBigon.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfacePi1EndomorphismMap

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCrossingEmptyBigon
section



-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_crossing_empty_bigon.circle_nullhomotopic_of_simplyConnected, obligation o154, Submission/Obl/hs_surface_crossing_empty_bigon/SimplyConnectedCircle.lean:7-20, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o107/x0268, commit 7a0976ed0f856782ee1a3a592fea9ab2f0263ff7,
--     Submission/Obl/hs_surface_circle_intersection_reduction/SimplyConnectedCircle.lean.
--   where it stands there: namespace Submission.Obl.hs_surface_crossing_empty_bigon
/-- Every circle map into a simply connected space is nullhomotopic. -/
theorem circle_nullhomotopic_of_simplyConnected
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (c : C(Circle, X)) : c.Nullhomotopic := by
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  have h : (c.comp (e : C(AddCircle (1 : ℝ), Circle))).Nullhomotopic :=
    ⟨_, Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePi1EndomorphismMap.addCircle_nullhomotopic_of_generator
      _ (Subsingleton.elim _ _)⟩
  have h' := h.comp_left (e.symm : C(Circle, AddCircle (1 : ℝ)))
  have he : (c.comp (e : C(AddCircle (1 : ℝ), Circle))).comp
      (e.symm : C(Circle, AddCircle (1 : ℝ))) = c := by
    ext z
    exact congrArg c (e.apply_symm_apply z)
  rwa [he] at h'

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceCrossingEmptyBigon
