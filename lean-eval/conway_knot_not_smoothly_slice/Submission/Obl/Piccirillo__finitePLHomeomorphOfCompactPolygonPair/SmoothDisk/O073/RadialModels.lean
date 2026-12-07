import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.RadialTransfer

noncomputable section

section
section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_filling_graph_extension

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.exists_normPreserving_homeomorph, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/RadialModels.lean:18-27, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, DiskModels.lean.
/-- A continuous linear equivalence gives a homeomorphism preserving the norm
of every point, by extending its normalized sphere map radially.
The radial construction is from `LeanPool.HopfProblem.Recognition.Smale1`. -/
theorem exists_normPreserving_homeomorph
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) :
    ∃ e : E ≃ₜ F, ∀ x, ‖e x‖ = ‖x‖ :=
  _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.norm_preserving_coordinates L

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_filling_graph_extension
end
end
end

end
