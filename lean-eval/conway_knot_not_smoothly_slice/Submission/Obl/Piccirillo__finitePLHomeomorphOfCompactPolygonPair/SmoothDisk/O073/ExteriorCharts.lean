import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_filling_graph_extension

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.PairHalfSpace, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/ExteriorCharts.lean:11-11, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, ExteriorCharts.lean.
abbrev PairHalfSpace := {p : ℝ × ℝ // 0 ≤ p.1}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.pairHalfSpaceHomeomorph, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/ExteriorCharts.lean:13-23, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, ExteriorCharts.lean.
/-- Product-coordinate and Euclidean-coordinate half-plane models agree. -/
def pairHalfSpaceHomeomorph : PairHalfSpace ≃ₜ EuclideanHalfSpace 2 where
  toFun p := ⟨!₂[p.val.1, p.val.2], p.property⟩
  invFun p := ⟨(p.val 0, p.val 1), p.property⟩
  left_inv p := by apply Subtype.ext; rfl
  right_inv p := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_filling_graph_extension
end
end

end
