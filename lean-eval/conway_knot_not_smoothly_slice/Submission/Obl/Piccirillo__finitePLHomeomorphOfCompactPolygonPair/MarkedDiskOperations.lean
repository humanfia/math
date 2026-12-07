import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.RelativePosition
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.MarkedDescent
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Function Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
open scoped ContDiff

/-- Relative normal position and interior circle surgery realize both operations
for a two-sheeted descent with a simple prescribed physical boundary. -/
theorem fixed_rim_disk_operations [PlaneOpenImage]
    [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.JordanTheorems]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ}
    (hq : IsLocalHomeomorph q) (smooth : ContDiff ℝ ∞ ρ)
    (regular : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) : MarkedDiskOperations q ρ := by
  refine ⟨?_,fun d hd hn component =>
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.interior_circle_reduction hq smooth.continuous hd hn component⟩
  intro d hd rim
  obtain ⟨e,W,_,wall,fix,double,level,charts,cross⟩ :=
    normal_position_preserving_rim hq smooth regular hd.1 hd.2.1 hd.2.2 rim
  exact ⟨e,⟨double,level,charts⟩,cross,fun z hz => fix (wall ((hd.2.1 z).mpr hz))⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
