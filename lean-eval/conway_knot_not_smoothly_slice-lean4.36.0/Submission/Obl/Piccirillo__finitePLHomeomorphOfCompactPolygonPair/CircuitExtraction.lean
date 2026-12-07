import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircuitSplice
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.RectangleReference

open Set Metric Filter Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
noncomputable section
open AxialGerm (axialPoint)

theorem PhysicalCircuit.extract {H : R3 ≃ₜ R3} (C : PhysicalCircuit H)
    (neg : HasAffineFormulasAt H (axialPoint (-1))) (pos : HasAffineFormulasAt H (axialPoint 1)) :
    ∃ (w : R3 ≃ₜ R3) (k : ℝ → R3), AxialGerm.SupportedIn w (ball 0 1) ∧
      EdgeTube.TraceFormulasOn k (Icc (-1) 1) ∧ ∀ t ∈ Icc (-1:ℝ) 1, H (w (axialPoint t)) = k t := by
  obtain ⟨g,k,pk,gn,gp,gi,go,ga⟩ := C.separated_chart neg pos
  obtain ⟨w,supp,ag⟩ := EdgeTube.realize_rectangle_diameter g gn gp (by
    rintro x ⟨hx,t,rfl⟩
    apply mem_ball_zero_iff.mpr
    apply gi t
    exact (norm_axis t).symm.trans_lt (show ‖axialPoint t‖ < 1 from mem_ball_zero_iff.mp hx)) (fun x hx => go x ((mem_model x).mpr hx))
  refine ⟨w,k,supp,pk,fun t ht => ?_⟩
  have inside : EdgeTube.axialPoint t ∈ EdgeTube.closedAxis :=
    ⟨mem_closedBall_zero_iff.mpr ((norm_axis t).symm ▸ abs_le.mpr ht),mem_range_self t⟩
  exact (congrArg H (ag inside)).trans (ga t ht)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
