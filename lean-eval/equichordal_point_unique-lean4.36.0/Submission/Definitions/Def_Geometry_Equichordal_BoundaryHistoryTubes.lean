import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveHistoryTopology

namespace Geometry.Equichordal

/-- The terminal parameter expressed in the common, rescaled trajectory coordinate. -/
noncomputable def boundaryHistoryCoordinate {cfg : GeneralizedConfig}
    (D : BoundaryFanData cfg) (n : ℕ) (x : BoundaryAnchoredHistory D n) : ℂ :=
  ((D.B.μ : ℂ) ^ n)⁻¹ * (anchoredHistoryParameter x).val

/-- The part of a full raw history stage over the common fan disk. -/
def BoundaryHistoryTube {cfg : GeneralizedConfig} (D : BoundaryFanData cfg) (n : ℕ) :=
  {x : BoundaryAnchoredHistory D n // ‖boundaryHistoryCoordinate D n x‖ < D.r}

instance boundaryHistoryTubeTopology {cfg : GeneralizedConfig}
    (D : BoundaryFanData cfg) (n : ℕ) : TopologicalSpace (BoundaryHistoryTube D n) :=
  inferInstanceAs (TopologicalSpace
    {x : BoundaryAnchoredHistory D n // ‖boundaryHistoryCoordinate D n x‖ < D.r})

/-- The projection from a raw history tube to the common parameter disk. -/
noncomputable def boundaryHistoryTubeParameter {cfg : GeneralizedConfig}
    (D : BoundaryFanData cfg) (n : ℕ) (x : BoundaryHistoryTube D n) :
    Metric.ball (0 : ℂ) D.r :=
  ⟨boundaryHistoryCoordinate D n x.val, by
    simpa only [Metric.mem_ball, dist_zero_right] using x.property⟩

end Geometry.Equichordal
