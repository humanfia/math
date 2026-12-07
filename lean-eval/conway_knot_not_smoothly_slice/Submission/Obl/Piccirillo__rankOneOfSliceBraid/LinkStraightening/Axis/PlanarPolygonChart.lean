-- Adapted from this LOT tree, o154/6b16d33 at 6b16d33, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PlanarPolygonChart.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Arcs.PolygonCharts

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
open Submission.Obl.Piccirillo__collarTriangulatedRegion (AffineCharts)

/-- The closed polygon realization gives the presentation for the Moise theorem. -/
theorem polygonal_circle_presentation {C : Set Plane} (j : IsJordanCurve C) (p : _root_.Schoenflies.IsPolygonal C) :
    ∃ J : Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise.PolygonalCircle, J.carrier = C := by
  obtain ⟨_,P,eq⟩ := exists_closedPolygon j p
  exact ⟨ArcDissection.moisePolygon P,(ArcDissection.moisePolygon_carrier P).trans eq⟩

theorem polygonal_jordan_chart {C D : Set Plane} (jc : IsJordanCurve C) (pc : _root_.Schoenflies.IsPolygonal C)
    (jd : IsJordanCurve D) (pd : _root_.Schoenflies.IsPolygonal D) :
    ∃ h : Plane ≃ₜ Plane, AffineCharts h ∧ h '' C = D :=
  ArcDissection.polygonal_jordan_charts jc pc jd pd

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
