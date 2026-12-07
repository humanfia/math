import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TopologicalSpanningDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EssentialDiskDescent

import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.InnerMeridianTriangulation

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Function Metric LeanEval.KnotTheory

theorem physical_neat_disk_descent : Compression.NeatDiskDescent := by
  intro Y Z _ _ _ _ q p ρ hq _ hp two smooth regular up
  obtain ⟨D⟩ := up
  have lifted : SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent.LevelDisk (q ∘ p) ρ :=
    ⟨D.disk,D.injective,D.contact,D.essential,D.chart⟩
  obtain ⟨e,hi,level,essential,charts⟩ := essential_disk_of_double_cover hq hp two smooth regular lifted
  exact ⟨⟨e,hi,level,essential,charts⟩⟩

/-- A simple polygon bounding an embedded topological disk in an open subset
of three-space bounds a finite geometric simplicial disk in the same subset.
The entire original polygon is an edge subcomplex of the disk. -/
theorem triangulated_disk_of_topological_disk (P : PLKnot) (simple : P.IsSimple)
    {W : Set R3} (ow : IsOpen W) (d : C(↥(closedBall (0 : ℂ) 1),R3))
    (di : Injective d) (dw : range d ⊆ W) (edge : d '' {z | ‖z.val‖ = 1} = P.image) :
    TriangulatedDiskIn P W :=
  triangulated_disk_in_open_of_descent physical_neat_disk_descent P simple ow d di dw edge

theorem open_polygon_disk_triangulation : OpenPolygonDiskTriangulation :=
  fun P simple _ ow d di dw edge => triangulated_disk_of_topological_disk P simple ow d di dw edge

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
