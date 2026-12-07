-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.TriangulatedSphere
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.LiftedSurface

/-! Recognition of two-spheres among finite triangulated surfaces by splitting
of two-sheeted covers, including recognition on a component of a lifted
polyhedral surface. -/

open Set Topology LeanEval.KnotTheory LeanEval.Topology.ClassificationOfSurfaces
open Submission.Lib.LiftedPolyhedra
open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

/-- A component of a finite sheet surface on which all two-sheeted covers
split is homeomorphic to the standard unit two-sphere. -/
theorem sphere_of_sheet_component [PlaneFacts] {Y ι : Type} [TopologicalSpace Y] [T2Space Y]
    [Finite ι] {q : Y → R3} (hq : IsLocalHomeomorph q) {B : Set Y}
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] (sheets : ι → PolyhedralSheet q)
    (cover : (⋃ i, (sheets i).image) = B) (thin : interior B = ∅) (x : B)
    (sections : DoubleCoverSections (connectedComponent x)) :
    Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : R3) 1) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let : LocallyConnectedSpace B := ChartedSpace.locallyConnectedSpace E B
  obtain ⟨T⟩ := triangulation_of_polyhedral_sheets hq sheets cover thin
  obtain ⟨component⟩ := triangulation_of_component T x
  let : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : ChartedSpace B (connectedComponent x) :=
    (isOpen_connectedComponent (x := x)).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ChartedSpace E (connectedComponent x) := ChartedSpace.comp E B _
  exact sphere_of_triangulated_sections component sections

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
