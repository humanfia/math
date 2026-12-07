import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.BoundaryHalfSpaces
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.LiftedSurface
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TriangulatedSphere
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SurfaceComponents

open Set Topology LeanEval.KnotTheory LeanEval.Topology.ClassificationOfSurfaces

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- Every component of the polyhedral frontier of the terminal disk-tower
region is homeomorphic to the standard unit two-sphere. -/
theorem sphere_of_terminal_frontier {Y : Type} {ι : Type*} [TopologicalSpace Y] [T2Space Y]
    [Finite ι] {q : Y → R3} (hq : IsLocalHomeomorph q) {V : Set Y} [PathConnectedSpace V]
    (compact : IsCompact V) (charts : Submission.Lib.LiftedPolyhedra.HasHalfSpaceCharts V)
    (sections : Submission.Lib.LiftedPolyhedra.DoubleCoverSections V)
    (sheets : ι → Submission.Lib.LiftedPolyhedra.PolyhedralSheet q)
    (cover : (⋃ i, (sheets i).image) = frontier V) (x : frontier V) :
    Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : R3) 1) := by
  classical
  let plane := EuclideanSpace ℝ (Fin 2)
  let : ChartedSpace plane (frontier V) := (HasHalfSpaceCharts.frontier_charted charts).some
  let : LocallyConnectedSpace (frontier V) := ChartedSpace.locallyConnectedSpace plane (frontier V)
  obtain ⟨T⟩ := triangulation_of_polyhedral_sheets hq sheets cover (interior_frontier compact.isClosed)
  obtain ⟨component⟩ := triangulation_of_component T x
  let : ConnectedSpace (connectedComponent x) := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : ChartedSpace (frontier V) (connectedComponent x) :=
    (isOpen_connectedComponent (x := x)).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ChartedSpace plane (connectedComponent x) := ChartedSpace.comp plane (frontier V) _
  exact sphere_of_triangulated_sections component (sections_of_half_space_boundary hq compact charts sections x)

/-- The same component, taken as an ambient subset of the covering manifold. -/
theorem sphere_of_terminal_componentIn {Y : Type} {ι : Type*} [TopologicalSpace Y] [T2Space Y]
    [Finite ι] {q : Y → R3} (hq : IsLocalHomeomorph q) {V : Set Y} [PathConnectedSpace V]
    (compact : IsCompact V) (charts : Submission.Lib.LiftedPolyhedra.HasHalfSpaceCharts V)
    (sections : Submission.Lib.LiftedPolyhedra.DoubleCoverSections V)
    (sheets : ι → Submission.Lib.LiftedPolyhedra.PolyhedralSheet q)
    (cover : (⋃ i, (sheets i).image) = frontier V) {x : Y} (hx : x ∈ frontier V) :
    Nonempty (connectedComponentIn (frontier V) x ≃ₜ Metric.sphere (0 : R3) 1) := by
  obtain ⟨h⟩ := sphere_of_terminal_frontier hq compact charts sections sheets cover ⟨x,hx⟩
  rw [connectedComponentIn_eq_image hx]
  exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans h⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
