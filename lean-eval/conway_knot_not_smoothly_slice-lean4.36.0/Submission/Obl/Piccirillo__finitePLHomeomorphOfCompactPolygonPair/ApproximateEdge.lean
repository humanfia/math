import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircuitExtraction
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RoutedCircuit
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.SupportedTrace

open Set Metric Topology LeanEval.KnotTheory
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A compact adjustment in a ball makes the whole parametrized diameter
piecewise affine while keeping its prescribed ambient pole germs. -/
theorem polygonalizes_axis : EdgeTube.PolygonalizesAxis := by
  intro h neg pos
  obtain ⟨e,into,axis,left,right,⟨C⟩⟩ := Rectangle.routed_circuit h neg pos
  obtain ⟨w,k,sw,⟨F,pieces⟩,val⟩ := C.extract left right
  obtain ⟨W,supp,keep⟩ := Rectangle.transfer e h w into axis sw val
  refine ⟨W,supp,F,fun t ht => ?_⟩
  obtain ⟨L,hL,eq⟩ := pieces t ht
  exact ⟨L,hL,(keep t ht).trans eq⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
