-- Adapted from LOT o059/x0206, 1098471, Submission/Obl/Piccirillo__conwayCompanionPictures/ShearedGridAssembly.lean.
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupPaths
import Submission.Obl.Piccirillo__shearedBandToGrid.GridSubdivision
import Submission.Obl.Piccirillo__shearedBandToGrid.TorusSubdivision
import Submission.Obl.Piccirillo__shearedBandToGrid.MeshHeight
import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.Panels

namespace Submission.Obl.Piccirillo__shearedBandToGrid

open Submission.Lib Submission.Lib.KirbyBands
open PickupTapes
open Submission.Obl.Piccirillo__adjustAcrossPolygonCollar (reach)

/-- A fixed planar transport of the 254 subdivided vertices is the remaining
geometric input to the complete sheared band-to-grid path. -/
theorem sheared_grid_of_transport
    (transport : Simple MeshKnots.torus →
      reach ∅ (locus MeshKnots.torus) = reach ∅ (locus MeshKnots.transported)) :
    IntegralPolygonMoves.Path (ConwayTorusBand.knot 1) ShearedBandGrid.polygon := by
  have torusSimple := simple_at_end ConwayTorusBandChecks.library_twisted_simple torus_path
  have tf := ScreenMotion.torus_frame torusSimple
  have ts := MeshKnots.torus_subdivision (simple_at_end torusSimple tf)
  have gf := ScreenMotion.grid_frame grid_endpoint_simple
  have gsimple := simple_at_end grid_endpoint_simple gf
  have gs := MeshKnots.grid_subdivision gsimple
  have source : MeshKnots.torus ∈ reach ∅ (locus MeshKnots.torus) :=
    ⟨MeshKnots.torus,.refl,ts.2,rfl⟩
  rw [transport ts.2] at source
  obtain ⟨q,hq,_,last⟩ := source
  have ht := MeshHeight.heights_path
  have left : IntegralPolygonMoves.Path (ConwayTorusBand.knot 1) MeshKnots.torus :=
    (torus_path.trans tf).tail ⟨Or.inl ts.1,ts.2⟩
  have middle : IntegralPolygonMoves.Path MeshKnots.torus MeshKnots.transported :=
    hq.tail ⟨Or.inl last,ht.2⟩
  have right := (ht.1.tail (c := PickupEndpoints.gridLoop.map ScreenMotion.gridMatrix.mulVec)
    ⟨Or.inl gs.1.symm,gsimple⟩).trans (reverse_path grid_endpoint_simple gf)
  exact (((left.trans middle).trans right).trans grid_path)

end Submission.Obl.Piccirillo__shearedBandToGrid
