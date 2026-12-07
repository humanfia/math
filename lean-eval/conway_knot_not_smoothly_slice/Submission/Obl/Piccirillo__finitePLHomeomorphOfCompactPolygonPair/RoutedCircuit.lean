import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircuitPlacement
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.RoutedArcs

open Set Metric Filter Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
open AxialGerm (axialPoint)

/-- Produce the separated unknotted circuit in coordinates obtained from
the two given ambient pole germs. -/
theorem routed_circuit (h : R3 ≃ₜ R3) (neg : HasAffineFormulasAt h (axialPoint (-1)))
    (pos : HasAffineFormulasAt h (axialPoint 1)) :
    ∃ e : R3 ≃ₜ R3, MapsTo e (ball 0 1) (ball 0 1) ∧ (∀ t, e (axialPoint t) = axialPoint t) ∧
      HasAffineFormulasAt (e.trans h) (axialPoint (-1)) ∧ HasAffineFormulasAt (e.trans h) (axialPoint 1) ∧
      Nonempty (PhysicalCircuit (e.trans h)) := by
  obtain ⟨δ,⟨C⟩⟩ := Crosscut.polar_collars h neg pos
  obtain ⟨D⟩ := Crosscut.polar_disk h C
  obtain ⟨T⟩ := Crosscut.tube_data h C D
  obtain ⟨R⟩ := Crosscut.routed_arcs C T
  obtain ⟨ap,ai,bi⟩ := Crosscut.marks_order C.positive C.small
  have b3 : Crosscut.outerMark δ < 3 := by dsimp [Crosscut.outerMark]; linarith [C.small]
  exact place h T.s_pos ap ai bi b3 R.inner R.outer R.inside R.outside R.A_height R.B_height
    (collar_formulas C.positive h C.south C.north C.south_maps C.north_maps) R.unknot neg pos

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
