-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/SurvivorChords/Camera.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.AffineKnotMovie
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.ConwaySurvivorProjection
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords.States

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords

set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def camera : List AffineKnotMovie.Row := [
  ⟨1, 0, 1, -60/1009, 0⟩, ⟨2, 0, 1, 1275/1009, 0⟩, ⟨0, 1, 1, 1, 0⟩,
  ⟨1, 0, 1, -1, 0⟩, ⟨0, 1, 1, 1, 0⟩, ⟨1, 2, 1, 1, 0⟩,
  ⟨2, 1, 1, -1, 0⟩, ⟨1, 2, 1, 1, 0⟩]

private def inverseCamera : List AffineKnotMovie.Row := [
  ⟨1, 2, 1, -1, 0⟩, ⟨2, 1, 1, 1, 0⟩, ⟨1, 2, 1, -1, 0⟩,
  ⟨0, 1, 1, -1, 0⟩, ⟨1, 0, 1, 1, 0⟩, ⟨0, 1, 1, -1, 0⟩,
  ⟨2, 0, 1, -1275/1009, 0⟩, ⟨1, 0, 1, 60/1009, 0⟩]

/-- The projection coordinates retain a third, signed depth coordinate. -/
theorem changeCamera : Section (ConwaySurvivorProjection.drawing.map Vertex.point) (state0.map Vertex.point) := by
  constructor
  · intro hp
    have h := AffineKnotMovie.run_steps camera (by decide +kernel) hp
    rwa [show AffineKnotMovie.run (ConwaySurvivorProjection.drawing.map Vertex.point) camera =
      state0.map Vertex.point from by decide +kernel] at h
  · intro hp
    have h := AffineKnotMovie.run_steps inverseCamera (by decide +kernel) hp
    rwa [show AffineKnotMovie.run (state0.map Vertex.point) inverseCamera =
      ConwaySurvivorProjection.drawing.map Vertex.point from by decide +kernel] at h

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords
