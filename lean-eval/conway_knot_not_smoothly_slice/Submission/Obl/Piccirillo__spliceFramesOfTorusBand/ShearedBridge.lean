-- Static comparison from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at 42d917d,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand.lean.
import Mathlib
import ChallengeDeps
import Submission.Lib.AnnularClaspData
import Submission.Lib.ConwayTorusBand
import Submission.Lib.KirbyBands
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorStart
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandStart.Simplicity
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorProjection
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjection
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedSurvivorProjectionNormalization
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.TwistedBandProjectionNormalization
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.CheckedMesh.Verified

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand

open Submission.Lib.KirbyBands Submission.Lib.AnnularClaspData.Hopf
open CheckedMesh MeshCertificate

set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem sheared_survivor_of_simple (start : Simple (onTwistedSide.survivor 9)) : Ordinary (onTwistedSide.survivor 9) (Submission.Lib.ConwayTorusBand.knot 1) := by
  have hs := TwistedSurvivorStart.shortening.comp TwistedSurvivorProjection.movie
  have s := (hs.comp (TwistedSurvivorProjectionNormalization.normalization (hs.1 start).2)).1 start
  have short := TwistedBandStart.shortened_simple
  have bandTail := TwistedBandProjection.movie.comp
    (TwistedBandProjectionNormalization.normalization (TwistedBandProjection.movie.1 short).2)
  have flatSimple := (bandTail.1 short).2
  have b := TwistedBandStart.shortening.comp bandTail
  have src : circuit.map (lifted SurvivorLayout.points) = TwistedSurvivorProjectionNormalization.flat.map Vertex.point :=
    lifted_list_eq (by decide +kernel)
  have dst : circuit.map (lifted BandLayout.points) = TwistedBandProjectionNormalization.flat.map Vertex.point :=
    lifted_list_eq (by decide +kernel)
  have join := between_layouts (src.symm ▸ s.2) (dst.symm ▸ flatSimple)
  rw [src,dst] at join
  exact s.1.trans (join.trans (b.2 flatSimple).1)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand
