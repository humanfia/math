-- Spatial chord comparison from LOT tree conway_knot_not_smoothly_slice, o147/x0324 at 8c8ecb0,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand.lean.
import Mathlib
import ChallengeDeps
import Submission.Lib.AnnularClaspData
import Submission.Lib.ConwayTorusBand
import Submission.Lib.KirbyBands
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBand.Simplicity
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.SurvivorChords
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.BandChords

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand

open Submission.Lib.KirbyBands

set_option maxRecDepth 131072
set_option maxHeartbeats 0

/-- Both chord lists trace the same edges, with opposite choices of traversal. -/
theorem chords_locus :
    locus (SurvivorChords.chords.map Vertex.point) = locus (BandChords.chords.map Vertex.point) :=
  Submission.Lib.AnnularClaspData.locus_of_edges (by decide +kernel) (by decide +kernel)

theorem untwisted_survivor_of_simple
    (hs : Simple (Submission.Lib.AnnularClaspData.Hopf.onConwaySide.survivor 9)) : Relation.ReflTransGen (fun u w => Submission.Lib.KirbyBands.IsotopyStep u w ∅ ∧ Submission.Lib.KirbyBands.Simple w) (Submission.Lib.AnnularClaspData.Hopf.Clearing.survivor Submission.Lib.AnnularClaspData.Hopf.onConwaySide 9) (Submission.Lib.ConwayTorusBand.knot 0) := by
  have blue := ConwaySurvivor.shortening.comp ConwaySurvivorProjection.movie |>.comp SurvivorChords.movie
  have toChords := UntwistedBandProjection.movie.comp BandChords.movie
  have band := UntwistedBand.shortening.comp toChords
  obtain ⟨bluePath, _⟩ := blue.1 hs
  obtain ⟨_, hb⟩ := toChords.1 UntwistedBand.shortened_simple
  exact (bluePath.tail ⟨Or.inl chords_locus, hb⟩).trans (band.2 hb).1

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand
