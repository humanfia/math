import Mathlib
import ChallengeDeps
import Submission.Lib.ConwayTorusBand
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyRealization
import Submission.Obl.Piccirillo__untwistedBandToConway.Normalization
import Submission.Obl.Piccirillo__untwistedBandToConway.BandEdits3
import Submission.Obl.Piccirillo__untwistedBandToConway.BraidEdits2
import Submission.Obl.Piccirillo__untwistedBandToConway.BridgeEdits1

/-! The band and braid certificates run outward from polygons with 11 and 12
vertices. Reading the 253 band edits backwards reaches the first short polygon.
Positive affine row changes place the two polygons in coordinates where 27
triangle edits connect them. The 156 braid edits recover the frozen traversal. -/

open Submission.Obl.Piccirillo__untwistedBandToConway in
theorem Submission.Piccirillo.untwistedBandToConway : Relation.ReflTransGen (fun u w => Submission.Lib.KirbyBands.IsotopyStep u w ∅ ∧ Submission.Lib.KirbyBands.Simple w) (Submission.Lib.ConwayTorusBand.knot 0) Submission.Lib.KirbyRealization.conwayLoop := by
  rw [Submission.Obl.Piccirillo__spliceFramesOfTorusBand.UntwistedBand.readout, braid_eq, ← Band.final_eq, ← Braid.final_eq]
  obtain ⟨toBand, _⟩ := Band.edits.1 band_simple
  obtain ⟨toBridge, hs⟩ := band_positioned.1 band_simple
  obtain ⟨alongBridge, ht⟩ := Bridge.edits.1 hs
  obtain ⟨fromBridge, hb⟩ := braid_positioned.2 ht
  exact (Submission.Obl.Piccirillo__spliceFramesOfTorusBand.LinearMotion.reverse band_simple toBand).trans toBridge
    |>.trans alongBridge |>.trans fromBridge |>.trans (Braid.edits.1 hb).1
