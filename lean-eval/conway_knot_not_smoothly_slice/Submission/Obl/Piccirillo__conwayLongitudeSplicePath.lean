import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyMovieChecks
import Submission.Lib.KirbyRealization
import Submission.Lib.KirbySplice
import Submission.Lib.LeeExtremal
import Submission.Lib.SparseLeePairing
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand
import Submission.Obl.Piccirillo__untwistedBandToConway
import Submission.Obl.Piccirillo__filteredBraidOfShearedBand
import Submission.Obl.Piccirillo__extremalChainOfPositiveRank

set_option linter.unusedVariables false

namespace Submission.Obl.Piccirillo__conwayLongitudeSplicePath

open Submission.Lib.KirbyBands Submission.Lib.KirbySplice

private theorem extendEndFrame {d : Diagram} {p q : Loop} (frame : EndFrame d p)
    (moves : Relation.ReflTransGen (fun u w => IsotopyStep u w ∅ ∧ Simple w) p q) :
    EndFrame d q := by
  rcases frame with ⟨kill, reach⟩ | ⟨kill, reach⟩
  · exact Or.inl ⟨kill, reach.trans moves⟩
  · exact Or.inr ⟨kill, reach.trans moves⟩

end Submission.Obl.Piccirillo__conwayLongitudeSplicePath

open Submission.Obl.Piccirillo__conwayLongitudeSplicePath in
theorem Submission.Piccirillo.conwayLongitudeSplicePath : ∃ (d e : Submission.Lib.KirbyBands.Diagram) (b : Submission.Lib.BraidLee.KnotBraid) (dual : Bool) (v : Submission.Lib.SparseLeePairing.Chain), Submission.Lib.KirbyBands.Diagram.Valid d ∧ Submission.Lib.KirbySplice.EndFrame d Submission.Lib.KirbyRealization.conwayLoop ∧ Relation.ReflTransGen (fun u w => Submission.Lib.KirbySplice.Edit u w ∧ Submission.Lib.KirbyBands.Diagram.Valid w) d e ∧ Submission.Lib.KirbySplice.EndFrame e (Submission.Lib.KirbyMovieChecks.RationalBraid.closure b.strands b.word) ∧ Submission.Lib.LeeExtremal.check b dual v = true := by
  obtain ⟨d, e, hd, start, path, finish⟩ := Submission.Piccirillo.spliceFramesOfTorusBand
  obtain ⟨b, dual, braidMoves, rank⟩ := Submission.Piccirillo.filteredBraidOfShearedBand
  obtain ⟨v, hv⟩ := Submission.Piccirillo.extremalChainOfPositiveRank b dual rank
  exact ⟨d, e, b, dual, v, hd, extendEndFrame start Submission.Piccirillo.untwistedBandToConway,
    path, extendEndFrame finish braidMoves, hv⟩
