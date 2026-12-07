import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.KnotTrace
import Submission.Lib.LeeComputation
import Submission.Obl.Piccirillo__commonTraceAndLeeWitness.AmbientTrace
import Submission.Obl.Piccirillo__commonTraceAndLeeWitness.Conway
import Submission.Obl.Piccirillo__commonTraceAndLeeWitness.TraceCharts
import Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives
import Submission.Obl.Piccirillo__existsZeroFraming
import Submission.Obl.Piccirillo__traceOfKirbyReductions
import Submission.Obl.Piccirillo__conwayKirbyLeeData
set_option linter.unusedVariables false

open Submission.Obl.Piccirillo__commonTraceAndLeeWitness

theorem Submission.Piccirillo.commonTraceAndLeeWitness : ∃ (b : Submission.Lib.BraidLee.KnotBraid) (C K : LeanEval.KnotTheory.Knot) (T : Set Submission.Lib.KnotTrace.TraceSpace), LeanEval.KnotTheory.PLKnot.HasSmoothRepresentative LeanEval.KnotTheory.conwayKnot C ∧ LeanEval.KnotTheory.PLKnot.HasSmoothRepresentative (Submission.Lib.BraidLee.KnotBraid.toPL b) K ∧ Submission.Lib.KnotTrace.IsZeroTrace C T ∧ Submission.Lib.KnotTrace.IsZeroTrace K T ∧ Submission.Lib.BraidLee.rankAtOne b ≠ 1 := by
  obtain ⟨C, hC⟩ := conway_hasSmoothRepresentative
  obtain ⟨tube, framed⟩ := Submission.Piccirillo.existsZeroFraming C
  obtain ⟨T, conwayTrace⟩ := exists_trace_of_framing framed
  obtain ⟨d, b, toConway, toCompanion, rankTest⟩ := Submission.Piccirillo.conwayKirbyLeeData
  have allRoundings (J : LeanEval.KnotTheory.Knot)
      (hJ : LeanEval.KnotTheory.conwayKnot.HasSmoothRepresentative J) :
      Submission.Lib.KnotTrace.IsZeroTrace J T := by
    obtain ⟨F, hF⟩ := Submission.Piccirillo.smoothAmbientOfRepresentatives _ C J hC hJ
    exact trace_of_ambient_image F hF conwayTrace
  obtain ⟨K, hK, companionTrace⟩ := Submission.Piccirillo.traceOfKirbyReductions d _ _ T
    toConway toCompanion allRoundings
  exact ⟨b, C, K, T, hC, hK, conwayTrace, companionTrace,
    (Submission.Lib.LeeComputation.evaluateRank_eq b) ▸ rankTest⟩
