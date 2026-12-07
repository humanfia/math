import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyBands
import Submission.Lib.KnotTrace
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundedMovie
import Submission.Obl.Piccirillo__traceOfKirbyReductions.SlideCharts
set_option linter.unusedVariables false

/-!
# `Submission.Piccirillo.traceOfKirbyReductions`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Piccirillo__traceOfKirbyReductions`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Piccirillo__traceOfKirbyReductions/`
belong to this obligation.
-/

theorem Submission.Piccirillo.traceOfKirbyReductions : ∀ (d : Submission.Lib.KirbyBands.Diagram) (P Q : LeanEval.KnotTheory.PLKnot) (T : Set Submission.Lib.KnotTrace.TraceSpace), Submission.Lib.KirbyBands.Reduces d P → Submission.Lib.KirbyBands.Reduces d Q → (∀ C : LeanEval.KnotTheory.Knot, LeanEval.KnotTheory.PLKnot.HasSmoothRepresentative P C → Submission.Lib.KnotTrace.IsZeroTrace C T) → ∃ K : LeanEval.KnotTheory.Knot, LeanEval.KnotTheory.PLKnot.HasSmoothRepresentative Q K ∧ Submission.Lib.KnotTrace.IsZeroTrace K T :=
  Submission.Obl.Piccirillo__traceOfKirbyReductions.trace_from_rounded_slides
    Submission.Obl.Piccirillo__traceOfKirbyReductions.rounded_pants_chart
