import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Obl.Piccirillo__existsZeroFraming.Collar

/-- Every smooth knot admits an embedded tube whose core-minus-parallel map
extends through the solid torus in punctured three-space. -/
theorem Submission.Piccirillo.existsZeroFraming :
    ∀ J : LeanEval.KnotTheory.Knot,
      ∃ tube : Submission.Lib.KnotTrace.Plane × Submission.Lib.KnotTrace.Plane → LeanEval.KnotTheory.R3,
        Submission.Lib.KnotTrace.IsZeroFraming J tube :=
  Submission.Obl.Piccirillo__existsZeroFraming.zero_framing
