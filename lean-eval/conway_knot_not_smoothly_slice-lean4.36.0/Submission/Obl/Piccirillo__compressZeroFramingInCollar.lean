import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Lib.MeridianModels
import Submission.Obl.Piccirillo__compressZeroFramingInCollar.Floor
import Submission.Obl.Piccirillo__compressZeroFramingInCollar.Framing

open Submission.Obl.Piccirillo__compressZeroFramingInCollar

/-- Radial narrowing extends to a smooth compression of the floor and preserves
the prescribed zero framing. -/
theorem Submission.Piccirillo.compressZeroFramingInCollar : ∀ (K : LeanEval.KnotTheory.Knot) (t : Submission.Lib.MeridianModels.Tube) (k : ℝ), Submission.Lib.KnotTrace.IsZeroFraming K t → k ∈ Set.Ioc 0 1 → Submission.Lib.KnotTrace.IsZeroFraming K (Submission.Lib.MeridianModels.narrow k t) ∧ Nonempty (Submission.Lib.MeridianModels.Compression t k) := by
  intro K t k ht hk
  obtain ⟨C⟩ := compression_exists ht hk
  exact ⟨narrow_framing ht hk C, ⟨C⟩⟩
