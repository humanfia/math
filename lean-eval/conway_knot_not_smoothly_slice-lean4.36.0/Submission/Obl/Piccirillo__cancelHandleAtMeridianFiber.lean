import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Lib.MeridianModels
import Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber.Assembly

/-- The fiber-carved floor and the full attaching handle give smooth coordinates
on the open zero-handle, relative to the exterior of the enlarged tube. -/
theorem Submission.Piccirillo.cancelHandleAtMeridianFiber :
    ∀ (K : LeanEval.KnotTheory.Knot) (t : Submission.Lib.MeridianModels.Tube)
      (u : Submission.Lib.KnotTrace.Plane), Submission.Lib.KnotTrace.IsZeroFraming K t →
      u ∈ LeanEval.KnotTheory.circle1 → Nonempty (Submission.Lib.MeridianModels.FiberCancellation t u) :=
  fun _ _ _ hf hu => Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber.assemble hf hu
