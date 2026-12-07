import Submission.ProductionMorseSaddleOuterEndpointCover
import Submission.ProductionMorseSaddleBandCaptureHits

/-!
# The outer endpoint smallness residual

`ProductionMorseSaddleOuterEndpointCover` produced, with no hypotheses, the
four outer margins `chronologicalSaddleOuterCriticalMargin` — positive reals
depending only on the event chart and the two radii, **not** on the band
capture scale.  This file states the one scalar condition relating them to the
band scale which the saddle side still needs.

It is word for word `bandCaptureScale_positive_close` /
`bandCaptureScale_negative_close` read at the outer radius
`chronologicalSaddleEndpointParamRadius` and against the outer margins.  Both
sides are continuous in the scale and vanish at scale `0`, so it is an
admissible extra conjunct for the finite `min`-over-continuity choice made by
`exists_bandCaptureScale`; it is **not** derivable for the scale already
chosen there.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- The level scale stays below the outer segment radius as well.  (Local copy
of `shortScale_sq_lt_endpointParam_sq`, which is proved much further down the
import chain.) -/
theorem outerScale_sq_lt_endpointParam_sq
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    b ^ 2 < D.chronologicalSaddleEndpointParamRadius t ht ^ 2 := by
  have h1 := D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw
  have h2 := D.chronologicalSaddleBoundaryRadius_lt_endpointParamRadius t ht
  have h3 := D.chronologicalSaddleBoundaryRadius_pos t ht
  nlinarith

/-- **The remaining scalar residual.**

Word for word `bandCaptureScale_positive_close` / `bandCaptureScale_negative_close`
read at the *outer* radius `chronologicalSaddleEndpointParamRadius` and against
the outer margins.  Both sides are continuous in the scale and vanish at scale
`0` (`continuousAt_outerSaddle*BoundaryEnd_scale`,
`outerSaddle*BoundaryEnd_zero_eq_criticalBoundaryEnd`), so this is an admissible
extra conjunct for the `min`-over-continuity choice made by
`exists_bandCaptureScale`; but it is **not** derivable for the already chosen
`bandCaptureScale`. -/
def ChronologicalSaddleOuterEndpointSmallness
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : Prop :=
  ∀ p : SaddleBranch × SaddleBranch,
    (dist ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
          (D.chronologicalSaddleEndpointParamRadius t ht)
          (D.bandCaptureScale t ht))
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleEndpointParamRadius t ht)) +
        2 * ((D.bandTimeField t ht).base.bound : ℝ) *
          D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleOuterCriticalMargin t ht p) ∧
    (dist ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
          (D.chronologicalSaddleEndpointParamRadius t ht)
          (D.bandCaptureScale t ht))
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleEndpointParamRadius t ht)) +
        2 * ((D.bandTimeField t ht).base.bound : ℝ) *
          D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleOuterCriticalMargin t ht p)


end ValueSeparatedSignedMorsePackage

end Submission
