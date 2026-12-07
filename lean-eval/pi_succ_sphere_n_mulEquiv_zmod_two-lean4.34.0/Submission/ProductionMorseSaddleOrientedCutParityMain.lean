import Submission.ProductionMorseSaddleCutParityTrap

/-!
# The chronological saddle oriented cut parity

Assembly of the cut-order parity from the trap theorem.  The remaining
geometric input is the recovery, from a negative-side merge, of a
center-avoiding punctured critical arc joining the two ends of one positive
local branch (a flip-second pair); the trap theorem shows that such an arc
is incompatible with a simultaneous positive-side merge.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Set Function Metric
open scoped RealInnerProductSpace Topology unitInterval

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}

/-- Recovery of a center-avoiding flip-second punctured critical arc from a
negative-side merge. -/
structure ChronologicalSaddleFlipSecondRecovery
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) : Prop where
  recover :
    D.chronologicalSaddleNegativeOrbit t ht hindex .negative =
        D.chronologicalSaddleNegativeOrbit t ht hindex .positive →
      ∀ Cov : ChronologicalSaddleSmallEndCover D t ht,
        Nonempty (ChronologicalSaddleFlipSecondArcWitness D t ht Cov)

/-- The oriented cut parity from flip-second arc recovery: a saddle cannot
merge above and below simultaneously. -/
theorem chronologicalSaddleOrientedCutParity_of_flipSecondRecovery
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hR : ChronologicalSaddleFlipSecondRecovery D t ht hindex) :
    ChronologicalSaddleOrientedCutParity D t ht hindex where
  positive_common_excludes_negative := by
    intro hpos hneg
    obtain ⟨Cov⟩ := nonempty_chronologicalSaddleSmallEndCover D t ht
    obtain ⟨W⟩ := hR.recover hneg Cov
    exact false_of_positiveMerge_of_flipSecondArcWitness D t ht hindex
      hpos Cov W

end ValueSeparatedSignedMorsePackage

end Submission
