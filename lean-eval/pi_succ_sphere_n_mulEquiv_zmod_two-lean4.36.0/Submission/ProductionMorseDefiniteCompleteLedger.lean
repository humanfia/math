import Submission.ProductionMorseDefiniteFrameClass
import Submission.ProductionMorseDefiniteExteriorTransport

/-!
# Complete production ledger callbacks for definite Morse events

The center-to-circle calculation supplies the nontrivial class of the literal
chronological minimum and maximum parameters.  Composing that calculation with
the exterior-capture transport removes the former explicit `hclass` input from
the production ledger API.  After the event sign and index are fixed, the only
remaining geometric input is the appropriate chronological exterior capture.
-/

set_option autoImplicit false

noncomputable section

open Set

namespace Submission

variable {a : ℕ}
variable {X₀ X₁ : FramedLevelSet (a + 2)}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {C : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-! ## Automatic class of the chronological local circles -/

/-- The actual born-circle parameter chosen by the chronological production
package has stable frame class one. -/
theorem chronologicalMinimumLocalParam_frame_class_one
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .minimum) :
    loopClassZ2
        (D.chronologicalMinimumLocalParam t ht hindex).paramFrameLoop
        (D.chronologicalMinimumLocalParam t ht hindex).paramFrameLoop_closed =
      1 := by
  exact StandardMorseEventAt.EmbeddedShrink.minimumSimpleClosedOrbitParam_frame_class_one
      (D.chronologicalEventEmbeddedShrink t ht)
      hindex
      (D.chronologicalWindowRadius t ht)
      (D.chronologicalWindowRadius_pos t ht)
      (D.chronologicalWindowRadius_lt_embedded t ht)
      (D.chronologicalAfterTime_regular t ht)
      (D.chronologicalMinimumLocalField t ht)

/-- The actual pre-death circle parameter chosen by the chronological
production package has stable frame class one. -/
theorem chronologicalMaximumLocalParam_frame_class_one
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .maximum) :
    loopClassZ2
        (D.chronologicalMaximumLocalParam t ht hindex).paramFrameLoop
        (D.chronologicalMaximumLocalParam t ht hindex).paramFrameLoop_closed =
      1 := by
  exact StandardMorseEventAt.EmbeddedShrink.maximumSimpleClosedOrbitParam_frame_class_one
      (D.chronologicalEventEmbeddedShrink t ht)
      hindex
      (D.chronologicalWindowRadius t ht)
      (D.chronologicalWindowRadius_pos t ht)
      (D.chronologicalWindowRadius_lt_embedded t ht)
      (D.chronologicalBeforeTime_regular t ht)
      (D.chronologicalMaximumLocalField t ht)

/-! ## Minimal capture-only ledger API -/

/-- A positive production minimum needs no separate local frame-class input:
the chronological exterior capture is the only remaining geometric contract. -/
def minimumPositiveLedgerMove
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .minimum)
    (H : D.ChronologicalMinimumExteriorFlowCapture
      t ht hpositive hindex) :
    PositiveEventLedgerMoveData D.signedOutput D.position t ht :=
  D.minimumPositiveLedgerMove_of_capture
    t ht hpositive hindex
    (D.chronologicalMinimumLocalParam_frame_class_one t ht hindex) H

/-- A positive production maximum likewise needs only its chronological
exterior capture after the event sign and index are fixed. -/
def maximumPositiveLedgerMove
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .maximum)
    (H : D.ChronologicalMaximumExteriorFlowCapture
      t ht hpositive hindex) :
    PositiveEventLedgerMoveData D.signedOutput D.position t ht :=
  D.maximumPositiveLedgerMove_of_capture
    t ht hpositive hindex
    (D.chronologicalMaximumLocalParam_frame_class_one t ht hindex) H

/-- Nonempty form of the complete minimum ledger callback. -/
theorem nonempty_minimumPositiveLedgerMove
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .minimum)
    (H : D.ChronologicalMinimumExteriorFlowCapture
      t ht hpositive hindex) :
    Nonempty (PositiveEventLedgerMoveData
      D.signedOutput D.position t ht) :=
  ⟨D.minimumPositiveLedgerMove t ht hpositive hindex H⟩

/-- Nonempty form of the complete maximum ledger callback. -/
theorem nonempty_maximumPositiveLedgerMove
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .maximum)
    (H : D.ChronologicalMaximumExteriorFlowCapture
      t ht hpositive hindex) :
    Nonempty (PositiveEventLedgerMoveData
      D.signedOutput D.position t ht) :=
  ⟨D.maximumPositiveLedgerMove t ht hpositive hindex H⟩

end ValueSeparatedSignedMorsePackage

end Submission
