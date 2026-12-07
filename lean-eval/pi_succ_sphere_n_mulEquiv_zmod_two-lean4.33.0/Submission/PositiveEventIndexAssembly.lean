import Mathlib
import Submission.SignedMorseLedgerResolution

/-!
# Assemble positive Morse-event moves by index

The local geometric constructions for minima, saddles, and maxima are
necessarily different, while the global Morse induction consumes one uniform
`PositiveEventLedgerMoveData` family.  This file performs the exhaustive
three-way split on `MorseIndexTwo` once.  Consequently the production
invariant can be closed as soon as the three actual local builders are
available; no further chronological or sign bookkeeping remains.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

variable {n : ℕ}

/-- Exhaust the actual event index and select the corresponding positive-sheet
ledger move.  Sign-specific geometric hypotheses have already been used by
the three specialized branch terms supplied here. -/
theorem nonempty_positiveEventLedgerMove_of_index
    {X Y : FramedLevelSet n} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (P : SignedMorsePerturbation C)
    (Q : MorsePosition P.signedCobordism.cobordism)
    (t : ℝ) (ht : t ∈ Q.eventTimes)
    (minimum :
      (Q.eventModel t ht).index = .minimum →
        Nonempty
          (PositiveEventLedgerMoveData P.signedCobordism Q t ht))
    (saddle :
      (Q.eventModel t ht).index = .saddle →
        Nonempty
          (PositiveEventLedgerMoveData P.signedCobordism Q t ht))
    (maximum :
      (Q.eventModel t ht).index = .maximum →
        Nonempty
          (PositiveEventLedgerMoveData P.signedCobordism Q t ht)) :
    Nonempty (PositiveEventLedgerMoveData P.signedCobordism Q t ht) := by
  cases hindex : (Q.eventModel t ht).index with
  | minimum => exact minimum hindex
  | saddle => exact saddle hindex
  | maximum => exact maximum hindex

/-- The final global invariant, reduced exactly to the three actual positive
local Morse-event builders.  Morse position, negative-sheet transport, event
ordering, and endpoint comparison are all supplied by the existing global
assembly theorem. -/
theorem signedCobordismDeltaInvariant_of_indexedPositiveLedgerMoves
    (hn : 2 ≤ n)
    (minimum : ∀ {X Y : FramedLevelSet n}
      {S : FiberSign X} {T : FiberSign Y}
      (C : SignedFramedLevelCobordism S T)
      (P : SignedMorsePerturbation C)
      (Q : MorsePosition P.signedCobordism.cobordism)
      (t : ℝ) (ht : t ∈ Q.eventTimes),
      Q.eventCenter t ht ∈
          (P.signedCobordism.labelMorsePosition Q).positiveCenters →
      (Q.eventModel t ht).index = .minimum →
        Nonempty
          (PositiveEventLedgerMoveData P.signedCobordism Q t ht))
    (saddle : ∀ {X Y : FramedLevelSet n}
      {S : FiberSign X} {T : FiberSign Y}
      (C : SignedFramedLevelCobordism S T)
      (P : SignedMorsePerturbation C)
      (Q : MorsePosition P.signedCobordism.cobordism)
      (t : ℝ) (ht : t ∈ Q.eventTimes),
      Q.eventCenter t ht ∈
          (P.signedCobordism.labelMorsePosition Q).positiveCenters →
      (Q.eventModel t ht).index = .saddle →
        Nonempty
          (PositiveEventLedgerMoveData P.signedCobordism Q t ht))
    (maximum : ∀ {X Y : FramedLevelSet n}
      {S : FiberSign X} {T : FiberSign Y}
      (C : SignedFramedLevelCobordism S T)
      (P : SignedMorsePerturbation C)
      (Q : MorsePosition P.signedCobordism.cobordism)
      (t : ℝ) (ht : t ∈ Q.eventTimes),
      Q.eventCenter t ht ∈
          (P.signedCobordism.labelMorsePosition Q).positiveCenters →
      (Q.eventModel t ht).index = .maximum →
        Nonempty
          (PositiveEventLedgerMoveData P.signedCobordism Q t ht)) :
    SignedCobordismDeltaInvariant n :=
  signedCobordismDeltaInvariant_of_positiveLedgerMoves hn fun C P Q t ht hpositive =>
    nonempty_positiveEventLedgerMove_of_index C P Q t ht
      (minimum C P Q t ht hpositive)
      (saddle C P Q t ht hpositive)
      (maximum C P Q t ht hpositive)

end Submission
