import Mathlib
import Submission.SignedMorseEventTransport
import Submission.MorseInvariantAssembly
import Submission.MorsePositionExistence
import Submission.PositiveSheetFrameTransport

/-!
# Global signed Morse resolutions from sign-aware ledger moves

The local event kernel used by the current construction is asymmetric:

* a positive-labelled critical point supplies its actual index-correct move on
  the complete positive frame ledger, including the unchanged exterior tail;
* a negative-labelled critical point supplies a framed transport of the whole
  positive exterior family.

This file joins those two geometric outputs to the existing chronological
induction and packages the result in the `SignedMorseDeltaResolution` consumed
by the final cobordism invariant.  Thus later analytic modules only have to
construct the two sign-correct local data types; no second event bookkeeping
layer remains.
-/

noncomputable section

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

/-- A signed Morse perturbation resolved by the minimal, sign-correct local
event data: ledger moves on the positive sheet and exterior transport on the
negative sheet. -/
structure LedgerResolvedSignedMorsePerturbation
    (C : SignedFramedLevelCobordism S₀ S₁) where
  perturbation : SignedMorsePerturbation C
  position : MorsePosition perturbation.signedCobordism.cobordism
  positiveMoves : ∀ (t : ℝ) (ht : t ∈ position.eventTimes),
    position.eventCenter t ht ∈
        (perturbation.signedCobordism.labelMorsePosition position).positiveCenters →
      Nonempty
        (PositiveEventLedgerMoveData perturbation.signedCobordism position t ht)
  negativeTransports : ∀ (t : ℝ) (ht : t ∈ position.eventTimes),
    position.eventCenter t ht ∈
        (perturbation.signedCobordism.labelMorsePosition position).negativeCenters →
      Nonempty
        (NegativeEventPositiveExteriorTransportData
          perturbation.signedCobordism position t ht)

namespace LedgerResolvedSignedMorsePerturbation

variable {C : SignedFramedLevelCobordism S₀ S₁}

/-- Once the positive event moves have been constructed, the complete global
resolution has no further negative-event obligation: the positive sheet over
a negative-labelled bracket is transported by the already constructed
localized slab flow. -/
def of_positiveMoves
    (P : SignedMorsePerturbation C)
    (Q : MorsePosition P.signedCobordism.cobordism)
    (positiveMoves : ∀ (t : ℝ) (ht : t ∈ Q.eventTimes),
      Q.eventCenter t ht ∈
          (P.signedCobordism.labelMorsePosition Q).positiveCenters →
        Nonempty (PositiveEventLedgerMoveData P.signedCobordism Q t ht)) :
    LedgerResolvedSignedMorsePerturbation C where
  perturbation := P
  position := Q
  positiveMoves := positiveMoves
  negativeTransports := fun _t _ht hnegative =>
    NegativeEventPositiveExteriorTransportData.nonempty_of_negative_event hnegative

/-- Existence form of `of_positiveMoves`, convenient for the uniform global
cobordism invariant constructor. -/
theorem nonempty_of_positiveMoves
    (P : SignedMorsePerturbation C)
    (Q : MorsePosition P.signedCobordism.cobordism)
    (positiveMoves : ∀ (t : ℝ) (ht : t ∈ Q.eventTimes),
      Q.eventCenter t ht ∈
          (P.signedCobordism.labelMorsePosition Q).positiveCenters →
        Nonempty (PositiveEventLedgerMoveData P.signedCobordism Q t ht)) :
    Nonempty (LedgerResolvedSignedMorsePerturbation C) :=
  ⟨of_positiveMoves P Q positiveMoves⟩

/-- The two sign-aware local constructors give every chronological crossing. -/
theorem eventDeltaCrossings (R : LedgerResolvedSignedMorsePerturbation C) :
    R.position.EventDeltaCrossings :=
  R.position.eventDeltaCrossings_of_labeledLedgerMoves
    R.positiveMoves R.negativeTransports

/-- Package a ledger-resolved perturbation in the common global resolution
interface. -/
def toDeltaResolution (R : LedgerResolvedSignedMorsePerturbation C)
    (hn : 2 ≤ n) : SignedMorseDeltaResolution C hn where
  perturbation := R.perturbation
  position := R.position
  crossings := R.eventDeltaCrossings

/-- The actual endpoint invariant follows from the finite event schedule. -/
theorem endpoint_positiveDelta_eq
    (R : LedgerResolvedSignedMorsePerturbation C) :
    S₀.positiveDelta = S₁.positiveDelta :=
  R.position.endpoint_positiveDelta_eq_of_labeledLedgerMoves
    R.positiveMoves R.negativeTransports

end LedgerResolvedSignedMorsePerturbation

/-- Uniform existence of sign-aware ledger resolutions supplies exactly the
global invariant used by the bridge classification. -/
theorem signedCobordismDeltaInvariant_of_ledgerResolutions (hn : 2 ≤ n)
    (resolve : ∀ {X Y : FramedLevelSet n}
      (S : FiberSign X) (T : FiberSign Y)
      (C : SignedFramedLevelCobordism S T),
      Nonempty (LedgerResolvedSignedMorsePerturbation C)) :
    SignedCobordismDeltaInvariant n :=
  signedCobordismDeltaInvariant_of_morseResolutions hn fun S T C => by
    obtain ⟨R⟩ := resolve S T C
    exact ⟨R.toDeltaResolution hn⟩

/-- The global signed-delta invariant now depends only on the actual positive
minimum/saddle/maximum event construction.  Morse position exists for every
signed cobordism, while every negative event is discharged by positive-sheet
slab transport in `of_positiveMoves`. -/
theorem signedCobordismDeltaInvariant_of_positiveLedgerMoves (hn : 2 ≤ n)
    (positive : ∀ {X Y : FramedLevelSet n}
      {S : FiberSign X} {T : FiberSign Y}
      (C : SignedFramedLevelCobordism S T)
      (P : SignedMorsePerturbation C)
      (Q : MorsePosition P.signedCobordism.cobordism)
      (t : ℝ) (ht : t ∈ Q.eventTimes),
      Q.eventCenter t ht ∈
          (P.signedCobordism.labelMorsePosition Q).positiveCenters →
        Nonempty (PositiveEventLedgerMoveData P.signedCobordism Q t ht)) :
    SignedCobordismDeltaInvariant n :=
  signedCobordismDeltaInvariant_of_ledgerResolutions hn fun S T C => by
    obtain ⟨P, hP⟩ := exists_labeledMorsePosition C
    obtain ⟨Q⟩ := hP
    exact LedgerResolvedSignedMorsePerturbation.nonempty_of_positiveMoves
      P Q.position (positive C P Q.position)

end Submission
