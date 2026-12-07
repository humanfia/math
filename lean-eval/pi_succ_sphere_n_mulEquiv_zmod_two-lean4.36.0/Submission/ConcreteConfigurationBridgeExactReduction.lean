import Mathlib
import Submission.BridgeDiagonalNormalization
import Submission.ConcreteConfigurationBridgeReduction
import Submission.ConcreteConfigurationExactEndpointAdapter

/-!
# A linear exact-endpoint reducer for bridge configurations

The general `CompactMoveKit` is deliberately generous: it asks for a state at
every pair of ledgers and for endpoint normalization after every possible
prefix.  A bridge normalization follows only one deterministic finite path.
This file records that smaller path directly.

An `ExactCompactTrace` is a linear chain made from the six compact head moves
used by the reducer.  Its dependent endpoint indices force the target of one
move to be literally the source of the next.  Every step is therefore filled
by `LocalHeadEventData.exact`; there is no relative-normalization field at an
intermediate node.

For a fixed ledger pair, `DeterministicPlan` starts at one spatially flat
configuration and ends literally at the diagonal standard.  The final
normalization is consequently `NormalizationData.refl`.  For a bridge, the
only normalization contract left by this interface is the initial connector
from the bridge fiber to that flat starting configuration.
-/

set_option autoImplicit false

noncomputable section

namespace Submission
namespace ConcreteConfigurationBridgeExactReduction

open ConcreteConfigurationMorseReduction

variable (m : ℕ)

/-- The finite menu of compact events used by the deterministic reducer. -/
inductive CompactMoveKind where
  | zeroSaddlePos
  | oneSaddlePos
  | deathPos
  | zeroSaddleNeg
  | oneSaddleNeg
  | deathNeg
  deriving DecidableEq

/-- Interpret a move tag as its concrete spatially flat head model. -/
def CompactMoveKind.model
    (Z : ZeroPairSaddleModel m) :
    CompactMoveKind →
      SpatiallyFlatHeadMove (m + 2) (compactBackground m)
  | .zeroSaddlePos => Z.positiveHeadMove
  | .oneSaddlePos => positiveOneSaddleModel m
  | .deathPos => positiveDeathModel m
  | .zeroSaddleNeg => Z.negativeHeadMove
  | .oneSaddleNeg => negativeOneSaddleModel m
  | .deathNeg => negativeDeathModel m

/-- A linear chain whose intermediate states are the literal compact-model
endpoints.  The type of `next` is the exact target of the preceding step, so
an arbitrary state family and all unused prefix cases disappear. -/
inductive ExactCompactTrace (Z : ZeroPairSaddleModel m) :
    {X Y : FramedLevelSet (m + 2)} →
      FiberSign X → FiberSign Y → Type
  | refl {X : FramedLevelSet (m + 2)} (S : FiberSign X) :
      ExactCompactTrace Z S S
  | step (kind : CompactMoveKind)
      (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
      {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
      (next : ExactCompactTrace Z
        ((kind.model m Z).targetWithTailSign tail) T) :
      ExactCompactTrace Z
        ((kind.model m Z).sourceWithTailSign tail) T

namespace ExactCompactTrace

variable {m : ℕ} {Z : ZeroPairSaddleModel m}
variable {X Y : FramedLevelSet (m + 2)}
variable {S : FiberSign X} {T : FiberSign Y}

/-- Every node in an exact trace uses the identity endpoint adapter. -/
def headData (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m)) :
    LocalHeadEventData
      ((kind.model m Z).sourceWithTailSign tail)
      ((kind.model m Z).targetWithTailSign tail)
      (kind.model m Z) :=
  LocalHeadEventData.exact (kind.model m Z) tail

/-- Compose the exact compact events in a linear trace. -/
theorem nonempty_cobordism (D : ExactCompactTrace m Z S T) :
    Nonempty (SignedFramedLevelCobordism S T) := by
  induction D with
  | refl S =>
      exact SignedFramedLevelCobordism.nonempty_refl S
  | @step kind tail Y T next ih =>
      exact SignedFramedLevelCobordism.nonempty_trans
        (headData (Z := Z) kind tail).nonempty_cobordism ih

end ExactCompactTrace

/-- The one deterministic path needed for a particular positive/negative
ledger pair.  Unlike `CompactMoveKit`, this has no global state function and
no fields for prefixes that the path does not visit. -/
structure DeterministicPlan (Z : ZeroPairSaddleModel m)
    (P N : MorseLedger) where
  source : FlatSignedConfiguration (m + 2) (compactBackground m)
  trace : ExactCompactTrace m Z source.sign
    (DiagonalStandardConfiguration.standard m P.delta).sign

namespace DeterministicPlan

variable {m : ℕ} {Z : ZeroPairSaddleModel m} {P N : MorseLedger}

/-- The terminal state is already the literal diagonal standard, so its
normalization datum is definitionally the identity. -/
def finalRefl (_D : DeterministicPlan m Z P N) :
    NormalizationData
      (DiagonalStandardConfiguration.standard m P.delta).sign
      (DiagonalStandardConfiguration.standard m P.delta).sign :=
  NormalizationData.refl _

/-- The exact trace followed by the automatic final identity normalization. -/
theorem nonempty_toDiagonal (D : DeterministicPlan m Z P N) :
    Nonempty
      (SignedFramedLevelCobordism D.source.sign
        (DiagonalStandardConfiguration.standard m P.delta).sign) :=
  SignedFramedLevelCobordism.nonempty_trans
    D.trace.nonempty_cobordism D.finalRefl.nonempty_cobordism

end DeterministicPlan

/-- Bridge-specific reduction data.  All intermediate endpoints and the final
endpoint are exact.  `initial` is the sole geometric normalization contract:
it connects the actual bridge fiber to the canonical flat source of its
deterministic compact-event plan.

Only existence of the signed cobordism is retained here.  Earlier versions
asked for the stronger `NormalizationData`, even though the downstream proof
immediately forgot its ambient-isotopy and defining-map-homotopy witnesses.
The weaker field is both sufficient and compositional: component placement,
local frame gauges, and any other already-constructed signed normalization can
now be chained without repackaging it as one global normalization datum. -/
structure Data {z : StableSpherePi (m + 2)}
    (B : BridgeData (m + 2) z) where
  zeroPairSaddle : ZeroPairSaddleModel m
  plan : DeterministicPlan m zeroPairSaddle
    (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
    (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)
  initial : Nonempty
    (SignedFramedLevelCobordism B.fiberSign plan.source.sign)

/-! ## Automatic component-placement prefix -/

/-- The unconditional canonical placement used for every bridge in dimension
at least three. -/
abbrev canonicalPlacement {z : StableSpherePi (m + 2)}
    (B : BridgeData (m + 2) z) (h3 : 3 ≤ m + 2) :
    ConcreteConfigurationConfigure.ComponentPlacementData m B.fls :=
  ConcreteConfigurationConfigure.componentPlacementData m h3

/-- Exact-reduction input after the already-proved global component-placement
stage.  This is the sharp remaining bridge contract: every orbit has already
been moved to its canonical disjoint round circle, so only the post-placement
component/frame matching into the first compact source and the exact event
trace remain. -/
structure PlacedData {z : StableSpherePi (m + 2)}
    (B : BridgeData (m + 2) z) (h3 : 3 ≤ m + 2) where
  zeroPairSaddle : ZeroPairSaddleModel m
  plan : DeterministicPlan m zeroPairSaddle
    (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
    (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)
  afterPlacement : Nonempty
    (SignedFramedLevelCobordism
      ((canonicalPlacement m B h3).endpointSign B.fiberSign)
      plan.source.sign)

namespace PlacedData

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z} {h3 : 3 ≤ m + 2}

/-- Prepend the canonical global orbit placement to a post-placement exact
reduction. -/
def toData (D : PlacedData m B h3) : Data m B where
  zeroPairSaddle := D.zeroPairSaddle
  plan := D.plan
  initial := SignedFramedLevelCobordism.nonempty_trans
    ⟨(canonicalPlacement m B h3).signedCobordism B.fiberSign⟩
    D.afterPlacement

end PlacedData

namespace Data

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}

/-- The single initial connector, the exact compact trace, and the final
identity normalization compose to the bridge's diagonal standard. -/
theorem nonempty_normalize (D : Data m B) :
    Nonempty
      (SignedFramedLevelCobordism B.fiberSign
        (DiagonalStandardConfiguration.standard m B.northDelta).sign) := by
  have hindex :
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign).delta =
        B.northDelta := by
    calc
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign).delta =
          B.fiberSign.positiveDelta :=
        (ConcreteConfigurationConfigure.positiveDelta_eq_positiveLedger_delta
          m B.fiberSign).symm
      _ = B.northDelta := B.northDelta_eq_positiveDelta.symm
  have h := SignedFramedLevelCobordism.nonempty_trans
    D.initial D.plan.nonempty_toDiagonal
  rw [hindex] at h
  exact h

end Data

/-- A bridge-indexed supply of linear exact plans is already the sharp
two-standard normalization input used by the final bridge theorem. -/
def toBridgeDiagonalNormalizationData
    (supply : ∀ {z : StableSpherePi (m + 2)}
      (B : BridgeData (m + 2) z), Nonempty (Data m B)) :
    BridgeDiagonalNormalizationData (m + 2) where
  standardX d := (DiagonalStandardConfiguration.standard m d).X
  standardSign d := (DiagonalStandardConfiguration.standard m d).sign
  normalize B := (supply B).some.nonempty_normalize

end ConcreteConfigurationBridgeExactReduction
end Submission
