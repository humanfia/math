import Mathlib
import Submission.BridgeDiagonalNormalization
import Submission.ConcreteConfigurationReducedGeometry

/-!
# Bridge-specific adapter for the concrete finite Morse reduction

The final classification theorem only normalizes signed fibers coming from
`BridgeData`.  It does not need a finite-reduction witness for every arbitrary
signed framed level set.  This file records that sharper interface.

For a bridge, the positive ledger delta is its northern delta.  Hence the
output of `ConcreteConfigurationMorseReduction.ReductionData` is definitionally
the concrete diagonal standard selected by `B.northDelta`, after rewriting the
ledger index.  A family of reduction witnesses indexed only by bridges
therefore supplies `BridgeDiagonalNormalizationData` directly, without first
constructing the much stronger all-presentations `ConfigurationReductionKit`.
-/

set_option autoImplicit false

noncomputable section

namespace Submission
namespace ConcreteConfigurationBridgeReduction

variable (m : ℕ)

/-- The finite-reduction datum needed for one bridge presentation, with the
already automatic component placement and identity frame gauge installed. -/
abbrev Data (h3 : 3 ≤ m + 2) {z : StableSpherePi (m + 2)}
    (B : BridgeData (m + 2) z) :=
  ConcreteConfigurationMorseReduction.ReductionData m B.fiberSign
    (ConcreteConfigurationConfigure.componentPlacementData m h3)
    (ConcreteConfigurationReducedGeometry.identityFrameGaugeData m
      (ConcreteConfigurationConfigure.componentPlacementData m h3))

namespace Data

variable {m : ℕ} {h3 : 3 ≤ m + 2}
variable {z : StableSpherePi (m + 2)} {B : BridgeData (m + 2) z}

/-- A bridge-indexed finite reduction already lands in the exact diagonal
standard selected by the bridge's northern delta. -/
theorem nonempty_normalize (D : Data m h3 B) :
    Nonempty
      (SignedFramedLevelCobordism B.fiberSign
        (DiagonalStandardConfiguration.standard m B.northDelta).sign) := by
  have hconfigure :=
    (ConcreteConfigurationReducedGeometry.geometryOfReduction
      m h3 B.fiberSign D).nonempty_configureCobordism
  have hindex :
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign).delta =
        B.northDelta := by
    calc
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign).delta =
          B.fiberSign.positiveDelta :=
        (ConcreteConfigurationConfigure.positiveDelta_eq_positiveLedger_delta
          m B.fiberSign).symm
      _ = B.northDelta := B.northDelta_eq_positiveDelta.symm
  change Nonempty
    (SignedFramedLevelCobordism B.fiberSign
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) at hconfigure
  rw [hindex] at hconfigure
  exact hconfigure

end Data

/-- Under global signed-cobordism invariance, any witness accepted by the
current diagonal reducer forces the source's negative and positive deltas to
agree.  Thus asking for this datum for every arbitrary signed presentation is
strictly stronger than the bridge-only normalization needed downstream. -/
theorem negativeDelta_eq_positiveDelta_of_reduction
    (I : SignedCobordismDeltaInvariant (m + 2))
    {X : FramedLevelSet (m + 2)} (S : FiberSign X)
    {P : ConcreteConfigurationConfigure.ComponentPlacementData m X}
    {G : ConcreteConfigurationConfigure.FrameGaugeData m P}
    (D : ConcreteConfigurationMorseReduction.ReductionData m S P G) :
    S.negativeDelta = S.positiveDelta := by
  let PL := ConcreteConfigurationConfigure.positiveLedger m S
  let NL := ConcreteConfigurationConfigure.negativeLedger m S
  have hcob := D.toGeometry.nonempty_configureCobordism
  have hneg := I.eq_of_nonempty S.neg
    (ConcreteConfigurationMoveKit.configSign m PL NL).neg
    (SignedFramedLevelCobordism.nonempty_neg hcob)
  change S.negativeDelta =
    (ConcreteConfigurationMoveKit.configSign m PL NL).negativeDelta at hneg
  calc
    S.negativeDelta =
        (ConcreteConfigurationMoveKit.configSign m PL NL).negativeDelta := hneg
    _ = PL.delta := by
      exact DiagonalStandardConfiguration.standard_negativeDelta m I PL.delta
    _ = S.positiveDelta :=
      (ConcreteConfigurationConfigure.positiveDelta_eq_positiveLedger_delta
        m S).symm

/-- A bridge-only family of concrete finite reductions is sufficient for the
sharp two-standard normalization contract consumed by the final theorem. -/
def toBridgeDiagonalNormalizationData
    (h3 : 3 ≤ m + 2)
    (supply : ∀ {z : StableSpherePi (m + 2)}
      (B : BridgeData (m + 2) z), Nonempty (Data m h3 B)) :
    BridgeDiagonalNormalizationData (m + 2) where
  standardX d := (DiagonalStandardConfiguration.standard m d).X
  standardSign d := (DiagonalStandardConfiguration.standard m d).sign
  normalize B := (supply B).some.nonempty_normalize

end ConcreteConfigurationBridgeReduction
end Submission
