import Mathlib
import Submission.ConcreteConfigurationBridgeCobordismTrace
import Submission.ConcreteConfigurationCanonicalRematching
import Submission.ConcreteZeroPairCassiniFrameLedger
import Submission.SameFiberStraightLineComparison
import Submission.PTTwoSheetSplice

/-!
# Concrete connectors for cobordism-spliced bridge traces

`ConcreteConfigurationBridgeCobordismTrace.CobordismTrace` replaces literal
equality of adjacent compact presentations by an actual signed cobordism.
This file collects the already-constructed sources of precisely those
connectors.

The key observation is that `LocalHeadEventData` already contains both sides
of every required splice.  Its source normalization enters an exact compact
head, while the reverse of its target normalization exits that head.  Hence
two consecutive local-head data produce their adjacency connector by plain
composition; no equality of defining maps is needed.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission

/-! ## A short name for the categorical endpoint contract -/

abbrev SignedConnector {n : ℕ} {X Y : FramedLevelSet n}
    (S : FiberSign X) (T : FiberSign Y) :=
  Nonempty (SignedFramedLevelCobordism S T)

namespace SignedConnector

variable {n : ℕ}
variable {X₀ X₁ X₂ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {S₂ : FiberSign X₂}

/-- An already-constructed signed cobordism is a connector. -/
theorem ofCobordism (C : SignedFramedLevelCobordism S₀ S₁) :
    SignedConnector S₀ S₁ :=
  ⟨C⟩

/-- Identity connector. -/
theorem refl (S : FiberSign X₀) : SignedConnector S S :=
  SignedFramedLevelCobordism.nonempty_refl S

/-- Reverse a connector. -/
theorem symm (C : SignedConnector S₀ S₁) : SignedConnector S₁ S₀ :=
  SignedFramedLevelCobordism.nonempty_symm C

/-- Compose connectors. -/
theorem trans (C₀₁ : SignedConnector S₀ S₁)
    (C₁₂ : SignedConnector S₁ S₂) : SignedConnector S₀ S₂ :=
  SignedFramedLevelCobordism.nonempty_trans C₀₁ C₁₂

/-- A common-fiber defining-map homotopy followed by sign interpolation is
an actual connector to the prescribed target label. -/
theorem ofDefiningMapHomotopy
    (D : DefiningMapHomotopy X₀ X₁)
    (S : FiberSign X₀) (T : FiberSign X₁)
    (hpos : ∀ x ∈ X₁.fiber,
      (0 < S.restrict D.fiber_subset x ↔ 0 < T x)) :
    SignedConnector S T :=
  ⟨signedEndpointConnectorOfDefiningMapHomotopy D S T hpos⟩

/-- Ambient motion, common-fiber frame homotopy, and sign interpolation are
already packaged as a concrete connector by `NormalizationData`. -/
theorem ofNormalization
    (D : ConcreteConfigurationMorseReduction.NormalizationData S₀ S₁) :
    SignedConnector S₀ S₁ :=
  D.nonempty_cobordism

end SignedConnector

/-! ## Placement and gauge connectors -/

namespace ConcreteConfigurationConfigure

variable {m : ℕ} {X : FramedLevelSet (m + 2)}
variable (P : ComponentPlacementData m X)

/-- Canonical component placement, in connector form. -/
theorem ComponentPlacementData.connector (S : FiberSign X) :
    SignedConnector S (P.endpointSign S) :=
  ⟨P.signedCobordism S⟩

variable (G : FrameGaugeData m P)

/-- The placed common-fiber gauge, in connector form. -/
theorem FrameGaugeData.connector (S : FiberSign X) :
    SignedConnector (P.endpointSign S) (G.endpointSign S) :=
  ⟨G.signedCobordism S⟩

/-- Placement followed by its frame gauge is one actual connector. -/
theorem FrameGaugeData.placementConnector (S : FiberSign X) :
    SignedConnector S (G.endpointSign S) :=
  SignedConnector.trans
    (ComponentPlacementData.connector P S)
    ⟨G.signedCobordism S⟩

end ConcreteConfigurationConfigure

namespace ConcreteConfigurationCanonicalRematching.PlacedNormalization

variable {m : ℕ}
variable {X₀ X₁ : FramedLevelSet (m + 2)}
variable {P₀ : ConcreteConfigurationConfigure.ComponentPlacementData m X₀}
variable {P₁ : ConcreteConfigurationConfigure.ComponentPlacementData m X₁}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {L : LedgerMatch m S₀ S₁}

/-- Affine canonical-slot rematching plus its common-fiber normalization is
an actual connector between the two placed endpoints. -/
theorem CommonFiberData.connector
    (D : CommonFiberData m P₀ P₁ S₀ S₁ L) :
    SignedConnector (P₀.endpointSign S₀) (P₁.endpointSign S₁) :=
  D.nonempty_cobordism

end ConcreteConfigurationCanonicalRematching.PlacedNormalization

/-! ## The concrete compactified Cassini connector -/

namespace ConcreteZeroPairCassiniFrameLedger

variable {m : ℕ} {hm : 0 < m}
variable {Y₀ Y₁ : FramedLevelSet (m + 2)}
variable {T₀ : FiberSign Y₀} {T₁ : FiberSign Y₁}
variable {D : PTTransverseHomotopyData T₀ T₁}

/-- The two endpoint-stability connectors and the transverse PT middle splice
to an actual connector between the explicit polynomial Cassini endpoints.
This is useful independently of the stronger spatial-flat model packaging. -/
theorem compactifiedCassiniConnector
    (K : CassiniPTEndpointStability m hm T₀ T₁ D) :
    SignedConnector
      (FiberSign.allPositive (ConcreteZeroPairCassiniTwist.sourceFLS m hm))
      (FiberSign.allPositive (ConcreteZeroPairCassiniTwist.targetFLS m hm)) :=
  SignedConnector.trans ⟨K.sourceConnector⟩
    (SignedConnector.trans
      ⟨D.toSignedFramedLevelCobordism⟩
      (SignedConnector.symm ⟨K.targetConnector⟩))

end ConcreteZeroPairCassiniFrameLedger

/-! ## Flat packages for exact compact-head endpoints -/

namespace ConcreteConfigurationMorseReduction.SpatiallyFlatHeadMove

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}

/-- Package the source endpoint of a spatially flat head as a flat signed
configuration. -/
def sourceFlat (M : SpatiallyFlatHeadMove n c) :
    FlatSignedConfiguration n c where
  X := M.sourceX
  sign := M.sourceSign
  center := M.center
  radius := M.radius
  radius_nonneg := M.radius_nonneg
  flatOutside := M.flatOutside.flatOutside_source

/-- Package the target endpoint of a spatially flat head as a flat signed
configuration. -/
def targetFlat (M : SpatiallyFlatHeadMove n c) :
    FlatSignedConfiguration n c where
  X := M.targetX
  sign := M.targetSign
  center := M.center
  radius := M.radius
  radius_nonneg := M.radius_nonneg
  flatOutside := M.flatOutside.flatOutside_target

/-- The exact source-with-tail presentation, now carrying a reusable flatness
certificate. -/
def sourceWithTailFlat (M : SpatiallyFlatHeadMove n c)
    (A : FlatSignedConfiguration n c) : FlatSignedConfiguration n c :=
  FlatSignedConfiguration.juxtapose M.background_ne_zero M.sourceFlat
    (M.placedTail A) (M.separated_placedTail A)

/-- Target counterpart of `sourceWithTailFlat`. -/
def targetWithTailFlat (M : SpatiallyFlatHeadMove n c)
    (A : FlatSignedConfiguration n c) : FlatSignedConfiguration n c :=
  FlatSignedConfiguration.juxtapose M.background_ne_zero M.targetFlat
    (M.placedTail A) (M.separated_placedTail A)

@[simp] theorem sourceWithTailFlat_sign (M : SpatiallyFlatHeadMove n c)
    (A : FlatSignedConfiguration n c) :
    (M.sourceWithTailFlat A).sign = M.sourceWithTailSign A :=
  rfl

@[simp] theorem targetWithTailFlat_sign (M : SpatiallyFlatHeadMove n c)
    (A : FlatSignedConfiguration n c) :
    (M.targetWithTailFlat A).sign = M.targetWithTailSign A :=
  rfl

end ConcreteConfigurationMorseReduction.SpatiallyFlatHeadMove

/-! ## Local-head entry, exit, and adjacency connectors -/

namespace ConcreteConfigurationMorseReduction.LocalHeadEventData

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)}
variable {X₀ X₁ X₂ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {S₂ : FiberSign X₂}
variable {M₀ M₁ : SpatiallyFlatHeadMove n c}

/-- Enter the exact compact source from the ambient state recorded by one
local-head datum. -/
theorem entryConnector (D : LocalHeadEventData S₀ S₁ M₀) :
    SignedConnector S₀ (M₀.sourceWithTailSign D.tail) :=
  D.sourceNormalization.toNormalizationData.nonempty_cobordism

/-- Exit the exact compact target toward the datum's prescribed next state.
The orientation is the reverse of `targetNormalization`. -/
theorem exitConnector (D : LocalHeadEventData S₀ S₁ M₀) :
    SignedConnector (M₀.targetWithTailSign D.tail) S₁ :=
  SignedConnector.symm
    D.targetNormalization.toNormalizationData.nonempty_cobordism

/-- The actual adjacency splice between two consecutive compact heads.
It exits the first exact target and enters the second exact source. -/
theorem adjacencyConnector
    (D₀ : LocalHeadEventData S₀ S₁ M₀)
    (D₁ : LocalHeadEventData S₁ S₂ M₁) :
    SignedConnector (M₀.targetWithTailSign D₀.tail)
      (M₁.sourceWithTailSign D₁.tail) :=
  SignedConnector.trans D₀.exitConnector D₁.entryConnector

/-- Exit a compact head and continue through any already-built connector. -/
theorem exitThen
    (D : LocalHeadEventData S₀ S₁ M₀)
    {Y : FramedLevelSet n} {T : FiberSign Y}
    (C : SignedConnector S₁ T) :
    SignedConnector (M₀.targetWithTailSign D.tail) T :=
  SignedConnector.trans D.exitConnector C

end ConcreteConfigurationMorseReduction.LocalHeadEventData

/-! ## Constructors consumed directly by `CobordismTrace` -/

namespace ConcreteConfigurationBridgeCobordismTrace.CobordismTrace

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction

variable {m : ℕ} {Z : ZeroPairSaddleModel m}

/-- Prepend one local-head event.  Its target normalization supplies the
first half of the connector to the source of `next`. -/
def prependLocalHead
    (kind : CompactMoveKind)
    {X Y W Q : FramedLevelSet (m + 2)}
    {S : FiberSign X} {T : FiberSign Y} {U : FiberSign W}
    {V : FiberSign Q}
    (D : LocalHeadEventData S T (kind.model m Z))
    (toNext : SignedConnector T U)
    (next : CobordismTrace m Z U V) :
    CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign D.tail) V :=
  .step kind D.tail (D.exitThen toNext) next

/-- Prepend the first of two adjacent local-head data.  The connector is
generated entirely from their existing endpoint normalizations. -/
def prependAdjacentLocalHeads
    (kind₀ kind₁ : CompactMoveKind)
    {X₀ X₁ X₂ W : FramedLevelSet (m + 2)}
    {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
    {S₂ : FiberSign X₂} {T : FiberSign W}
    (D₀ : LocalHeadEventData S₀ S₁ (kind₀.model m Z))
    (D₁ : LocalHeadEventData S₁ S₂ (kind₁.model m Z))
    (next : CobordismTrace m Z
      ((kind₁.model m Z).sourceWithTailSign D₁.tail) T) :
    CobordismTrace m Z
      ((kind₀.model m Z).sourceWithTailSign D₀.tail) T :=
  .step kind₀ D₀.tail (D₀.adjacencyConnector D₁) next

/-- A final compact head can splice directly to a prescribed terminal label.
The local exit normalization is composed with the supplied terminal
connector, and the trace then ends by reflexivity. -/
def singletonLocalHead
    (kind : CompactMoveKind)
    {X Y W : FramedLevelSet (m + 2)}
    {S : FiberSign X} {T : FiberSign Y} {U : FiberSign W}
    (D : LocalHeadEventData S T (kind.model m Z))
    (finish : SignedConnector T U) :
    CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign D.tail) U :=
  .step kind D.tail (D.exitThen finish) (.refl U)

end ConcreteConfigurationBridgeCobordismTrace.CobordismTrace

/-! ## Plan and bridge-entry constructors -/

namespace ConcreteConfigurationBridgeCobordismTrace.Plan

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction

variable {m : ℕ} {Z : ZeroPairSaddleModel m}
variable {P N : MorseLedger}

/-- Package a trace beginning at an exact compact head as a spatially flat
plan.  `sourceWithTailFlat` supplies the flatness certificate whose sign is
definitionally the trace's source sign. -/
def ofLocalHeadTrace
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m P.delta).sign) :
    Plan m Z P N where
  source := (kind.model m Z).sourceWithTailFlat tail
  trace := by
    rw [SpatiallyFlatHeadMove.sourceWithTailFlat_sign]
    exact trace

end ConcreteConfigurationBridgeCobordismTrace.Plan

namespace ConcreteConfigurationBridgeCobordismTrace.Data

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}

/-- Direct bridge entry through the simultaneous background/frame gauge and
the source normalization of the first local head.  The caller supplies only
the remaining trace from that exact head source; no equality between the
gauge endpoint and the first compact presentation is requested. -/
def ofCanonicalGaugeAndLocalHeadTrace
    (V : TamedField B.fls)
    (L : V.OrbitIndex → SmoothCartesianSOLoop (m + 2))
    (N : ∀ O : V.OrbitIndex, (L O).NullGaugeData)
    (G : BridgeCompactBackgroundGauge.Data
      (-B.y) (compactBackground m))
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (D : LocalHeadEventData
      (BridgeCanonicalGaugeComposition.targetFlat
        V L N G B.flatSignedConfiguration).sign
      T (kind.model m Z))
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign D.tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    Data m B := by
  let P : Plan m Z
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign) :=
    Plan.ofLocalHeadTrace kind D.tail trace
  apply ofCanonicalGaugeAndConnector V L N G Z P
  change SignedConnector
    (BridgeCanonicalGaugeComposition.targetFlat
      V L N G B.flatSignedConfiguration).sign
    ((kind.model m Z).sourceWithTailFlat D.tail).sign
  rw [SpatiallyFlatHeadMove.sourceWithTailFlat_sign]
  exact D.entryConnector

end ConcreteConfigurationBridgeCobordismTrace.Data

end Submission
