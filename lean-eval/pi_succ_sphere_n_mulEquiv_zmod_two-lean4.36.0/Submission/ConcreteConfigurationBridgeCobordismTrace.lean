import Mathlib
import Submission.BridgeCanonicalGaugeComposition
import Submission.ConcreteConfigurationBridgeExactReduction
import Submission.ProductionFinalExactAutomaticDefinite

/-!
# Cobordism-spliced compact traces for bridge normalization

`ConcreteConfigurationBridgeExactReduction.ExactCompactTrace` is a useful
special case, but its dependent indices require the target presentation of
one compact head move to be *definitionally* the source presentation of the
next move.  The final bridge argument never uses that presentation equality:
it only composes signed framed cobordisms.

This file records the corresponding sharp compositional interface.  Between
two compact head moves one may insert any already-constructed signed framed
cobordism.  In particular, ambient placement, affine rematching, background
gauges, and finite canonical frame gauges can be used directly, without first
turning their endpoint into a literal equality of defining maps.

Every datum below still yields an actual signed cobordism to the same concrete
diagonal standard, so no geometric conclusion is weakened.  Exact traces map
into this interface by inserting identity connectors.
-/

set_option autoImplicit false

noncomputable section

namespace Submission
namespace ConcreteConfigurationBridgeCobordismTrace

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction

variable (m : ℕ)

/-- A linear compact-event trace whose adjacent literal presentations may be
joined by an actual signed framed cobordism.  This is the categorical version
of `ExactCompactTrace`: equality of objects is replaced by a morphism. -/
inductive CobordismTrace (Z : ZeroPairSaddleModel m) :
    {X Y : FramedLevelSet (m + 2)} →
      FiberSign X → FiberSign Y → Type
  | refl {X : FramedLevelSet (m + 2)} (S : FiberSign X) :
      CobordismTrace Z S S
  | step (kind : CompactMoveKind)
      (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
      {Y W : FramedLevelSet (m + 2)}
      {S : FiberSign Y} {T : FiberSign W}
      (connector : Nonempty (SignedFramedLevelCobordism
        ((kind.model m Z).targetWithTailSign tail) S))
      (next : CobordismTrace Z S T) :
      CobordismTrace Z
        ((kind.model m Z).sourceWithTailSign tail) T

namespace CobordismTrace

variable {m : ℕ} {Z : ZeroPairSaddleModel m}
variable {X Y : FramedLevelSet (m + 2)}
variable {S : FiberSign X} {T : FiberSign Y}

/-- Realize a spliced trace by running each compact head event and composing
the supplied connector before continuing with the tail trace. -/
theorem nonempty_cobordism (D : CobordismTrace m Z S T) :
    Nonempty (SignedFramedLevelCobordism S T) := by
  induction D with
  | refl S =>
      exact SignedFramedLevelCobordism.nonempty_refl S
  | @step kind tail Y W S T connector next ih =>
      exact SignedFramedLevelCobordism.nonempty_trans
        ((kind.model m Z).nonempty_withTail tail)
        (SignedFramedLevelCobordism.nonempty_trans connector ih)

/-- An exact trace is the special case with identity connectors. -/
def ofExact (D : ExactCompactTrace m Z S T) :
    CobordismTrace m Z S T := by
  induction D with
  | refl S =>
      exact .refl S
  | @step kind tail Y T next ih =>
      exact .step kind tail
        (SignedFramedLevelCobordism.nonempty_refl
          ((kind.model m Z).targetWithTailSign tail)) ih

end CobordismTrace

/-- A deterministic compact reduction whose successive local models are
spliced by actual cobordisms rather than literal endpoint equality. -/
structure Plan (Z : ZeroPairSaddleModel m) (P N : MorseLedger) where
  source : FlatSignedConfiguration (m + 2) (compactBackground m)
  trace : CobordismTrace m Z source.sign
    (DiagonalStandardConfiguration.standard m P.delta).sign

namespace Plan

variable {m : ℕ} {Z : ZeroPairSaddleModel m} {P N : MorseLedger}

/-- A spliced plan directly realizes normalization to the diagonal standard. -/
theorem nonempty_toDiagonal (D : Plan m Z P N) :
    Nonempty (SignedFramedLevelCobordism D.source.sign
      (DiagonalStandardConfiguration.standard m P.delta).sign) :=
  D.trace.nonempty_cobordism

/-- Forget the unnecessary definitional endpoint equalities of an exact plan. -/
def ofExact (D : DeterministicPlan m Z P N) : Plan m Z P N where
  source := D.source
  trace := CobordismTrace.ofExact D.trace

end Plan

/-- Bridge normalization through a compact-event plan with cobordism splices.

`initial` can be filled by the already-constructed bridge background gauge,
canonical placement/rematching, and finite frame gauges.  Those constructions
need only end at `plan.source` up to signed cobordism; no equality of defining
maps is demanded. -/
structure Data {z : StableSpherePi (m + 2)}
    (B : BridgeData (m + 2) z) where
  zeroPairSaddle : ZeroPairSaddleModel m
  plan : Plan m zeroPairSaddle
    (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
    (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)
  initial : Nonempty
    (SignedFramedLevelCobordism B.fiberSign plan.source.sign)

namespace Data

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}

/-- Feed the constructed simultaneous bridge-background/canonical-frame gauge
directly into the compositional interface.  The only remaining bridge-side
input is an actual cobordism from that gauge endpoint to the chosen compact
plan source; no equality of the two endpoint defining maps is required. -/
def ofCanonicalGaugeAndConnector
    (V : TamedField B.fls)
    (L : V.OrbitIndex → SmoothCartesianSOLoop (m + 2))
    (N : ∀ O : V.OrbitIndex, (L O).NullGaugeData)
    (G : BridgeCompactBackgroundGauge.Data
      (-B.y) (compactBackground m))
    (Z : ZeroPairSaddleModel m)
    (P : Plan m Z
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign))
    (connector : Nonempty (SignedFramedLevelCobordism
      (BridgeCanonicalGaugeComposition.targetFlat
        V L N G B.flatSignedConfiguration).sign
      P.source.sign)) :
    Data m B where
  zeroPairSaddle := Z
  plan := P
  initial := SignedFramedLevelCobordism.nonempty_trans
    ⟨BridgeCanonicalGaugeComposition.signedCobordism
      V L N G B.flatSignedConfiguration⟩ connector

/-- The initial connector and the spliced compact trace normalize a bridge to
the diagonal standard indexed by its northern delta. -/
theorem nonempty_normalize (D : Data m B) :
    Nonempty (SignedFramedLevelCobordism B.fiberSign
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

/-- Every exact-reduction datum is accepted by the weaker, compositional
interface. -/
def ofExact (D : ConcreteConfigurationBridgeExactReduction.Data m B) :
    Data m B where
  zeroPairSaddle := D.zeroPairSaddle
  plan := Plan.ofExact D.plan
  initial := D.initial

end Data

/-- A bridge-indexed supply of spliced compact plans supplies exactly the
normalizer consumed by the final inverse Pontryagin--Thom argument. -/
def toBridgeDiagonalNormalizationData
    (supply : ∀ {z : StableSpherePi (m + 2)}
      (B : BridgeData (m + 2) z), Nonempty (Data m B)) :
    BridgeDiagonalNormalizationData (m + 2) where
  standardX d := (DiagonalStandardConfiguration.standard m d).X
  standardSign d := (DiagonalStandardConfiguration.standard m d).sign
  normalize B := (supply B).some.nonempty_normalize

end ConcreteConfigurationBridgeCobordismTrace

/-- Final production wrapper using the compositional bridge trace.  Minimum
and maximum event kits remain automatic; callers provide only the saddle
geometry and bridge-indexed spliced reductions. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_saddleCobordismTraceBridgeSupplies
    {a : ℕ}
    (Ksaddle : ProductionMorseSaddleSupplies a)
    (Kbridge : ∀ {z : StableSpherePi (a + 2)}
      (B : BridgeData (a + 2) z),
        Nonempty (ConcreteConfigurationBridgeCobordismTrace.Data a B))
    (x : UnitSphere (EuclideanSpace ℝ (Fin (a + 3)))) :
    Nonempty
      (MulEquiv
        (HomotopyGroup.Pi (a + 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (a + 3))) 1) x)
        (Multiplicative (ZMod 2))) := by
  let K := productionMorseEventGeometryKit_of_saddleSupplies Ksaddle
  let N :=
    ConcreteConfigurationBridgeCobordismTrace.toBridgeDiagonalNormalizationData
      a Kbridge
  exact K.pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeNormalization N x

end Submission
