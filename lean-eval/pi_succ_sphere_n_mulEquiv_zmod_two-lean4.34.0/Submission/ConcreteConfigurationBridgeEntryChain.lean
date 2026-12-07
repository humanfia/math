import Mathlib
import Submission.ConcreteConfigurationStraightLineAdmissibilityExistence
import Submission.BridgeCompactBackgroundGauge

/-!
# Legwise bridge entry through the background-gauge normal form

`ConcreteConfigurationStraightLineAdmissibilityExistence` showed that the raw
straight-line check between the finite discrepancy-gauge endpoint and the
placed literal first compact head is not directly dischargeable, and provided
chain constructors so that the sharp segment criterion can be applied legwise
through any intermediate same-fiber presentation.

This file interposes the natural intermediate: the **background-gauge normal
form** of the gauge endpoint.  The gauge endpoint's defining map plateaus at
the bridge's native background `-B.y`, whereas the placed first head plateaus
at `compactBackground m`.  The orientation-preserving codomain gauge of
`BridgeCompactBackgroundGauge` (positive rescale plus a smooth `SO`-path
rotation, joined to the identity) rotates the first value onto the second.

* **Leg 1 is fully constructed.**  `legOne` is the actual defining-map
  homotopy from the gauge endpoint to its harmonized normal form
  `harmonizedEndpoint`: post-composition by the smooth family of invertible
  codomain gauges keeps the zero fiber and regularity literally
  (`DefiningMapHomotopy.ofGauge`), and no antiparallelism or convex-combination
  hypothesis is involved because each slice differs from the endpoint by an
  invertible linear map continuously connected to the identity.

* **Leg 2 is reduced to one sharp residual.**  After harmonization both sides
  plateau at the same background `compactBackground m`
  (`harmonizedEndpoint_g_of_native`) and have the same canonical fiber
  (`placed_fiber_eq_harmonized_fiber` is a theorem).  The residual
  `HarmonizedSegmentData` carries exactly the two parameter-free analytic
  fields of the sharp segment criterion for the harmonized pair — never
  strictly antiparallel off the common fiber, interior convex combinations of
  the derivatives surjective on it — and nothing else
  (`ofComparisonData` / `toComparisonData` show sharpness).

* The constructors compose: `ofHarmonizedSegmentDataAndTrace` produces the
  complete bridge cobordism-trace data from the residual plus a compact trace,
  and the three-leg helpers (`nonempty_toFirstSource_of_chain₃`,
  `ofChainedHomotopies₃AndTrace`, `ofSegmentChain₃AndTrace`,
  `ofHarmonizedChainAndTrace`) allow the harmonized leg itself to be split
  through one more intermediate presentation without touching the existing
  entry modules.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace ConcreteConfigurationBridgeEntryChain

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction
open ConcreteConfigurationBridgeCobordismTrace
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeStraightLine
open ConcreteConfigurationStraightLineAdmissibilityExistence

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}
variable {Z : ZeroPairSaddleModel m}
variable {kind : CompactMoveKind}
variable {tail : FlatSignedConfiguration (m + 2) (compactBackground m)}

/-! ## The background-gauge normal form of the gauge endpoint -/

/-- Every bridge admits an orientation-preserving background gauge datum; a
canonical choice for downstream use. -/
def canonicalGaugeData (B : BridgeData (m + 2) z) :
    BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m) :=
  (BridgeCompactBackgroundGauge.nonempty_bridgeData B).some

/-- The background-gauge normal form of the finite discrepancy-gauge
endpoint: post-compose its defining map with the endpoint of the smooth
positive-scale-and-`SO`-rotation codomain gauge carrying `-B.y` to
`compactBackground m`. -/
def harmonizedEndpoint
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    FramedLevelSet (m + 2) :=
  FramedLevelSet.gaugeTransform
    (discrepancyHomotopy hm M F).toCobordism.X₁
    (G.gauge 1)
    (contDiff_gauge_slice G.gauge_smooth 1)
    (fun x => G.gauge_bijective 1 x)

variable {hm : 0 < m}
variable {M : SignedFramedOrbitEquiv
  (ConcreteConfigurationConfigure.field m : TamedField B.fls)
  (firstSourceField Z kind tail)
  B.fiberSign (firstSourceFlat Z kind tail).sign}
variable {F : M.ActualFrameLoopMatch}
variable {G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)}

@[simp] theorem harmonizedEndpoint_g
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (x : EuclideanSpace ℝ (Fin (m + 3))) :
    (harmonizedEndpoint hm M F G).g x =
      G.gauge 1 x ((discrepancyHomotopy hm M F).toCobordism.X₁.g x) :=
  rfl

/-- Harmonization is a codomain gauge, so it does not move the zero fiber. -/
theorem harmonizedEndpoint_fiber
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    (harmonizedEndpoint hm M F G).fiber =
      (discrepancyHomotopy hm M F).toCobordism.X₁.fiber :=
  FramedLevelSet.gaugeTransform_fiber
    (discrepancyHomotopy hm M F).toCobordism.X₁
    (G.gauge 1)
    (contDiff_gauge_slice G.gauge_smooth 1)
    (fun x => G.gauge_bijective 1 x)

/-- Wherever the gauge endpoint takes its native plateau value `-B.y`, the
harmonized normal form takes the compact-model background literally: the
backgrounds have been made equal, which is what enables the sharp segment
criterion for the remaining leg. -/
theorem harmonizedEndpoint_g_of_native
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    {x : EuclideanSpace ℝ (Fin (m + 3))}
    (hx : (discrepancyHomotopy hm M F).toCobordism.X₁.g x = -B.y) :
    (harmonizedEndpoint hm M F G).g x = compactBackground m := by
  rw [harmonizedEndpoint_g, hx]
  exact G.gauge_one_apply_source x

/-- The harmonized fiber is the canonical placed fiber of the literal first
compact-head source; no geometric hypothesis is needed for this equation. -/
theorem placed_fiber_eq_harmonized_fiber
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    (firstSourcePlacement hm Z kind tail).endpointX.fiber =
      (harmonizedEndpoint hm M F G).fiber := by
  rw [harmonizedEndpoint_fiber]
  exact
    ConcreteConfigurationFirstHeadPlacedGaugeStraightLine.AlignedData.placed_fiber_eq_gauge_fiber
      (hm := hm) (M := M) (F := F)

/-! ## Leg 1: gauge endpoint to its harmonized normal form (constructed) -/

/-- **The first leg, fully constructed.**  The smooth family of invertible
codomain gauges (positive rescale times the `SO`-path rotation, starting at
the identity) is literally a common-fiber defining-map homotopy from the
finite discrepancy-gauge endpoint to its background-harmonized normal form. -/
def legOne
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    DefiningMapHomotopy
      (discrepancyHomotopy hm M F).toCobordism.X₁
      (harmonizedEndpoint hm M F G) :=
  G.homotopy (discrepancyHomotopy hm M F).toCobordism.X₁

/-! ## Leg 2: the sharp residual for the harmonized pair -/

/-- **The residual analytic hypothesis of the legwise entry.**  After
background harmonization the two presentations plateau at the same background
and share the canonical fiber, so exactly the two parameter-free fields of the
sharp segment criterion remain: the harmonized endpoint value and the placed
first-head value are never strictly antiparallel off the common fiber, and on
the fiber every interior convex combination of their derivatives is
surjective. -/
structure HarmonizedSegmentData
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    Prop where
  no_antiparallel : ∀ x ∉ (harmonizedEndpoint hm M F G).fiber,
    ∀ c : ℝ, c < 0 →
      (firstSourcePlacement hm Z kind tail).endpointX.g x ≠
        c • (harmonizedEndpoint hm M F G).g x
  convex_regular : ∀ s : ℝ, 0 < s → s < 1 →
    ∀ x ∈ (harmonizedEndpoint hm M F G).fiber,
      Function.Surjective
        ((1 - s) • fderiv ℝ (harmonizedEndpoint hm M F G).g x +
          s • fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g x)

namespace HarmonizedSegmentData

/-- The residual is a sharp segment certificate for the harmonized pair; the
common-fiber equation is already a theorem here. -/
theorem toComparisonData (D : HarmonizedSegmentData hm M F G) :
    SameFiberSegmentComparison.Data
      (harmonizedEndpoint hm M F G)
      (firstSourcePlacement hm Z kind tail).endpointX where
  fiber_eq := placed_fiber_eq_harmonized_fiber hm M F G
  no_antiparallel := D.no_antiparallel
  convex_regular := D.convex_regular

/-- Sharpness: nothing beyond the segment certificate is being asked. -/
theorem ofComparisonData
    (D : SameFiberSegmentComparison.Data
      (harmonizedEndpoint hm M F G)
      (firstSourcePlacement hm Z kind tail).endpointX) :
    HarmonizedSegmentData hm M F G :=
  ⟨D.no_antiparallel, D.convex_regular⟩

/-- An elementary sufficient criterion in the style of `AlignedData`:
nonnegative pointwise pairing of the harmonized values (available only after
harmonization, since the plateaus now agree) plus first-jet agreement on the
common fiber. -/
theorem ofPairingAndFirstJet
    (hpair : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      0 ≤ inner ℝ ((harmonizedEndpoint hm M F G).g x)
        ((firstSourcePlacement hm Z kind tail).endpointX.g x))
    (hjet : ∀ x ∈ (harmonizedEndpoint hm M F G).fiber,
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g x =
        fderiv ℝ (harmonizedEndpoint hm M F G).g x) :
    HarmonizedSegmentData hm M F G :=
  ofComparisonData
    (SameFiberSegmentComparison.Data.ofStraightLineComparison
      { fiber_eq := placed_fiber_eq_harmonized_fiber hm M F G
        pairing_nonneg := hpair
        firstJet_eq := hjet })

/-- **The second leg** produced by the residual: the affine family between the
harmonized endpoint and the placed literal first head, with exact endpoints. -/
def homotopy (D : HarmonizedSegmentData hm M F G) :
    DefiningMapHomotopy
      (harmonizedEndpoint hm M F G)
      (firstSourcePlacement hm Z kind tail).endpointX :=
  D.toComparisonData.homotopy

/-- The two legs chain into the complete gauge-endpoint-to-first-source
connector, with the sign pattern handled automatically. -/
theorem nonempty_toFirstSource (D : HarmonizedSegmentData hm M F G) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) :=
  nonempty_toFirstSource_of_chain hm M F
    (harmonizedEndpoint hm M F G) (legOne hm M F G) D.homotopy

end HarmonizedSegmentData

/-- **Complete bridge entry from the harmonized residual.**  Leg 1 is the
constructed background-gauge homotopy, leg 2 is the sharp segment certificate
for the harmonized pair, and the compact trace starts at the literal first
head. -/
def ofHarmonizedSegmentDataAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (D : HarmonizedSegmentData hm M F G)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B :=
  ofChainedHomotopiesAndTrace hm Z kind tail M F
    (harmonizedEndpoint hm M F G) (legOne hm M F G) D.homotopy trace

/-! ## Three-leg chains: splitting the harmonized leg further -/

/-- The bridge-entry connector from a three-leg chain of common-fiber
homotopies through any two intermediate presentations. -/
theorem nonempty_toFirstSource_of_chain₃
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (C₁ C₂ : FramedLevelSet (m + 2))
    (h₁ : DefiningMapHomotopy
      (discrepancyHomotopy hm M F).toCobordism.X₁ C₁)
    (h₂ : DefiningMapHomotopy C₁ C₂)
    (h₃ : DefiningMapHomotopy C₂
      (firstSourcePlacement hm Z kind tail).endpointX) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) := by
  refine SignedFramedLevelCobordism.nonempty_trans
    ⟨h₁.signedCobordism (gaugeEndpointSign hm M F)⟩
    (SignedFramedLevelCobordism.nonempty_trans
      ⟨h₂.signedCobordism
        ((gaugeEndpointSign hm M F).restrict h₁.fiber_subset)⟩
      (SignedFramedLevelCobordism.nonempty_trans
        ⟨h₃.signedCobordism
          (((gaugeEndpointSign hm M F).restrict h₁.fiber_subset).restrict
            h₂.fiber_subset)⟩
        (SignedFramedLevelCobordism.nonempty_trans
          ⟨signInterpolationCobordism
            ((((gaugeEndpointSign hm M F).restrict h₁.fiber_subset).restrict
                h₂.fiber_subset).restrict h₃.fiber_subset)
            ((firstSourcePlacement hm Z kind tail).endpointSign
              (firstSourceFlat Z kind tail).sign)
            ?_⟩
          (SignedFramedLevelCobordism.nonempty_symm
            ⟨(firstSourcePlacement hm Z kind tail).signedCobordism
              (firstSourceFlat Z kind tail).sign⟩))))
  intro x hx
  rw [(firstSourcePlacement hm Z kind tail).endpoint_fiber] at hx
  obtain ⟨P, hxP⟩ := Set.mem_iUnion.mp hx
  change 0 < gaugeEndpointSign hm M F x ↔ _
  exact
    ConcreteConfigurationFirstHeadPlacedGaugeEntry.PlacedGaugeHomotopy.gaugeEndpointSign_pos_iff_firstPlacement
      (B := B) (hm := hm) (M := M) (F := F) P hxP

/-- Complete bridge entry from a three-leg chain of common-fiber homotopies. -/
def ofChainedHomotopies₃AndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (C₁ C₂ : FramedLevelSet (m + 2))
    (h₁ : DefiningMapHomotopy
      (discrepancyHomotopy hm M F).toCobordism.X₁ C₁)
    (h₂ : DefiningMapHomotopy C₁ C₂)
    (h₃ : DefiningMapHomotopy C₂
      (firstSourcePlacement hm Z kind tail).endpointX)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B := by
  let P : ConcreteConfigurationBridgeCobordismTrace.Plan m Z
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign) :=
    ConcreteConfigurationBridgeCobordismTrace.Plan.ofLocalHeadTrace
      kind tail trace
  refine
    { zeroPairSaddle := Z
      plan := P
      initial := ?_ }
  exact SignedFramedLevelCobordism.nonempty_trans
    (nonempty_toGaugeEndpoint hm M F)
    (nonempty_toFirstSource_of_chain₃ hm M F C₁ C₂ h₁ h₂ h₃)

/-- Complete bridge entry when each leg of a three-leg chain carries the
sharp segment certificate. -/
def ofSegmentChain₃AndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (C₁ C₂ : FramedLevelSet (m + 2))
    (D₁ : SameFiberSegmentComparison.Data
      (discrepancyHomotopy hm M F).toCobordism.X₁ C₁)
    (D₂ : SameFiberSegmentComparison.Data C₁ C₂)
    (D₃ : SameFiberSegmentComparison.Data C₂
      (firstSourcePlacement hm Z kind tail).endpointX)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B :=
  ofChainedHomotopies₃AndTrace hm Z kind tail M F C₁ C₂
    D₁.homotopy D₂.homotopy D₃.homotopy trace

/-- Complete bridge entry with the constructed background-gauge leg first and
the harmonized leg split through one further intermediate presentation. -/
def ofHarmonizedChainAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (C : FramedLevelSet (m + 2))
    (h₂ : DefiningMapHomotopy (harmonizedEndpoint hm M F G) C)
    (h₃ : DefiningMapHomotopy C
      (firstSourcePlacement hm Z kind tail).endpointX)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B :=
  ofChainedHomotopies₃AndTrace hm Z kind tail M F
    (harmonizedEndpoint hm M F G) C (legOne hm M F G) h₂ h₃ trace

end ConcreteConfigurationBridgeEntryChain
end Submission
