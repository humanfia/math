import Mathlib
import Submission.ConcreteConfigurationBridgeEntryChain
import Submission.EndpointDelta

/-!
# Gauge-alignment discharge of the harmonized segment residual

`ConcreteConfigurationBridgeEntryChain` reduced the bridge entry to the
residual `HarmonizedSegmentData`: the straight-line certificate between the
background-harmonized gauge endpoint and the placed literal first head.  Both
endpoint defining maps are produced through canonical choices (the chosen
tamed field, the chosen relative Fourier tracks, the assembled unknotting
isotopies), so no pointwise formula off the common fiber is available and the
two global analytic fields of the straight-line certificate are not the
natural remaining currency.

This module replaces them with the certificate shape the surrounding tower
actually manufactures — a smooth path of pointwise-invertible codomain gauges
— and discharges everything downstream of it.

* `SameFiberGaugeAlignment.Path X Y` is a smooth family of invertible
  codomain gauges starting at the identity whose endpoint carries the first
  defining map *literally* onto the second: `Q 1 x (X.g x) = Y.g x`.  This is
  exactly the data produced by the tower's positive-rescale/`SO`-rotation and
  null-gauge constructions (`BridgeCompactBackgroundGauge.Data.gauge`,
  `SmoothCartesianSOLoop.CanonicalFiniteGauge`), and it is *weaker* than the
  straight-line certificate in every analytic respect: no antiparallelism
  field, no convex-combination regularity field, and even the common-fiber
  equation becomes a theorem (`Path.target_fiber_eq`).

* `Path.homotopy` shows the alignment path is already a complete
  `DefiningMapHomotopy X Y` with both endpoints exact — the zero fiber never
  moves and regularity transports through the invertible gauge slices, so the
  interval-wise obligations of the segment criterion vanish.  `Path.refl` and
  `Path.trans` (simultaneous composition of gauge paths) let the alignment be
  built legwise through any further intermediate presentations without new
  interface work.

* For the concrete pair, `HarmonizedGaugeAlignment` names the residual,
  `nonempty_toFirstSource_of_alignment` produces the bridge-entry connector,
  and `ofHarmonizedAlignmentAndTrace` produces the complete bridge
  cobordism-trace data from the alignment plus a compact trace.

* Independently, `harmonizedSegmentData_of_noAntiparallel_firstJet` sharpens
  the pairing route to `HarmonizedSegmentData` itself: the *global*
  nonnegative-pairing hypothesis of `ofPairingAndFirstJet` is weakened to the
  off-fiber no-antiparallelism field alone, first-jet agreement on the fiber
  discharging the convex-regularity field by itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission

/-! ## Gauge-alignment paths between presentations -/

namespace SameFiberGaugeAlignment

variable {n : ℕ}

/-- A smooth path of pointwise-invertible codomain gauges from the identity
whose endpoint carries the first defining map literally onto the second.
This is the certificate shape produced by the tower's scalar-rescale, `SO`
rotation, and finite null-gauge constructions; fiber equality and interval
regularity are consequences, not fields. -/
structure Path (X Y : FramedLevelSet n) where
  /-- The family of codomain gauges. -/
  Q : ℝ → EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
  /-- Joint smoothness in the parameter and the point. -/
  smooth : ContDiff ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => Q p.1 p.2)
  /-- The path starts at the identity gauge. -/
  zero : ∀ x, Q 0 x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  /-- Every gauge on the parameter interval is invertible. -/
  bijective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, Function.Bijective (Q s x)
  /-- The endpoint gauge carries the first value field onto the second. -/
  endpoint : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
    Q 1 x (X.g x) = Y.g x

namespace Path

variable {X Y W : FramedLevelSet n}

/-- The constant identity alignment. -/
def refl (X : FramedLevelSet n) : Path X X where
  Q _ _ := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  smooth := contDiff_const
  zero _ := rfl
  bijective _ _ _ := by
    simpa [ContinuousLinearMap.coe_id'] using Function.bijective_id
  endpoint _ := rfl

/-- Simultaneous composition of two alignment paths: a chain of alignments
through an intermediate presentation is again an alignment, so the residual
can be split legwise with no further interface. -/
def trans (D₁ : Path X Y) (D₂ : Path Y W) : Path X W where
  Q s x := (D₂.Q s x).comp (D₁.Q s x)
  smooth := D₂.smooth.clm_comp D₁.smooth
  zero x := by
    rw [D₁.zero x, D₂.zero x, ContinuousLinearMap.id_comp]
  bijective s hs x := by
    have h₁ := D₁.bijective s hs x
    have h₂ := D₂.bijective s hs x
    simpa [ContinuousLinearMap.coe_comp] using h₂.comp h₁
  endpoint x := by
    have h := congrArg (D₂.Q 1 x) (D₁.endpoint x)
    simpa [ContinuousLinearMap.coe_comp] using h.trans (D₂.endpoint x)

/-- **The alignment path is already the required leg.**  It is a complete
common-fiber defining-map homotopy with both endpoints exact: invertibility
keeps the zero fiber literally fixed at every time, and regularity transports
through the gauge slices.  None of the analytic fields of the straight-line
segment certificate appears. -/
def homotopy (D : Path X Y) : DefiningMapHomotopy X Y where
  H s x := D.Q s x (X.g x)
  smooth := D.smooth.clm_apply (X.smooth.comp contDiff_snd)
  H_zero := by
    funext x
    rw [D.zero x]
    rfl
  H_one := funext D.endpoint
  fiber_eq := by
    intro s hs0 hs1
    ext x
    constructor
    · intro hx
      apply (D.bijective s ⟨hs0, hs1⟩ x).1
      simpa using hx
    · intro hx
      change X.g x = 0 at hx
      simp [hx]
  regular := by
    intro s hs0 hs1 x hx
    rw [fderiv_gauge_apply_of_eq_zero
      (contDiff_gauge_slice D.smooth s) X.smooth hx]
    exact (D.bijective s ⟨hs0, hs1⟩ x).2.comp (X.regular x hx)

/-- Fiber equality between the two presentations is a consequence of the
alignment, not a hypothesis. -/
theorem target_fiber_eq (D : Path X Y) : Y.fiber = X.fiber := by
  ext x
  constructor
  · intro hx
    exact D.homotopy.fiber_subset hx
  · intro hx
    have hx0 : X.g x = 0 := hx
    have h := D.endpoint x
    rw [hx0] at h
    show Y.g x = 0
    rw [← h]
    simp

end Path

end SameFiberGaugeAlignment

/-! ## The concrete residual for the harmonized pair -/

namespace ConcreteConfigurationHarmonizedSegmentExistence

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction
open ConcreteConfigurationBridgeCobordismTrace
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeEntry
open ConcreteConfigurationStraightLineAdmissibilityExistence
open ConcreteConfigurationBridgeEntryChain

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}
variable {Z : ZeroPairSaddleModel m}
variable {kind : CompactMoveKind}
variable {tail : FlatSignedConfiguration (m + 2) (compactBackground m)}

/-- **The residual geometric certificate of the bridge entry after this
module.**  A smooth path of pointwise-invertible codomain gauges from the
identity whose endpoint carries the background-harmonized gauge-endpoint
value field literally onto the placed literal first-head value field.  Both
analytic fields of `HarmonizedSegmentData` and its common-fiber equation are
downstream consequences of this single datum. -/
abbrev HarmonizedGaugeAlignment
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    Type :=
  SameFiberGaugeAlignment.Path
    (harmonizedEndpoint hm M F G)
    (firstSourcePlacement hm Z kind tail).endpointX

variable {hm : 0 < m}
variable {M : SignedFramedOrbitEquiv
  (ConcreteConfigurationConfigure.field m : TamedField B.fls)
  (firstSourceField Z kind tail)
  B.fiberSign (firstSourceFlat Z kind tail).sign}
variable {F : M.ActualFrameLoopMatch}
variable {G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)}

/-- **The second leg from the alignment.**  The gauge path is literally the
missing common-fiber defining-map homotopy from the harmonized endpoint to
the placed literal first head, with both endpoints exact. -/
def homotopyOfAlignment (A : HarmonizedGaugeAlignment hm M F G) :
    DefiningMapHomotopy
      (harmonizedEndpoint hm M F G)
      (firstSourcePlacement hm Z kind tail).endpointX :=
  SameFiberGaugeAlignment.Path.homotopy A

/-- The two legs — the constructed background-gauge harmonization and the
alignment path — chain into the complete gauge-endpoint-to-first-source
connector. -/
theorem nonempty_toFirstSource_of_alignment
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (A : HarmonizedGaugeAlignment hm M F G) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) :=
  nonempty_toFirstSource_of_chain hm M F
    (harmonizedEndpoint hm M F G) (legOne hm M F G)
    (SameFiberGaugeAlignment.Path.homotopy A)

/-- **Complete bridge entry from the alignment residual.**  Leg 1 is the
constructed background-gauge homotopy, leg 2 is the alignment path, and the
compact trace starts at the literal first head. -/
def ofHarmonizedAlignmentAndTrace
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
    (A : HarmonizedGaugeAlignment hm M F G)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B :=
  ofChainedHomotopiesAndTrace hm Z kind tail M F
    (harmonizedEndpoint hm M F G) (legOne hm M F G)
    (SameFiberGaugeAlignment.Path.homotopy A) trace

/-! ## Sharpening the pairing route to `HarmonizedSegmentData` -/

/-- The straight-line residual itself follows from its off-fiber
no-antiparallelism field together with first-jet agreement on the common
fiber alone: the *global* nonnegative-pairing hypothesis of
`HarmonizedSegmentData.ofPairingAndFirstJet` is not needed, since first-jet
agreement collapses every interior convex combination of the derivatives to
the harmonized derivative, which is surjective on the fiber by regularity. -/
theorem harmonizedSegmentData_of_noAntiparallel_firstJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (hno : ∀ x ∉ (harmonizedEndpoint hm M F G).fiber,
      ∀ c : ℝ, c < 0 →
        (firstSourcePlacement hm Z kind tail).endpointX.g x ≠
          c • (harmonizedEndpoint hm M F G).g x)
    (hjet : ∀ x ∈ (harmonizedEndpoint hm M F G).fiber,
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g x =
        fderiv ℝ (harmonizedEndpoint hm M F G).g x) :
    HarmonizedSegmentData hm M F G := by
  refine ⟨hno, ?_⟩
  intro s hs0 hs1 x hx
  rw [hjet x hx]
  have hcomb : (1 - s) • fderiv ℝ (harmonizedEndpoint hm M F G).g x +
      s • fderiv ℝ (harmonizedEndpoint hm M F G).g x =
      fderiv ℝ (harmonizedEndpoint hm M F G).g x := by
    module
  rw [hcomb]
  exact (harmonizedEndpoint hm M F G).regular x hx

end ConcreteConfigurationHarmonizedSegmentExistence
end Submission
