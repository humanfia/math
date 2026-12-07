import Mathlib
import Submission.ConcreteConfigurationSignedFramedActualGaugeBridgeEntry

/-!
# First-head entry through its canonical placement endpoint

The finite discrepancy gauge ends on the canonical round union attached to
the literal first compact-head source.  That union is deliberately disjoint
from the literal compact source, so choosing the head or its tail cannot make
the old relative normalization reflexive.

The shortest constructive interface is instead:

1. one common-fiber defining-map homotopy from the gauge endpoint to the
   canonical placement endpoint of the literal first source;
2. automatic sign-pattern comparison from the signed orbit equivalence; and
3. the reverse of the already-constructed first-source placement cobordism.

Thus the residual `RelativeNormalizationData` is replaced by one geometric
homotopy.  No `FixedOn` data is needed at bridge entry because the downstream
trace starts only after the literal first head has been reached.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission

/-! ## Pointwise sign transport to canonical target circles -/

namespace ConcreteConfigurationConfigure.ComponentPlacementData

variable {m : ℕ} {X : FramedLevelSet (m + 2)}

/-- On a placed canonical target circle, positivity of the transported label
is equivalent to positivity of the corresponding source orbit. -/
theorem endpointSign_pos_iff_of_mem_target
    (P : ConcreteConfigurationConfigure.ComponentPlacementData m X)
    (S : FiberSign X)
    (O : (ConcreteConfigurationConfigure.field m : TamedField X).OrbitIndex)
    {x : EuclideanSpace ℝ (Fin (m + 3))}
    (hx : x ∈ CanonicalRoundOrbit.target
      (ConcreteConfigurationConfigure.field m : TamedField X)
      (ConcreteConfigurationConfigure.dimension_ge_two m) O) :
    0 < P.endpointSign S x ↔
      (O : Set (EuclideanSpace ℝ (Fin (m + 3)))) ∈
        S.positiveOrbitCollection
          (ConcreteConfigurationConfigure.field m : TamedField X) := by
  rw [← P.unknotting.ambient_endpoint_orbit O] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  change 0 < P.unknotting.endpointSign S
      (P.unknotting.ambient.forward 1 y) ↔ _
  rw [P.unknotting.endpointSign_forward]
  rw [(ConcreteConfigurationConfigure.field m : TamedField X).orbitPoint_orbit O] at hy
  exact ((S.pos_iff_of_mem_orbit
    (ConcreteConfigurationConfigure.field m : TamedField X)
    ((ConcreteConfigurationConfigure.field m : TamedField X).orbitPoint_mem_fiber O)
    hy).symm).trans
    (S.mem_positiveOrbitCollection_iff
      (ConcreteConfigurationConfigure.field m : TamedField X) O).symm

end ConcreteConfigurationConfigure.ComponentPlacementData

/-! ## The unique remaining common-fiber homotopy -/

namespace ConcreteConfigurationFirstHeadPlacedGaugeEntry

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction
open ConcreteConfigurationBridgeCobordismTrace
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}

/-- Canonical placement of the literal first compact-head source. -/
abbrev firstSourcePlacement
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m)) :
    ConcreteConfigurationConfigure.ComponentPlacementData m
      (firstSourceFlat Z kind tail).X :=
  ConcreteConfigurationConfigure.componentPlacementData m (by omega)

variable {Z : ZeroPairSaddleModel m}
variable {kind : CompactMoveKind}
variable {tail : FlatSignedConfiguration (m + 2) (compactBackground m)}

/-- The discrepancy gauge does not move the matched canonical zero fiber. -/
theorem gaugeEndpoint_fiber
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch) :
    (discrepancyHomotopy hm M F).toCobordism.X₁.fiber =
      CanonicalRoundOrbit.targetUnion
        (firstSourceField Z kind tail) (by omega) := by
  let D := discrepancyHomotopy hm M F
  calc
    D.toCobordism.X₁.fiber = {x | D.H 1 x = 0} := by
      rw [D.H_one]
      rfl
    _ = (matchedPlacedX hm M).fiber :=
      D.fiber_eq 1 zero_le_one le_rfl
    _ = CanonicalRoundOrbit.targetUnion
        (firstSourceField Z kind tail) (by omega) :=
      matchedPlacedX_fiber hm M

/-- Consequently the gauge endpoint fiber is disjoint from the literal first
compact-head source fiber.  This rules out eliminating the entry connector by
choosing the first head or tail so that the two presentations are reflexive. -/
theorem gaugeEndpoint_fiber_disjoint_firstSource
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch) :
    Disjoint (discrepancyHomotopy hm M F).toCobordism.X₁.fiber
      (firstSourceFlat Z kind tail).X.fiber := by
  rw [gaugeEndpoint_fiber hm M F]
  exact CanonicalRoundOrbit.targetUnion_disjoint_fiber
    (firstSourceField Z kind tail) (by omega)

/-- The single geometric datum not generated formally: after actual
placement, orbit rematching, and the finite discrepancy gauge, homotope the
defining map to the *placed* literal first-head source on their already-common
canonical fiber. -/
structure PlacedGaugeHomotopy
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch) where
  homotopy : DefiningMapHomotopy
    (discrepancyHomotopy hm M F).toCobordism.X₁
    (firstSourcePlacement hm Z kind tail).endpointX

namespace PlacedGaugeHomotopy

variable {hm : 0 < m}
variable {M : SignedFramedOrbitEquiv
  (ConcreteConfigurationConfigure.field m : TamedField B.fls)
  (firstSourceField Z kind tail)
  B.fiberSign (firstSourceFlat Z kind tail).sign}
variable {F : M.ActualFrameLoopMatch}


/-- The signed orbit equivalence makes the matched placed source label agree
in sign with the first-source placement label on every target circle. -/
theorem matchedPlacedSign_pos_iff_firstPlacement
    (P : (firstSourceField Z kind tail).OrbitIndex)
    {x : EuclideanSpace ℝ (Fin (m + 3))}
    (hx : x ∈ CanonicalRoundOrbit.target
      (firstSourceField Z kind tail) (by omega) P) :
    0 < matchedPlacedSign hm M x ↔
      0 < (firstSourcePlacement hm Z kind tail).endpointSign (firstSourceFlat Z kind tail).sign x := by
  let O : (ConcreteConfigurationConfigure.field m :
      TamedField B.fls).OrbitIndex := M.orbitEquiv.symm P
  have hMO : M.orbitEquiv O = P := by simp [O]
  have hxImage : x ∈ (M.matchingAmbient hm).forward 1 ''
      CanonicalRoundOrbit.target
        (ConcreteConfigurationConfigure.field m : TamedField B.fls)
        (by omega) O := by
    rw [M.matchingAmbient_target hm O]
    rw [hMO]
    exact hx
  obtain ⟨y, hy, rfl⟩ := hxImage
  calc
    0 < matchedPlacedSign hm M ((M.matchingAmbient hm).forward 1 y) ↔
        0 < (sourcePlacement (B := B) hm).endpointSign B.fiberSign y := by
      rw [matchedPlacedSign, SmoothAmbientIsotopy.pullbackSign_apply,
        (M.matchingAmbient hm).left_inv 1 ⟨zero_le_one, le_rfl⟩]
    _ ↔ (O : Set (EuclideanSpace ℝ (Fin (m + 3)))) ∈
        B.fiberSign.positiveOrbitCollection
          (ConcreteConfigurationConfigure.field m : TamedField B.fls) :=
      (sourcePlacement (B := B) hm).endpointSign_pos_iff_of_mem_target
        B.fiberSign O hy
    _ ↔ (P : Set (EuclideanSpace ℝ (Fin (m + 3)))) ∈
        (firstSourceFlat Z kind tail).sign.positiveOrbitCollection
          (firstSourceField Z kind tail) := by
      have h := M.orbitEquiv_positive_iff O
      rw [hMO] at h
      exact h
    _ ↔ 0 < (firstSourcePlacement hm Z kind tail).endpointSign
        (firstSourceFlat Z kind tail).sign
        ((M.matchingAmbient hm).forward 1 y) := by
      apply ((firstSourcePlacement hm Z kind tail).endpointSign_pos_iff_of_mem_target
        (firstSourceFlat Z kind tail).sign P ?_).symm
      have htarget : (M.matchingAmbient hm).forward 1 y ∈
          CanonicalRoundOrbit.target
            (firstSourceField Z kind tail) (by omega) (M.orbitEquiv O) := by
        rw [← M.matchingAmbient_target hm O]
        exact ⟨y, hy, rfl⟩
      rw [hMO] at htarget
      exact htarget

set_option maxHeartbeats 4000000 in
/-- The finite gauge preserves the matched sign label, so the same pointwise
comparison holds at its endpoint. -/
theorem gaugeEndpointSign_pos_iff_firstPlacement
    (P : (firstSourceField Z kind tail).OrbitIndex)
    {x : EuclideanSpace ℝ (Fin (m + 3))}
    (hx : x ∈ CanonicalRoundOrbit.target
      (firstSourceField Z kind tail) (by omega) P) :
    0 < gaugeEndpointSign hm M F x ↔
      0 < (firstSourcePlacement hm Z kind tail).endpointSign (firstSourceFlat Z kind tail).sign x := by
  first
    | exact matchedPlacedSign_pos_iff_firstPlacement (B := B) (hm := hm) (M := M) P hx
    | simpa [gaugeEndpointSign] using
        matchedPlacedSign_pos_iff_firstPlacement (B := B) (hm := hm) (M := M) P hx

set_option maxHeartbeats 4000000 in
/-- Positivity compatibility required to interpolate the labels after the
common-fiber defining-map homotopy.  It is automatic, not an extra field of
`PlacedGaugeHomotopy`. -/
theorem signPattern (D : PlacedGaugeHomotopy hm M F) :
    ∀ x ∈ (firstSourcePlacement hm Z kind tail).endpointX.fiber,
      (0 < (gaugeEndpointSign hm M F).restrict
          D.homotopy.fiber_subset x ↔
        0 < (firstSourcePlacement hm Z kind tail).endpointSign (firstSourceFlat Z kind tail).sign x) := by
  intro x hx
  rw [(firstSourcePlacement hm Z kind tail).endpoint_fiber] at hx
  obtain ⟨P, hxP⟩ := Set.mem_iUnion.mp hx
  first
    | exact gaugeEndpointSign_pos_iff_firstPlacement (B := B) (hm := hm) (M := M) (F := F) P hxP
    | simpa using gaugeEndpointSign_pos_iff_firstPlacement
        (B := B) (hm := hm) (M := M) (F := F) P hxP

/-- Enter the literal first compact-head source without any
`RelativeNormalizationData`: use the one common-fiber homotopy, interpolate
the automatically matched labels, then reverse the first-source placement. -/
theorem nonempty_toFirstSource
    (D : PlacedGaugeHomotopy hm M F) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) := by
  exact SignedFramedLevelCobordism.nonempty_trans
    ⟨D.homotopy.signedCobordism (gaugeEndpointSign hm M F)⟩
    (SignedFramedLevelCobordism.nonempty_trans
      ⟨signInterpolationCobordism
        ((gaugeEndpointSign hm M F).restrict D.homotopy.fiber_subset)
        ((firstSourcePlacement hm Z kind tail).endpointSign (firstSourceFlat Z kind tail).sign)
        D.signPattern⟩
      (SignedFramedLevelCobordism.nonempty_symm
        ⟨(firstSourcePlacement hm Z kind tail).signedCobordism (firstSourceFlat Z kind tail).sign⟩))

end PlacedGaugeHomotopy

/-! ## Direct bridge-data constructor -/

/-- Complete bridge entry from the one placed common-fiber homotopy.  The
first compact trace begins at its literal source; no relative fixed-tail
normalization is requested. -/
def ofPlacedGaugeHomotopyAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (D : PlacedGaugeHomotopy hm M F)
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
    D.nonempty_toFirstSource

end ConcreteConfigurationFirstHeadPlacedGaugeEntry
end Submission
