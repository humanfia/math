import Submission.ProductionMorseSaddleFrameClassAdapter

/-!
# Cardinality adapters for production definite Morse pairings

`ProductionMorseDefiniteCanonicalPairing` proves that the short exterior flow
forces an injective map of orbit components.  This file turns that fact into a
production-facing adapter with three independent global inputs:

* the chosen chronological half-window fits the compact exterior field's safe
  time;
* that flow sends the complete selected source union into the compact critical
  exterior (a parameter-free `MapsTo` assertion);
* the two finite exterior families have the same cardinality, and at a minimum
  the forced image avoids the born local component.

The `MapsTo` assertion supplies every pointwise midpoint obligation.  Finite
cardinality plus the already-proved injectivity supplies surjectivity, so no
component equivalence or pointwise choice of preimages is part of the kit.
The final section plugs the reduced definite kits and the reduced saddle kits
directly into `ProductionMorseEventGeometryKit`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function
open scoped RealInnerProductSpace Topology unitInterval

namespace Submission

/-! ## Parameter-free selected source unions -/

namespace TamedField

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))
local notation "E'" => EuclideanSpace ℝ (Fin (n + 2))

/-- Ambientize the union of a finite selected family of intrinsic orbit
components on one regular slice.  This set does not depend on a chosen
once-around parameter. -/
def selectedAmbientOrbitUnion
    {C : LevelCobordismData n} {t : ℝ}
    {hreg : sliceRegular C.G t}
    (V : TamedField (SlabTamedField.sliceFLSAt C t hreg))
    (A : Set (Set E)) : Set E' :=
  {v | ∃ O : {O // O ∈ V.selectedOrbitFinset A},
    ∃ x ∈ (O.1 : Set E), v = cobSpaceTime x t}

/-- Every point of the intrinsic once-around parameter belongs to the
parameter-free selected ambient union. -/
theorem intrinsicExteriorAmbientLoop_mem_selectedAmbientOrbitUnion
    {C : LevelCobordismData n} {t : ℝ}
    {hreg : sliceRegular C.G t}
    (V : TamedField (SlabTamedField.sliceFLSAt C t hreg))
    (A : Set (Set E))
    (O : {O // O ∈ V.selectedOrbitFinset A}) (q : I) :
    (V.intrinsicSimpleClosedOrbitParam O.1).exteriorAmbientLoop q ∈
      V.selectedAmbientOrbitUnion A := by
  refine ⟨O, (V.intrinsicSimpleClosedOrbitParam O.1).curve q, ?_, rfl⟩
  rw [V.orbitPoint_orbit O.1]
  exact (V.intrinsicSimpleClosedOrbitParam O.1).curve_mem_orbit q

end TamedField

/-! ## Production source unions and compact-flow control -/

variable {a : ℕ}
variable {X₀ X₁ : FramedLevelSet (a + 2)}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

local notation "Eₐ" => EuclideanSpace ℝ (Fin (a + 3))

namespace ValueSeparatedSignedMorsePackage

/-- The complete incoming positive exterior of a minimum, ambientized on the
inner chronological slice. -/
abbrev chronologicalMinimumExteriorAmbientSource
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :=
  (D.chronologicalBeforeField t ht).selectedAmbientOrbitUnion
    (D.chronologicalMinimumExteriorSourceFamily t ht)

/-- The incoming positive exterior of a maximum after deleting the dying
local component, ambientized on the inner chronological slice. -/
abbrev chronologicalMaximumExteriorAmbientSource
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .maximum) :=
  (D.chronologicalMaximumLocalField t ht).selectedAmbientOrbitUnion
    (D.chronologicalMaximumExteriorSourceFamily t ht hpositive hindex)

/-- Independent analytic/global control for a production minimum.

`source_mapsTo_core` is one geometric inclusion for the whole selected union;
it replaces the earlier nested quantification over orbit parameters. -/
structure ChronologicalMinimumExteriorFlowControl
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .minimum) : Type where
  source_mapsTo_core : MapsTo
    (fun v => (D.chronologicalCriticalExteriorTimeField t ht).base.flow v
      (D.chronologicalWindowRadius t ht ^ 2))
    (D.chronologicalMinimumExteriorAmbientSource t ht)
    (criticalSliceExteriorCore
      D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventCenter t ht)
      (tcoord (D.position.eventCenter t ht))
      (D.position.eventModel t ht).fiberCoverRadius)

/-- The analogous compact-flow control for a production maximum. -/
structure ChronologicalMaximumExteriorFlowControl
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .maximum) : Type where
  source_mapsTo_core : MapsTo
    (fun v => (D.chronologicalCriticalExteriorTimeField t ht).base.flow v
      (D.chronologicalWindowRadius t ht ^ 2))
    (D.chronologicalMaximumExteriorAmbientSource
      t ht hpositive hindex)
    (criticalSliceExteriorCore
      D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventCenter t ht)
      (tcoord (D.position.eventCenter t ht))
      (D.position.eventModel t ht).fiberCoverRadius)

/-- A point of the incoming exterior slab flows to the critical exterior
automatically at either definite event.  The whole-slab compact field keeps
the flow spatially regular; if its midpoint entered the cover ball, the exact
definite quadratic model would force it to be the critical center, a
contradiction. -/
theorem chronologicalDefiniteExteriorMidpoint_mem
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .minimum ∨
      (D.position.eventModel t ht).index = .maximum)
    {p : EuclideanSpace ℝ (Fin ((a + 2) + 2))}
    (hp : p ∈ D.chronologicalExteriorSlabCore t ht)
    (hptime : tcoord p = D.chronologicalBeforeTime t ht) :
    (D.chronologicalCriticalExteriorTimeField t ht).base.flow p
        (D.chronologicalWindowRadius t ht ^ 2) ∈
      criticalSliceExteriorCore
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventCenter t ht)
        (tcoord (D.position.eventCenter t ht))
        (D.position.eventModel t ht).fiberCoverRadius := by
  let R := D.chronologicalExteriorSlabTimeField t ht
  let s := D.chronologicalWindowRadius t ht ^ 2
  change R.base.flow p s ∈ criticalSliceExteriorCore
    D.signedOutput.cobordism.toLevelCobordismData
    (D.position.eventCenter t ht)
    (tcoord (D.position.eventCenter t ht))
    (D.position.eventModel t ht).fiberCoverRadius
  have hsafe : |s| ≤ R.safeTime := by
    calc
      |s| = |D.chronologicalWindowRadius t ht ^ 2| := rfl
      _ ≤ (D.chronologicalCriticalExteriorTimeField t ht).safeTime :=
        D.chronologicalWindowRadius_sq_le_safeTime t ht
      _ = R.safeTime := rfl
  have hshort : |s| < 2 * R.safeTime := by
    have hpos := R.safeTime_pos
    linarith
  have hp' := hp
  rw [chronologicalExteriorSlabCore] at hp'
  have hpfiber : p ∈ D.signedOutput.cobordism.toLevelCobordismData.fiber :=
    hp'.1.1
  have hyfiber : R.base.flow p s ∈
      D.signedOutput.cobordism.toLevelCobordismData.fiber :=
    R.flow_mem_fiber hpfiber s
  have hytime : tcoord (R.base.flow p s) =
      tcoord (D.position.eventCenter t ht) := by
    calc
      tcoord (R.base.flow p s) = tcoord p + s := R.tcoord_flow hp hsafe
      _ = tcoord (D.position.eventCenter t ht) := by
        rw [hptime]
        simp only [chronologicalBeforeTime]
        dsimp [s]
        ring
  have hyspatial : Function.Surjective
      (spatialDeriv D.signedOutput.cobordism.G (R.base.flow p s)) :=
    R.flow_spatialDeriv_surjective hp hshort
  rw [mem_criticalSliceExteriorCore]
  refine ⟨hyfiber, hytime, ?_⟩
  by_contra hdist
  have hlt : dist (R.base.flow p s) (D.position.eventCenter t ht) <
      (D.position.eventModel t ht).fiberCoverRadius :=
    lt_of_not_ge hdist
  have hyrepr : cobSpaceTime
      (spacePart (R.base.flow p s))
      (tcoord (D.position.eventCenter t ht)) = R.base.flow p s := by
    rw [← hytime, spaceTime_spacePart]
  have hcovered : spacePart (R.base.flow p s) ∈
      (D.position.eventModel t ht).coveredSliceFiber
        (tcoord (D.position.eventCenter t ht)) := by
    constructor
    · rw [hyrepr]
      exact hlt
    · rw [hyrepr]
      exact hyfiber
  have hycenter : R.base.flow p s = D.position.eventCenter t ht := by
    exact hyrepr.symm.trans
      ((D.position.eventModel t ht).definite_coveredSliceFiber_at_critical_eq_center
        hindex hcovered)
  have hcenterCritical := (D.position.eventModel t ht).center_mem_timeCritical
  rw [hycenter] at hyspatial
  exact hcenterCritical.2 hyspatial

/-- Ambientizing a point of any incoming orbit which is outside the local
cover ball places it in the whole exterior event slab. -/
theorem chronologicalBeforeOrbitPoint_mem_exteriorSlabCore
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (V : TamedField (D.chronologicalBeforeSlice t ht))
    (O : V.OrbitIndex) {x : Eₐ} (hx : x ∈ (O : Set Eₐ))
    (hexterior : (O : Set Eₐ) ∈
      D.chronologicalExteriorOrbitCollection t ht
        (D.chronologicalBeforeTime t ht)) :
    cobSpaceTime x (D.chronologicalBeforeTime t ht) ∈
      D.chronologicalExteriorSlabCore t ht := by
  rw [chronologicalExteriorSlabCore]
  refine ⟨⟨?_, ?_⟩, hexterior x hx⟩
  · have hxFiber : x ∈ (D.chronologicalBeforeSlice t ht).fiber := by
      apply V.orbit_subset_fiber (V.orbitPoint_mem_fiber O)
      rwa [← V.orbitPoint_orbit O]
    change D.signedOutput.cobordism.toLevelCobordismData.G
      (cobSpaceTime x (D.chronologicalBeforeTime t ht)) = 0 at hxFiber
    change D.signedOutput.cobordism.toLevelCobordismData.G
      (cobSpaceTime x (D.chronologicalBeforeTime t ht)) = 0
    exact hxFiber
  · change tcoord (cobSpaceTime x (D.chronologicalBeforeTime t ht)) ∈ Icc
      (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after
    rw [tcoord_spaceTime]
    have hb := D.chronologicalBeforeTime_mem_bracket t ht
    exact ⟨hb.1.le, hb.2.le⟩

namespace ChronologicalMinimumExteriorFlowControl

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}
variable {hindex : (D.position.eventModel t ht).index = .minimum}

/-- The minimum exterior flow control is forced by local excision and the
whole-slab time field; it carries no independent geometric input. -/
def canonical : ChronologicalMinimumExteriorFlowControl
    D t ht hpositive hindex where
  source_mapsTo_core := by
    intro v hv
    rcases hv with ⟨O, x, hx, rfl⟩
    apply D.chronologicalDefiniteExteriorMidpoint_mem t ht
      (Or.inl hindex)
    · apply D.chronologicalBeforeOrbitPoint_mem_exteriorSlabCore
        t ht (D.chronologicalBeforeField t ht) O.1 hx
      exact D.chronologicalMinimumBeforeOrbit_mem_exterior
        t ht hindex O.1
    · simp

/-- Safety is automatic because the chronological window is chosen inside
the canonical exterior field's uniform safe time. -/
def safe
    (_F : ChronologicalMinimumExteriorFlowControl
      D t ht hpositive hindex) :
    D.ChronologicalExteriorSafe t ht :=
  D.chronologicalWindowRadius_sq_le_safeTime t ht

/-- Global `MapsTo` control discharges the complete pointwise midpoint
contract used by the canonical core. -/
def midpointCapture
    (F : ChronologicalMinimumExteriorFlowControl
      D t ht hpositive hindex) :
    D.ChronologicalMinimumExteriorMidpointCapture t ht := by
  intro O q
  exact F.source_mapsTo_core
    (TamedField.intrinsicExteriorAmbientLoop_mem_selectedAmbientOrbitUnion
      (D.chronologicalBeforeField t ht)
      (D.chronologicalMinimumExteriorSourceFamily t ht) O q)

end ChronologicalMinimumExteriorFlowControl

namespace ChronologicalMaximumExteriorFlowControl

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}
variable {hindex : (D.position.eventModel t ht).index = .maximum}

/-- The maximum source family excludes the dying local circle, so local
excision again constructs the complete exterior flow control automatically. -/
def canonical : ChronologicalMaximumExteriorFlowControl
    D t ht hpositive hindex where
  source_mapsTo_core := by
    intro v hv
    rcases hv with ⟨O, x, hx, rfl⟩
    apply D.chronologicalDefiniteExteriorMidpoint_mem t ht
      (Or.inr hindex)
    · apply D.chronologicalBeforeOrbitPoint_mem_exteriorSlabCore
        t ht (D.chronologicalMaximumLocalField t ht) O.1 hx
      apply D.chronologicalMaximumBeforeOrbit_mem_exterior_of_ne_local
        t ht hpositive hindex O.1
      exact ((D.chronologicalMaximumLocalField t ht).mem_selectedOrbitFinset
        O.1).mp O.2 |>.2
    · simp

/-- Maximum-event flow safety is supplied by the same adaptive chronological
window. -/
def safe
    (_F : ChronologicalMaximumExteriorFlowControl
      D t ht hpositive hindex) :
    D.ChronologicalExteriorSafe t ht :=
  D.chronologicalWindowRadius_sq_le_safeTime t ht

/-- Maximum version of the parameter-free midpoint adapter. -/
def midpointCapture
    (F : ChronologicalMaximumExteriorFlowControl
      D t ht hpositive hindex) :
    D.ChronologicalMaximumExteriorMidpointCapture
      t ht hpositive hindex := by
  intro O q
  exact F.source_mapsTo_core
    (TamedField.intrinsicExteriorAmbientLoop_mem_selectedAmbientOrbitUnion
      (D.chronologicalMaximumLocalField t ht)
      (D.chronologicalMaximumExteriorSourceFamily
        t ht hpositive hindex) O q)

end ChronologicalMaximumExteriorFlowControl

/-! ## Minimal finite-component contracts -/

/-- The two genuinely global component statements left at a minimum.

Avoidance of the born component is independent of counting.  Equality of the
two finite exterior cardinalities is strictly weaker than supplying an
equivalence or a pointwise preimage function. -/
structure ChronologicalMinimumExteriorComponentBalance
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .minimum) : Type where
  target_ne_local : ∀
      O : {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
        (D.chronologicalMinimumExteriorSourceFamily t ht)},
    (((D.chronologicalMinimumExteriorFlowCore
        t ht
          (ChronologicalMinimumExteriorFlowControl.canonical
            (D := D) (t := t) (ht := ht)
            (hpositive := hpositive) (hindex := hindex)).safe
          (ChronologicalMinimumExteriorFlowControl.canonical
            (D := D) (t := t) (ht := ht)
            (hpositive := hpositive) (hindex := hindex)).midpointCapture).targetOrbit O :
          (D.chronologicalMinimumLocalField t ht).OrbitIndex) : Set Eₐ) ≠
      (((D.chronologicalMinimumLocalOrbit t ht hpositive hindex).1 :
        (D.chronologicalMinimumLocalField t ht).OrbitIndex) : Set Eₐ)
  card_eq :
    ((D.chronologicalBeforeField t ht).selectedOrbitFinset
      (D.chronologicalMinimumExteriorSourceFamily t ht)).card =
    ((D.chronologicalMinimumLocalField t ht).selectedOrbitFinset
      (D.chronologicalMinimumExteriorTargetFamily
        t ht hpositive hindex)).card

/-- At a maximum positivity and target membership are automatic, so finite
cardinality balance is the sole component-level contract. -/
structure ChronologicalMaximumExteriorComponentBalance
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .maximum) : Type where
  card_eq :
    ((D.chronologicalMaximumLocalField t ht).selectedOrbitFinset
      (D.chronologicalMaximumExteriorSourceFamily
        t ht hpositive hindex)).card =
    ((D.chronologicalAfterField t ht).selectedOrbitFinset
      (D.chronologicalMaximumExteriorTargetFamily t ht)).card

/-- Complete reduced minimum input.  Exterior flow control is canonical, so
only the independent finite-component balance remains. -/
structure ChronologicalMinimumExteriorCardinalityKit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .minimum) : Type where
  components : D.ChronologicalMinimumExteriorComponentBalance
    t ht hpositive hindex

/-- Complete reduced maximum input. -/
structure ChronologicalMaximumExteriorCardinalityKit
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .maximum) : Type where
  components : D.ChronologicalMaximumExteriorComponentBalance
    t ht hpositive hindex

/-! ## Cardinality forces surjectivity -/

namespace ChronologicalMinimumExteriorCardinalityKit

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}
variable {hindex : (D.position.eventModel t ht).index = .minimum}

/-- The canonical exterior flow underlying every reduced minimum kit. -/
def flow (_K : ChronologicalMinimumExteriorCardinalityKit
    D t ht hpositive hindex) :
    D.ChronologicalMinimumExteriorFlowControl t ht hpositive hindex :=
  ChronologicalMinimumExteriorFlowControl.canonical

def targetMem
    (K : ChronologicalMinimumExteriorCardinalityKit
      D t ht hpositive hindex)
    (O : {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
      (D.chronologicalMinimumExteriorSourceFamily t ht)}) :
    (D.chronologicalMinimumExteriorFlowCore
      t ht K.flow.safe K.flow.midpointCapture).targetOrbit O ∈
        (D.chronologicalMinimumLocalField t ht).selectedOrbitFinset
          (D.chronologicalMinimumExteriorTargetFamily
            t ht hpositive hindex) := by
  apply ((D.chronologicalMinimumLocalField t ht).mem_selectedOrbitFinset _).mpr
  constructor
  · exact ((D.chronologicalMinimumLocalField t ht).mem_selectedOrbitFinset _).mp
      (D.chronologicalMinimumTargetOrbit_mem_positive
        t ht K.flow.safe K.flow.midpointCapture O)
  · simpa using K.components.target_ne_local O

def targetMap
    (K : ChronologicalMinimumExteriorCardinalityKit
      D t ht hpositive hindex) :
    {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
      (D.chronologicalMinimumExteriorSourceFamily t ht)} →
    {Q // Q ∈ (D.chronologicalMinimumLocalField t ht).selectedOrbitFinset
      (D.chronologicalMinimumExteriorTargetFamily t ht hpositive hindex)} :=
  fun O => ⟨(D.chronologicalMinimumExteriorFlowCore
    t ht K.flow.safe K.flow.midpointCapture).targetOrbit O, K.targetMem O⟩

theorem targetMap_injective
    (K : ChronologicalMinimumExteriorCardinalityKit
      D t ht hpositive hindex) : Function.Injective K.targetMap := by
  intro O P hOP
  apply (D.chronologicalMinimumExteriorFlowCore
    t ht K.flow.safe K.flow.midpointCapture).targetOrbit_injective
  exact congrArg Subtype.val hOP

theorem targetMap_surjective
    (K : ChronologicalMinimumExteriorCardinalityKit
      D t ht hpositive hindex) : Function.Surjective K.targetMap := by
  have hcard : Fintype.card
      {O // O ∈ (D.chronologicalBeforeField t ht).selectedOrbitFinset
        (D.chronologicalMinimumExteriorSourceFamily t ht)} =
      Fintype.card
      {Q // Q ∈ (D.chronologicalMinimumLocalField t ht).selectedOrbitFinset
        (D.chronologicalMinimumExteriorTargetFamily t ht hpositive hindex)} := by
    simpa only [Fintype.card_coe] using K.components.card_eq
  exact ((Fintype.bijective_iff_injective_and_card K.targetMap).mpr
    ⟨K.targetMap_injective, hcard⟩).surjective

def toTargetCompletion
    (K : ChronologicalMinimumExteriorCardinalityKit
      D t ht hpositive hindex) :
    D.ChronologicalMinimumTargetCompletion t ht hpositive hindex
      K.flow.safe K.flow.midpointCapture where
  target_ne_local := K.components.target_ne_local
  target_surjective Q := by
    obtain ⟨O, hO⟩ := K.targetMap_surjective Q
    exact ⟨O, congrArg Subtype.val hO⟩

/-- Direct construction of the exact minimum field consumed by
`ProductionMorseEventGeometryKit`. -/
def toFlowInducedPairing
    (K : ChronologicalMinimumExteriorCardinalityKit
      D t ht hpositive hindex) :
    D.ChronologicalMinimumFlowInducedPairing t ht hpositive hindex :=
  ⟨K.flow.safe, K.flow.midpointCapture, K.toTargetCompletion⟩

def toPositiveLedgerMove
    (K : ChronologicalMinimumExteriorCardinalityKit
      D t ht hpositive hindex) :
    PositiveEventLedgerMoveData D.signedOutput D.position t ht :=
  D.minimumPositiveLedgerMove_of_flowInducedPairing
    t ht hpositive hindex K.toFlowInducedPairing

end ChronologicalMinimumExteriorCardinalityKit

namespace ChronologicalMaximumExteriorCardinalityKit

variable {D : ValueSeparatedSignedMorsePackage SC}
variable {t : ℝ} {ht : t ∈ D.position.eventTimes}
variable {hpositive : D.position.eventCenter t ht ∈
  (D.signedOutput.labelMorsePosition D.position).positiveCenters}
variable {hindex : (D.position.eventModel t ht).index = .maximum}

/-- The canonical exterior flow underlying every reduced maximum kit. -/
def flow (_K : ChronologicalMaximumExteriorCardinalityKit
    D t ht hpositive hindex) :
    D.ChronologicalMaximumExteriorFlowControl t ht hpositive hindex :=
  ChronologicalMaximumExteriorFlowControl.canonical

def targetMap
    (K : ChronologicalMaximumExteriorCardinalityKit
      D t ht hpositive hindex) :
    {O // O ∈ (D.chronologicalMaximumLocalField t ht).selectedOrbitFinset
      (D.chronologicalMaximumExteriorSourceFamily t ht hpositive hindex)} →
    {Q // Q ∈ (D.chronologicalAfterField t ht).selectedOrbitFinset
      (D.chronologicalMaximumExteriorTargetFamily t ht)} :=
  fun O => ⟨(D.chronologicalMaximumExteriorFlowCore
      t ht hpositive hindex K.flow.safe K.flow.midpointCapture).targetOrbit O,
    D.chronologicalMaximumTargetOrbit_mem_positive
      t ht hpositive hindex K.flow.safe K.flow.midpointCapture O⟩

theorem targetMap_injective
    (K : ChronologicalMaximumExteriorCardinalityKit
      D t ht hpositive hindex) : Function.Injective K.targetMap := by
  intro O P hOP
  apply (D.chronologicalMaximumExteriorFlowCore
    t ht hpositive hindex K.flow.safe
      K.flow.midpointCapture).targetOrbit_injective
  exact congrArg Subtype.val hOP

theorem targetMap_surjective
    (K : ChronologicalMaximumExteriorCardinalityKit
      D t ht hpositive hindex) : Function.Surjective K.targetMap := by
  have hcard : Fintype.card
      {O // O ∈ (D.chronologicalMaximumLocalField t ht).selectedOrbitFinset
        (D.chronologicalMaximumExteriorSourceFamily
          t ht hpositive hindex)} =
      Fintype.card
      {Q // Q ∈ (D.chronologicalAfterField t ht).selectedOrbitFinset
        (D.chronologicalMaximumExteriorTargetFamily t ht)} := by
    simpa only [Fintype.card_coe] using K.components.card_eq
  exact ((Fintype.bijective_iff_injective_and_card K.targetMap).mpr
    ⟨K.targetMap_injective, hcard⟩).surjective

def toTargetCompletion
    (K : ChronologicalMaximumExteriorCardinalityKit
      D t ht hpositive hindex) :
    D.ChronologicalMaximumTargetCompletion t ht hpositive hindex
      K.flow.safe K.flow.midpointCapture where
  target_surjective Q := by
    obtain ⟨O, hO⟩ := K.targetMap_surjective Q
    exact ⟨O, congrArg Subtype.val hO⟩

/-- Direct construction of the exact maximum field consumed by the final
production event kit. -/
def toFlowInducedPairing
    (K : ChronologicalMaximumExteriorCardinalityKit
      D t ht hpositive hindex) :
    D.ChronologicalMaximumFlowInducedPairing t ht hpositive hindex :=
  ⟨K.flow.safe, K.flow.midpointCapture, K.toTargetCompletion⟩

def toPositiveLedgerMove
    (K : ChronologicalMaximumExteriorCardinalityKit
      D t ht hpositive hindex) :
    PositiveEventLedgerMoveData D.signedOutput D.position t ht :=
  D.maximumPositiveLedgerMove_of_flowInducedPairing
    t ht hpositive hindex K.toFlowInducedPairing

end ChronologicalMaximumExteriorCardinalityKit

end ValueSeparatedSignedMorsePackage

/-! ## Direct adapter to the final production geometry kit -/

/-- Dimension-uniform family of reduced minimum kits. -/
abbrev ProductionMorseMinimumExteriorCardinalityKits (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .minimum),
      Nonempty
        (D.ChronologicalMinimumExteriorCardinalityKit
          t ht hpositive hindex)

/-- Dimension-uniform family of reduced maximum kits. -/
abbrev ProductionMorseMaximumExteriorCardinalityKits (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .maximum),
      Nonempty
        (D.ChronologicalMaximumExteriorCardinalityKit
          t ht hpositive hindex)

theorem minimumGeometry_of_exteriorCardinalityKits {a : ℕ}
    (K : ProductionMorseMinimumExteriorCardinalityKits a) :
    ∀ {X Y : FramedLevelSet (a + 2)}
      {S : FiberSign X} {T : FiberSign Y}
      (C : SignedFramedLevelCobordism S T)
      (D : ValueSeparatedSignedMorsePackage C)
      (t : ℝ) (ht : t ∈ D.position.eventTimes)
      (hpositive : D.position.eventCenter t ht ∈
        (D.signedOutput.labelMorsePosition D.position).positiveCenters)
      (hindex : (D.position.eventModel t ht).index = .minimum),
        Nonempty
          (D.ChronologicalMinimumFlowInducedPairing
            t ht hpositive hindex) := by
  intro X Y S T C D t ht hpositive hindex
  obtain ⟨K⟩ := K C D t ht hpositive hindex
  exact ⟨K.toFlowInducedPairing⟩

theorem maximumGeometry_of_exteriorCardinalityKits {a : ℕ}
    (K : ProductionMorseMaximumExteriorCardinalityKits a) :
    ∀ {X Y : FramedLevelSet (a + 2)}
      {S : FiberSign X} {T : FiberSign Y}
      (C : SignedFramedLevelCobordism S T)
      (D : ValueSeparatedSignedMorsePackage C)
      (t : ℝ) (ht : t ∈ D.position.eventTimes)
      (hpositive : D.position.eventCenter t ht ∈
        (D.signedOutput.labelMorsePosition D.position).positiveCenters)
      (hindex : (D.position.eventModel t ht).index = .maximum),
        Nonempty
          (D.ChronologicalMaximumFlowInducedPairing
            t ht hpositive hindex) := by
  intro X Y S T C D t ht hpositive hindex
  obtain ⟨K⟩ := K C D t ht hpositive hindex
  exact ⟨K.toFlowInducedPairing⟩

/-- Direct constructor for the final production event kit from the reduced
minimum/maximum cardinality kits and the reduced saddle frame-class kits. -/
def productionMorseEventGeometryKit_of_reducedKits {a : ℕ}
    (Kmin : ProductionMorseMinimumExteriorCardinalityKits a)
    (Ksaddle : ProductionMorseSaddleFrameClassKits a)
    (Kmax : ProductionMorseMaximumExteriorCardinalityKits a) :
    ProductionMorseEventGeometryKit a where
  minimum := minimumGeometry_of_exteriorCardinalityKits Kmin
  saddle := saddleGeometry_of_frameClassKits Ksaddle
  maximum := maximumGeometry_of_exteriorCardinalityKits Kmax

/-- The same reduced kits directly supply the signed cobordism invariant. -/
def signedCobordismDeltaInvariant_of_reducedMorseKits {a : ℕ}
    (Kmin : ProductionMorseMinimumExteriorCardinalityKits a)
    (Ksaddle : ProductionMorseSaddleFrameClassKits a)
    (Kmax : ProductionMorseMaximumExteriorCardinalityKits a) :
    SignedCobordismDeltaInvariant (a + 2) :=
  (productionMorseEventGeometryKit_of_reducedKits
    Kmin Ksaddle Kmax).toSignedCobordismDeltaInvariant

end Submission
