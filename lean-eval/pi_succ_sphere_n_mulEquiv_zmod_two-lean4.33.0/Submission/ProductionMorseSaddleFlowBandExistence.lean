import Submission.ProductionMorseSaddleCassiniTransport
import Submission.ProductionMorseSaddleChartConjugateBand

/-!
# The geometric flow band residual: what it costs, and the repaired form

`Submission.ProductionMorseSaddleCassiniTransport` upgraded the two abstract
exterior transport squares of a `SaddleFrameBandMarkingData` to the actual
compact-core flow of the critical slab (`SaddleFlowBandMarking`) and committed
the residual `ProductionMorseSaddleChartFlowBandInputs`: per embedded saddle
chart, a *geometric* flow band marking on the three actual branch orbits
carrying a `BandWinding`.

This file measures that residual and supplies the form that the geometry can
actually produce.

## 1.  The flow marking does not repair the pointwise winding datum

`SaddleFlowBandMarking.BandWinding` is, by definition,
`SaddleFrameBandMarkingData.BandWinding` of the induced marking, and by
`SaddleFrameBandMarkingData.cosetBandLift_of_bandWinding` every such
realization *is* a single pointwise chart-coset lift.  Hence
`SaddleFlowBandMarking.bandComparisonLoop_mem_range_so2Coset_of_bandWinding`:
a winding realization on a flow marking forces the **whole** band boundary
frame loop — the ambient Gram–Schmidt frame along four actual orbit arcs and
four actual flow lines — to lie inside the *single circle*
`Set.range (so2Coset U V)` of `SOGroup (n + 1)`, and in particular
`SaddleFlowBandMarking.marks_mem_range_so2Coset_of_bandWinding` puts all eight
frame marks on that one circle.

`chartFlowBandInputs_forces_circle_merge` reads this off at the chart:
`ProductionMorseSaddleChartFlowBandInputs a` asserts, for every embedded
saddle chart, cutting radius, level scale and pair of slice fields on the
topology-selected side, the existence of a compact core, a compact time-tamed
field, a flow band marking, and a *circle in `SOGroup (a + 3)` containing the
entire band boundary frame loop*.

This is exactly the demand that
`SaddleFrameBandMarkingData.marks_mem_range_so2Coset_of_cosetBandLift` of
`ProductionMorseSaddleChartConjugateBand` already identified as *not* supplied
by an embedded chart: `StandardMorseEventAt` standardizes the time function
(`time_model`) and `EmbeddedShrink` adds only injectivity of the
parametrization and of its derivative, so the ambient frame is left arbitrary
along the chart arcs.  Replacing the abstract transport squares by the real
flow changes the *connectors* of the marking but not the *marks*: those are
still the Gram–Schmidt frames of an arbitrary embedding.  So the geometric
upgrade, valuable as it is for the connectors, does not make the pointwise
winding datum available, and the committed
`ProductionMorseSaddleChartFlowBandInputs` cannot be discharged from the chart
in its present pointwise form.

## 2.  The flow band residual is also scale-bounded

`SaddleFlowBandMarking.timeSpan`: both core arcs of a flow band marking sit at
one ambient time and the compact-core flow moves ambient time at unit speed on
its safe interval, so `dafter - dbefore` is the time separation of the two
slices.  Hence `SaddleFlowBandMarking.width_le_two_safeTime`: a flow band
marking crosses the whole critical slab in *one* safe flow, so the slab width
is at most `2 * R.safeTime`, and at a chart
(`sq_le_safeTime_of_chartFlowBandMarking`) the level scale obeys
`s ^ 2 ≤ R.safeTime`.

`chartFlowBandInputs_forces_safe_scale_merge` reads this off the committed
residual, which quantifies over *every* admissible level scale
(`s ^ 2 < ρ ^ 2 < T.radius ^ 2`).  Since `safeTime` is
`delta / (2 * (bound + 1))`, fixed by the chosen compact core, this is a
quantitative demand uniform in the scale that the development supplies nowhere:
every existing use of the compact-core flow (`CriticalExteriorFlowCapture.safe`,
`ChronologicalSaddleOrientedArcFlowData.safe`, the recovery-scale lemmas) either
assumes it or *chooses* the scale for it.

## 3.  The repaired residual, and the safe-scale one

`SaddleFlowBandMarking.ConjugateBandLift` asks of a flow band marking only what
the chart produces: the band boundary frame loop is path-homotopic to a
conjugate of a chart-coset loop of odd winding.  It is implied by
`Nonempty F.BandWinding` (`conjugateBandLift_of_bandWinding`) and it still
proves the Theorem 20 splice
(`orbitFrameClass_splice_of_flowConjugateBandLift`).  Hence the chart-local
family `ProductionMorseSaddleChartFlowConjugateBandInputs`, implied by the
committed residual
(`productionMorseSaddleChartFlowConjugateBandInputs_of_chartFlowBandInputs`),
which feeds `ProductionMorseSaddleChartFrameSpliceInputs` and therefore
`productionMorseSaddleSupplies_final_of_chartFlowConjugateBand`.

**The residual this file recommends** is
`ProductionMorseSaddleChartSafeFlowConjugateBandInputs a`, which removes both
surpluses at once: the compact core, the compact time-tamed field and the
inequality `s ^ 2 ≤ R.safeTime` are *given* rather than demanded, and the
angle ledger is asked for only up to homotopy.  Its capstone
`productionMorseSaddleSupplies_final_of_chartSafeFlowConjugateBand` bypasses
the chart splice family and instantiates
`ProductionMorseSaddleTopologyFrameSupplies` directly at the chronological
data of the package, where the safe-scale hypothesis is discharged once and
for all by
`ValueSeparatedSignedMorsePackage.chronologicalWindowRadius_sq_le_safeTime`:
the window radius is *defined* so that its square is at most the safe time of
the canonical critical-exterior time field.  Nothing geometric is dropped —
the residual is still `SaddleFlowBandMarking`-shaped, so its exterior
transports are the actual critical-slab flow.

## 4.  Constructing flow band markings

Three constructors reduce the marking to its irreducible geometric core.

* `SaddleFlowBandMarking.ofArcTransport` removes all flow bookkeeping.  Its
  only hypotheses are that the two chart-exterior subarcs of the after orbit,
  flowed by the single time `dbefore - dafter`, run along the two
  chart-exterior subarcs of the two before orbits.  Both `coreArc_after`
  conditions and both `flowShift` compositions are discharged by the flow
  group law.

* `SaddleFlowBandMarking.ofIntrinsicArcTransport` additionally supplies the
  three once-around parametrizations: they are the canonical intrinsic
  parametrizations `TamedField.intrinsicSimpleClosedOrbitParam` of the three
  actual branch orbit indices, whose basepoint condition is automatic
  (`SimpleClosedOrbitParam.p_mem_orbit`).

* `SaddleFlowBandMarking.ofChartArcTransport` specializes the flow times to the
  symmetric chart pair `∓ s ^ 2`, whose safety follows from the `s ^ 2 ≤
  R.safeTime` hypothesis of the recommended residual, and states the two
  transport identities at the total slab time `-(2 * s ^ 2)`.

What is left for the next step is exactly: eight cut parameters, the two
compact-core memberships, and the two arc transport identities — no orbit
bookkeeping, no frame, no homotopy class, and no flow-time estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

variable {n : ℕ}

/-! ## The basepoint of a once-around parametrization lies on its orbit -/

/-- The basepoint of a simple closed orbit parametrization lies on the orbit
it parametrizes.  This is the form in which the three `..._orbit` fields of a
`SaddleFlowBandMarking` are discharged when the parametrizations are the
canonical intrinsic ones. -/
theorem SimpleClosedOrbitParam.p_mem_orbit {X : FramedLevelSet n}
    {V : TamedField X} (P : SimpleClosedOrbitParam X V) :
    P.p ∈ V.orbit P.p := by
  have h := P.curve_mem_orbit 0
  rwa [P.curve_zero] at h

/-- The canonical intrinsic parametrization of an orbit index has that index's
marked point as basepoint, so the marked point lies on the parametrized
orbit. -/
theorem TamedField.orbitPoint_mem_orbit_intrinsicParam {X : FramedLevelSet n}
    (V : TamedField X) (O : V.OrbitIndex) :
    V.orbitPoint O ∈ V.orbit (V.intrinsicSimpleClosedOrbitParam O).p :=
  (V.intrinsicSimpleClosedOrbitParam O).p_mem_orbit

variable {C : LevelCobordismData n} {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}

namespace SaddleFlowBandMarking

variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-! ## What a winding realization on a flow marking demands -/

/-- **A winding realization on a flow marking is a pointwise chart-coset
lift.**  The eight arc angle lifts of a `BandWinding` concatenate into one
continuous angle along the band boundary loop. -/
theorem cosetBandLift_of_bandWinding
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (W : F.BandWinding) : F.toMarking.CosetBandLift :=
  F.toMarking.cosetBandLift_of_bandWinding W

/-- **The exact cost of the committed flow band residual.**  A band winding
realization on a *geometric* flow band marking forces the entire band boundary
frame loop — the ambient Gram–Schmidt frame read along four actual orbit arcs
and along the four actual critical-slab flow lines through the marked cuts —
to lie inside a *single circle* `Set.range (so2Coset U V)` of
`SOGroup (n + 1)`.

Replacing abstract transport squares by the real flow constrains the four
connector paths, but it leaves the *marks* untouched: they are the ambient
frames of an arbitrary smooth embedding, which no chart datum normalizes.  So
the pointwise winding demand survives the geometric upgrade unchanged. -/
theorem bandComparisonLoop_mem_range_so2Coset_of_bandWinding
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (W : F.BandWinding) :
    ∃ U V : SOGroup (n + 1), ∀ t : I,
      F.toMarking.bandComparisonLoop t ∈ Set.range (so2Coset U V) := by
  obtain ⟨U, V, θ, k, hk, hθ, hlift⟩ := F.cosetBandLift_of_bandWinding W
  exact ⟨U, V, fun t => ⟨θ t, (hlift t).symm⟩⟩

/-- The eight-mark form of the preceding obstruction: all eight ambient frame
marks of a flow band marking carrying a winding realization lie on one
circle. -/
theorem marks_mem_range_so2Coset_of_bandWinding
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (W : F.BandWinding) :
    ∃ U V : SOGroup (n + 1),
      F.toMarking.before₁FrameLoop F.toMarking.before₁Cut₀ ∈
          Set.range (so2Coset U V) ∧
        F.toMarking.before₁FrameLoop F.toMarking.before₁Cut₁ ∈
          Set.range (so2Coset U V) ∧
        F.toMarking.before₂FrameLoop F.toMarking.before₂Cut₀ ∈
          Set.range (so2Coset U V) ∧
        F.toMarking.before₂FrameLoop F.toMarking.before₂Cut₁ ∈
          Set.range (so2Coset U V) ∧
        F.toMarking.afterFrameLoop F.toMarking.afterCut₀ ∈
          Set.range (so2Coset U V) ∧
        F.toMarking.afterFrameLoop F.toMarking.afterCut₁ ∈
          Set.range (so2Coset U V) ∧
        F.toMarking.afterFrameLoop F.toMarking.afterCut₂ ∈
          Set.range (so2Coset U V) ∧
        F.toMarking.afterFrameLoop F.toMarking.afterCut₃ ∈
          Set.range (so2Coset U V) :=
  F.toMarking.marks_mem_range_so2Coset_of_cosetBandLift
    (F.cosetBandLift_of_bandWinding W)

/-! ## The repaired winding datum on a flow marking -/

/-- **The conjugate band lift of a geometric flow band marking.**  The band
boundary frame loop of the marking is path-homotopic to the conjugate, by one
connecting path in `SOGroup (n + 1)`, of a chart-coset loop of odd winding.

This is the statement the embedded chart produces: the ambient frame along the
boundary of the saddle band is *deformed* onto the four quarter-turn ledger of
`standardModelSaddleBandRealization`, it is not equal to it pointwise. -/
def ConjugateBandLift
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  F.toMarking.ConjugateCosetBandLift

/-- The committed pointwise winding datum implies the repaired one. -/
theorem conjugateBandLift_of_bandWinding (hn : 3 ≤ n + 1)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (W : F.BandWinding) : F.ConjugateBandLift :=
  F.toMarking.conjugateCosetBandLift_of_cosetBandLift hn
    (F.cosetBandLift_of_bandWinding W)

end SaddleFlowBandMarking

/-- **The geometric splice, repaired form.**  A flow band marking whose band
boundary frame loop is homotopic to a conjugate of an odd-winding chart-coset
loop proves the Theorem 20 frame splice equation for the three actual
orbits. -/
theorem orbitFrameClass_splice_of_flowConjugateBandLift
    {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
    {hbefore : sliceRegular C.G tbefore}
    {hafter : sliceRegular C.G tafter}
    {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
    {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (h : F.ConjugateBandLift) :
    Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 :=
  orbitFrameClass_splice_of_conjugateCosetBandLift hn F.toMarking h

/-! ## Constructing flow band markings -/

namespace SaddleFlowBandMarking

variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **A flow band marking from one arc transport law.**  Taking the two core
arcs to be the backward flow of the two chart-exterior subarcs of the after
orbit, all four flow conditions of `SaddleFlowBandMarking` collapse, by the
flow group law, to the single geometric statement that the *total* flow time
`dbefore - dafter` across the critical slab carries the two after subarcs onto
the two before subarcs, with matching parametrizations.

No frame, no homotopy class, and no `flowShift` bookkeeping appears in the
hypotheses: only the compact-core memberships and the two arc transport
identities. -/
def ofArcTransport
    (dbefore dafter : ℝ)
    (dbefore_safe : |dbefore| ≤ R.safeTime)
    (dafter_safe : |dafter| ≤ R.safeTime)
    (afterParam : SimpleClosedOrbitParam
      (SlabTamedField.sliceFLSAt C tafter hafter) Vafter)
    (afterParam_orbit : Vafter.orbitPoint Ohat ∈ Vafter.orbit afterParam.p)
    (before₁Param : SimpleClosedOrbitParam
      (SlabTamedField.sliceFLSAt C tbefore hbefore) Vbefore)
    (before₁Param_orbit : Vbefore.orbitPoint O₁ ∈ Vbefore.orbit before₁Param.p)
    (before₂Param : SimpleClosedOrbitParam
      (SlabTamedField.sliceFLSAt C tbefore hbefore) Vbefore)
    (before₂Param_orbit : Vbefore.orbitPoint O₂ ∈ Vbefore.orbit before₂Param.p)
    (afterCut₀ afterCut₁ afterCut₂ afterCut₃ : I)
    (before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁ : I)
    (mem₁ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            (afterParam.curve (Set.Icc.convexComb afterCut₀ afterCut₁ q))
            tafter)
          (-dafter) ∈ K)
    (mem₂ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            (afterParam.curve (Set.Icc.convexComb afterCut₂ afterCut₃ q))
            tafter)
          (-dafter) ∈ K)
    (transport₁ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            (afterParam.curve (Set.Icc.convexComb afterCut₀ afterCut₁ q))
            tafter)
          (dbefore - dafter) =
        cobSpaceTime
          (before₁Param.curve
            (Set.Icc.convexComb before₁Cut₀ before₁Cut₁ q))
          tbefore)
    (transport₂ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            (afterParam.curve (Set.Icc.convexComb afterCut₂ afterCut₃ q))
            tafter)
          (dbefore - dafter) =
        cobSpaceTime
          (before₂Param.curve
            (Set.Icc.convexComb before₂Cut₀ before₂Cut₁ q))
          tbefore) :
    SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat :=
  SaddleFlowBandMarking.ofAfterArcs dbefore dafter dbefore_safe dafter_safe
    afterParam afterParam_orbit before₁Param before₁Param_orbit
    before₂Param before₂Param_orbit
    afterCut₀ afterCut₁ afterCut₂ afterCut₃
    before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁
    mem₁ mem₂
    (fun q => by
      show R.base.flow (R.base.flow
        (cobSpaceTime
          (afterParam.curve (Set.Icc.convexComb afterCut₀ afterCut₁ q))
          tafter) (-dafter)) dbefore = _
      rw [congrFun (R.base.flow_shift _ (-dafter)) dbefore,
        show -dafter + dbefore = dbefore - dafter by ring]
      exact transport₁ q)
    (fun q => by
      show R.base.flow (R.base.flow
        (cobSpaceTime
          (afterParam.curve (Set.Icc.convexComb afterCut₂ afterCut₃ q))
          tafter) (-dafter)) dbefore = _
      rw [congrFun (R.base.flow_shift _ (-dafter)) dbefore,
        show -dafter + dbefore = dbefore - dafter by ring]
      exact transport₂ q)

/-- **A flow band marking from the three orbit indices alone.**  The three
once-around parametrizations are the canonical intrinsic ones of the three
actual orbit indices, so the three basepoint conditions are automatic.

What remains is precisely the irreducible geometric datum of one saddle band:
two safe flow times, eight cut parameters, one compact flow core, and the two
arc transport identities of `ofArcTransport`. -/
def ofIntrinsicArcTransport
    (dbefore dafter : ℝ)
    (dbefore_safe : |dbefore| ≤ R.safeTime)
    (dafter_safe : |dafter| ≤ R.safeTime)
    (afterCut₀ afterCut₁ afterCut₂ afterCut₃ : I)
    (before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁ : I)
    (mem₁ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
              (Set.Icc.convexComb afterCut₀ afterCut₁ q))
            tafter)
          (-dafter) ∈ K)
    (mem₂ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
              (Set.Icc.convexComb afterCut₂ afterCut₃ q))
            tafter)
          (-dafter) ∈ K)
    (transport₁ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
              (Set.Icc.convexComb afterCut₀ afterCut₁ q))
            tafter)
          (dbefore - dafter) =
        cobSpaceTime
          ((Vbefore.intrinsicSimpleClosedOrbitParam O₁).curve
            (Set.Icc.convexComb before₁Cut₀ before₁Cut₁ q))
          tbefore)
    (transport₂ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
              (Set.Icc.convexComb afterCut₂ afterCut₃ q))
            tafter)
          (dbefore - dafter) =
        cobSpaceTime
          ((Vbefore.intrinsicSimpleClosedOrbitParam O₂).curve
            (Set.Icc.convexComb before₂Cut₀ before₂Cut₁ q))
          tbefore) :
    SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat :=
  SaddleFlowBandMarking.ofArcTransport dbefore dafter dbefore_safe dafter_safe
    (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
    (Vafter.orbitPoint_mem_orbit_intrinsicParam Ohat)
    (Vbefore.intrinsicSimpleClosedOrbitParam O₁)
    (Vbefore.orbitPoint_mem_orbit_intrinsicParam O₁)
    (Vbefore.intrinsicSimpleClosedOrbitParam O₂)
    (Vbefore.orbitPoint_mem_orbit_intrinsicParam O₂)
    afterCut₀ afterCut₁ afterCut₂ afterCut₃
    before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁
    mem₁ mem₂ transport₁ transport₂

/-- **The chart form of the constructor.**  At an embedded saddle chart the two
slices are `tcoord center ∓ s ^ 2`, so the symmetric flow times `∓ s ^ 2` are
safe as soon as `s ^ 2 ≤ R.safeTime` — precisely the hypothesis handed out by
`ProductionMorseSaddleChartSafeFlowConjugateBandInputs` — and the total flow
time across the critical slab is `-(2 * s ^ 2)`.

This is the exact shape in which the geometry has to be supplied: eight cut
parameters on the three intrinsic branch orbit parametrizations, the two
compact-core memberships, and the statement that flowing the two chart-exterior
subarcs of the after orbit through the critical slab runs them along the two
chart-exterior subarcs of the two before orbits. -/
def ofChartArcTransport {center : EuclideanSpace ℝ (Fin (n + 2))} {s : ℝ}
    {hregneg : sliceRegular C.G (tcoord center - s ^ 2)}
    {hregpos : sliceRegular C.G (tcoord center + s ^ 2)}
    {Vneg : TamedField
      (SlabTamedField.sliceFLSAt C (tcoord center - s ^ 2) hregneg)}
    {Vpos : TamedField
      (SlabTamedField.sliceFLSAt C (tcoord center + s ^ 2) hregpos)}
    {Oneg₁ Oneg₂ : Vneg.OrbitIndex} {Opos : Vpos.OrbitIndex}
    (hsafe : s ^ 2 ≤ R.safeTime)
    (afterCut₀ afterCut₁ afterCut₂ afterCut₃ : I)
    (before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁ : I)
    (mem₁ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vpos.intrinsicSimpleClosedOrbitParam Opos).curve
              (Set.Icc.convexComb afterCut₀ afterCut₁ q))
            (tcoord center + s ^ 2))
          (-(s ^ 2)) ∈ K)
    (mem₂ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vpos.intrinsicSimpleClosedOrbitParam Opos).curve
              (Set.Icc.convexComb afterCut₂ afterCut₃ q))
            (tcoord center + s ^ 2))
          (-(s ^ 2)) ∈ K)
    (transport₁ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vpos.intrinsicSimpleClosedOrbitParam Opos).curve
              (Set.Icc.convexComb afterCut₀ afterCut₁ q))
            (tcoord center + s ^ 2))
          (-(2 * s ^ 2)) =
        cobSpaceTime
          ((Vneg.intrinsicSimpleClosedOrbitParam Oneg₁).curve
            (Set.Icc.convexComb before₁Cut₀ before₁Cut₁ q))
          (tcoord center - s ^ 2))
    (transport₂ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vpos.intrinsicSimpleClosedOrbitParam Opos).curve
              (Set.Icc.convexComb afterCut₂ afterCut₃ q))
            (tcoord center + s ^ 2))
          (-(2 * s ^ 2)) =
        cobSpaceTime
          ((Vneg.intrinsicSimpleClosedOrbitParam Oneg₂).curve
            (Set.Icc.convexComb before₂Cut₀ before₂Cut₁ q))
          (tcoord center - s ^ 2)) :
    SaddleFlowBandMarking R hregneg hregpos Vneg Vpos Oneg₁ Oneg₂ Opos :=
  SaddleFlowBandMarking.ofIntrinsicArcTransport (-(s ^ 2)) (s ^ 2)
    (by rw [abs_neg, abs_of_nonneg (sq_nonneg s)]; exact hsafe)
    (by rw [abs_of_nonneg (sq_nonneg s)]; exact hsafe)
    afterCut₀ afterCut₁ afterCut₂ afterCut₃
    before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁
    mem₁ mem₂
    (fun q => by
      rw [show (-(s ^ 2) - s ^ 2 : ℝ) = -(2 * s ^ 2) from by ring]
      exact transport₁ q)
    (fun q => by
      rw [show (-(s ^ 2) - s ^ 2 : ℝ) = -(2 * s ^ 2) from by ring]
      exact transport₂ q)

/-! ## The slab width of a flow band marking is a safe flow time -/

/-- **The two flow times of a flow band marking differ by the slab width.**
Both core arcs sit at one ambient time, and the compact-core flow changes
ambient time at unit speed on the safe interval, so the flow time to the after
slice minus the flow time to the before slice is the time separation of the
two slices. -/
theorem timeSpan
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    F.dafter - F.dbefore = tafter - tbefore := by
  have hK := F.coreArc₁_mem 0
  have hb := congrArg tcoord (F.coreArc₁_before 0)
  have ha := congrArg tcoord (F.coreArc₁_after 0)
  rw [R.tcoord_flow hK F.dbefore_safe, tcoord_spaceTime] at hb
  rw [R.tcoord_flow hK F.dafter_safe, tcoord_spaceTime] at ha
  linarith

/-- **A flow band marking cannot cross a slab wider than twice its safe
time.**  This is the quantitative price of the geometric upgrade: a
`SaddleFlowBandMarking` transports across the critical slab in *one* safe
flow of the compact-core field, so the width of the slab is bounded by the
uniform safe interval of that field.

At an embedded chart the slab width is `2 s²`, so a flow band marking on the
slices `± s²` exists only when `s² ≤ R.safeTime`.  Every existing use of the
compact-core flow in the development either assumes this (`safe` fields of
`CriticalExteriorFlowCapture`, `ChronologicalSaddleOrientedArcFlowData`) or
*chooses* the scale small enough for it; it is not available at an arbitrary
level scale. -/
theorem width_le_two_safeTime
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    tafter - tbefore ≤ 2 * R.safeTime := by
  have h := F.timeSpan
  have h₁ := abs_le.mp F.dbefore_safe
  have h₂ := abs_le.mp F.dafter_safe
  linarith

end SaddleFlowBandMarking

/-- **The level scale of a chart flow band marking is a safe flow time.**  A
`SaddleFlowBandMarking` on the two chart slices `tcoord center ∓ s²` forces
`s² ≤ R.safeTime` for its own compact-core field. -/
theorem sq_le_safeTime_of_chartFlowBandMarking
    {R : CompactTimeTamedField C K} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {s : ℝ}
    {hregneg : sliceRegular C.G (tcoord center - s ^ 2)}
    {hregpos : sliceRegular C.G (tcoord center + s ^ 2)}
    {Vneg : TamedField
      (SlabTamedField.sliceFLSAt C (tcoord center - s ^ 2) hregneg)}
    {Vpos : TamedField
      (SlabTamedField.sliceFLSAt C (tcoord center + s ^ 2) hregpos)}
    {O₁ O₂ : Vneg.OrbitIndex} {Ohat : Vpos.OrbitIndex}
    (F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos O₁ O₂ Ohat) :
    s ^ 2 ≤ R.safeTime := by
  have h := F.width_le_two_safeTime
  linarith

/-! ## The repaired chart-local residual -/

/-- **The chart-local geometric conjugate band residual.**  Per embedded
saddle chart, cutting radius, level scale and tamed fields on the two adjacent
regular slices: on whichever side the branch topology selects, a compact-core
time field together with a *geometric* flow band marking on the three actual
branch orbits whose band boundary frame loop is homotopic to a conjugate of a
chart-coset loop of odd winding.

Compared with the committed `ProductionMorseSaddleChartFlowBandInputs` this
keeps the entire geometric content — the exterior transports are still the
actual critical-slab flow — and asks for the `SO(2)` angle ledger only *up to
homotopy*, which is what the chart identification supplies.  By
`SaddleFlowBandMarking.bandComparisonLoop_mem_range_so2Coset_of_bandWinding`
the committed pointwise form additionally demands a circle in
`SOGroup (a + 3)` containing the whole band boundary frame loop, a normalization
of the ambient frame that no embedded chart provides. -/
abbrev ProductionMorseSaddleChartFlowConjugateBandInputs (a : ℕ) :=
  ∀ {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos)),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      ∃ (Kcore : Set (EuclideanSpace ℝ (Fin (a + 2 + 2))))
        (R : CompactTimeTamedField C.toLevelCobordismData Kcore)
        (F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)),
        F.ConjugateBandLift) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ (Kcore : Set (EuclideanSpace ℝ (Fin (a + 2 + 2))))
        (R : CompactTimeTamedField C.toLevelCobordismData Kcore)
        (F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)),
        F.ConjugateBandLift)

/-- **The committed flow band residual implies the repaired one.** -/
theorem productionMorseSaddleChartFlowConjugateBandInputs_of_chartFlowBandInputs
    {a : ℕ} (KB : ProductionMorseSaddleChartFlowBandInputs a) :
    ProductionMorseSaddleChartFlowConjugateBandInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨hmerge, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  have hdim : 3 ≤ a + 2 + 1 := by omega
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨Kcore, R, F, ⟨W⟩⟩ := hmerge hne heq
    exact ⟨Kcore, R, F, F.conjugateBandLift_of_bandWinding hdim W⟩
  · obtain ⟨Kcore, R, F, ⟨W⟩⟩ := hsplit hne heq
    exact ⟨Kcore, R, F, F.conjugateBandLift_of_bandWinding hdim W⟩

/-- **The repaired geometric route lands on the chart splice.** -/
theorem productionMorseSaddleChartFrameSpliceInputs_of_chartFlowConjugateBandInputs
    {a : ℕ} (KB : ProductionMorseSaddleChartFlowConjugateBandInputs a) :
    ProductionMorseSaddleChartFrameSpliceInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨hmerge, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  have hdim : 3 ≤ a + 2 + 1 := by omega
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨Kcore, R, F, hF⟩ := hmerge hne heq
    exact orbitFrameClass_splice_of_flowConjugateBandLift hdim F hF
  · obtain ⟨Kcore, R, F, hF⟩ := hsplit hne heq
    exact orbitFrameClass_splice_of_flowConjugateBandLift hdim F hF

/-- **Final capstone, repaired geometric route.**  A pairing family plus one
chart-local *flow* band marking whose band boundary frame loop is homotopic to
a conjugate of an odd-winding chart-coset loop feed the complete production
saddle frontier.  The exterior transports are the actual critical-slab flow;
the only remaining input is the local `SO(2)` angle ledger of the saddle band,
up to homotopy. -/
theorem productionMorseSaddleSupplies_final_of_chartFlowConjugateBand
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (KB : ProductionMorseSaddleChartFlowConjugateBandInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_final KA
    (productionMorseSaddleChartFrameSpliceInputs_of_chartFlowConjugateBandInputs
      KB)

/-! ## The obstruction, read at the chart -/

/-- **What the committed chart flow band residual asserts, on the merge
side.**  For every embedded saddle chart, cutting radius, level scale and pair
of slice fields on which the branch topology selects the merge orientation,
`ProductionMorseSaddleChartFlowBandInputs a` produces a compact core, a
compact time-tamed field, a geometric flow band marking on the three actual
branch orbits, *and a single circle in* `SOGroup (a + 3)` *containing the whole
band boundary frame loop* of that marking.

The last clause is the exact cost of the pointwise winding datum: the ambient
Gram–Schmidt frame along four actual orbit arcs and four actual flow lines is
required to stay in `U · SO(2) · V`.  Nothing in `StandardMorseEventAt` or
`EmbeddedShrink` normalizes the ambient frame, so this is strictly more than
the Theorem 20 half-twist and cannot be read off the chart;
`ProductionMorseSaddleChartFlowConjugateBandInputs` is the residual that keeps
the geometry and drops the surplus. -/
theorem chartFlowBandInputs_forces_circle_merge
    {a : ℕ} (KB : ProductionMorseSaddleChartFlowBandInputs a)
    {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {Mev : StandardMorseEventAt C center}
    (T : Mev.EmbeddedShrink) (hindex : Mev.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (hne : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg ≠
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg)
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos) :
    ∃ (Kcore : Set (EuclideanSpace ℝ (Fin (a + 2 + 2))))
      (R : CompactTimeTamedField C.toLevelCobordismData Kcore)
      (F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
            hρrad hregneg Vneg)
          (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
            hρrad hregneg Vneg)
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
            hρrad hregpos Vpos))
      (U V : SOGroup (a + 2 + 1)),
      ∀ t : I,
        F.toMarking.bandComparisonLoop t ∈ Set.range (so2Coset U V) := by
  obtain ⟨hmerge, -⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨Kcore, R, F, ⟨W⟩⟩ := hmerge hne heq
  obtain ⟨U, V, hUV⟩ := F.bandComparisonLoop_mem_range_so2Coset_of_bandWinding W
  exact ⟨Kcore, R, F, U, V, hUV⟩

/-- **The scale cost of the committed chart flow band residual, merge side.**
`ProductionMorseSaddleChartFlowBandInputs a` asserts, for *every* level scale
`s` admitted by the chart (only `s ^ 2 < ρ ^ 2 < T.radius ^ 2`), the existence
of a compact core whose compact time-tamed field has safe time at least `s ^ 2`
— by `SaddleFlowBandMarking.width_le_two_safeTime` a marking crosses the whole
critical slab in one safe flow.

`safeTime` is `delta / (2 * (bound + 1))`, fixed by the chosen core: the collar
radius `delta` is bounded by the distance from the core to the critical point,
and `bound` grows as the collar approaches it.  So this is a genuine
quantitative demand, uniform in `s`, which the development supplies nowhere.
Where the residual is actually consumed the scale is *not* arbitrary: it is
`ValueSeparatedSignedMorsePackage.chronologicalWindowRadius`, defined so that
its square is at most the safe time of the canonical critical-exterior field
(`chronologicalWindowRadius_sq_le_safeTime`).  This is why the safe-scale
residual below, not the committed one, is the right target. -/
theorem chartFlowBandInputs_forces_safe_scale_merge
    {a : ℕ} (KB : ProductionMorseSaddleChartFlowBandInputs a)
    {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {Mev : StandardMorseEventAt C center}
    (T : Mev.EmbeddedShrink) (hindex : Mev.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (hne : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg ≠
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg)
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos) :
    ∃ (Kcore : Set (EuclideanSpace ℝ (Fin (a + 2 + 2))))
      (R : CompactTimeTamedField C.toLevelCobordismData Kcore),
      s ^ 2 ≤ R.safeTime := by
  obtain ⟨hmerge, -⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨Kcore, R, F, -⟩ := hmerge hne heq
  exact ⟨Kcore, R, sq_le_safeTime_of_chartFlowBandMarking F⟩

/-! ## The safe-scale chart residual, wired to the package capstone -/

/-- **The safe-scale chart-local geometric residual.**  Per embedded saddle
chart, cutting radius `ρ`, level scale `s`, tamed fields on the two adjacent
regular slices, *and a compact time-tamed field on the canonical critical-slice
exterior core whose safe interval already contains the level scale*: on
whichever side the branch topology selects, a geometric flow band marking for
that field on the three actual branch orbits, whose band boundary frame loop is
homotopic to a conjugate of a chart-coset loop of odd winding.

Compared with the committed `ProductionMorseSaddleChartFlowBandInputs` two
surpluses are removed and nothing geometric is lost.

* The quantitative one.  The compact core, the field and the safe-scale
  inequality `s ^ 2 ≤ R.safeTime` are *given*, not demanded.  By
  `chartFlowBandInputs_forces_safe_scale_merge` the committed residual demands
  them at every admissible scale, which no compact-core field provides; here
  they are discharged once and for all at the point of use by
  `ValueSeparatedSignedMorsePackage.chronologicalWindowRadius_sq_le_safeTime`.

* The pointwise one.  The `SO(2)` angle ledger of the saddle band is asked for
  only up to homotopy, which is what the chart identification supplies; by
  `SaddleFlowBandMarking.bandComparisonLoop_mem_range_so2Coset_of_bandWinding`
  the pointwise form additionally normalizes the ambient Gram–Schmidt frame
  onto a single circle of `SOGroup (a + 3)`.

The exterior transports are still the actual critical-slab flow: this residual
is `SaddleFlowBandMarking`-shaped, so no abstract square occurs in it. -/
abbrev ProductionMorseSaddleChartSafeFlowConjugateBandInputs (a : ℕ) :=
  ∀ {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (r : ℝ) (_hr : 0 < r)
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) r))
    (_hsafe : s ^ 2 ≤ R.safeTime),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      ∃ F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
            hρrad hregneg Vneg)
          (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
            hρrad hregneg Vneg)
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
            hρrad hregpos Vpos),
        F.ConjugateBandLift) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
            hρrad hregpos Vpos)
          (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
            hρrad hregpos Vpos)
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
            hρrad hregneg Vneg),
        F.ConjugateBandLift)

/-- **The safe-scale residual closes the committed package residual.**  The
chart is instantiated at the chronological data of the package, and the
safe-scale hypothesis — the one obstruction that the chart-level statement
cannot carry uniformly in the level scale — is discharged by
`ValueSeparatedSignedMorsePackage.chronologicalWindowRadius_sq_le_safeTime`
for the canonical saddle critical-exterior time field. -/
theorem productionMorseSaddleTopologyFrameSupplies_of_chartSafeFlowConjugateBandInputs
    {a : ℕ} (KB : ProductionMorseSaddleChartSafeFlowConjugateBandInputs a) :
    ProductionMorseSaddleTopologyFrameSupplies a := by
  intro X Y S T C D t ht hpositive hindex
  have hcov : 0 < (D.position.eventModel t ht).fiberCoverRadius :=
    (D.position.eventModel t ht).fiberCoverRadius_pos
  have hsafe : D.chronologicalWindowRadius t ht ^ 2 ≤
      (D.chronologicalSaddleCriticalExteriorTimeField t ht).safeTime := by
    rw [D.chronologicalSaddleCriticalExteriorTimeField_safeTime t ht]
    have h := D.chronologicalWindowRadius_sq_le_safeTime t ht
    rwa [abs_of_nonneg (sq_nonneg _)] at h
  obtain ⟨hmergeCase, hsplitCase⟩ :=
    KB (D.chronologicalEventEmbeddedShrink t ht) hindex
      (D.chronologicalSaddleBoundaryRadius t ht)
      (D.chronologicalWindowRadius t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.chronologicalBeforeTime_regular t ht)
      (D.chronologicalAfterTime_regular t ht)
      (D.chronologicalBeforeField t ht)
      (D.chronologicalAfterField t ht)
      ((D.position.eventModel t ht).fiberCoverRadius / 2) (by linarith)
      (D.chronologicalSaddleCriticalExteriorTimeField t ht) hsafe
  have hdim : 3 ≤ a + 2 + 1 := by omega
  constructor
  · intro Htop
    obtain ⟨F, hF⟩ := hmergeCase Htop.negative_ne Htop.positive_eq
    exact ⟨orbitFrameClass_splice_of_flowConjugateBandLift hdim F hF⟩
  · intro Htop
    obtain ⟨F, hF⟩ := hsplitCase Htop.positive_ne Htop.negative_eq
    exact ⟨orbitFrameClass_splice_of_flowConjugateBandLift hdim F hF⟩

/-- **Final capstone, safe-scale geometric route.**  A pairing family plus one
safe-scale chart-local *flow* band marking with an odd `SO(2)` angle ledger up
to homotopy feed the complete production saddle frontier.  No abstract exterior
square, no frame class equation, and no uniform-in-scale flow estimate is
assumed anywhere. -/
theorem productionMorseSaddleSupplies_final_of_chartSafeFlowConjugateBand
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (KB : ProductionMorseSaddleChartSafeFlowConjugateBandInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily KA
    (productionMorseSaddleTopologyFrameSupplies_of_chartSafeFlowConjugateBandInputs
      KB)

end Submission
