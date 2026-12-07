import Submission.ProductionMorseSaddleBandMarkingExistence
import Submission.ProductionMorseSaddleExteriorTransport

/-!
# Geometric flow transport for the saddle band marking

`ProductionMorseSaddleBandDecomposition` reduces one saddle frame splice to a
`SaddleFrameBandMarkingData`, whose `transport₁`/`transport₂` fields are
*abstract* continuous squares in `SOGroup (n + 1)`.  Because `SOGroup (n + 1)`
is path connected, such squares always exist; this is exactly why
`SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop` (the universal
calibration) shows that no choice of abstract square proves anything.  With an
abstract square the four connector paths of the marking are arbitrary, and the
band comparison class is forced to be the sum of the three orbit frame
classes; the band boundary loop is then not a local object at all.

This file replaces the abstract squares by the geometry that a Morse event
actually supplies: the compact-core time flow of `CompactTimeTamedField`
across the critical slab.  The resulting connectors are the frame paths along
genuine flow lines through the four marked cut points, so the band comparison
loop becomes a chart-local loop whose `SO(2)` angle ledger can be computed.

* `regularZeroFrame_apply_eq_frameMapCM` identifies the ambient
  `regularZeroFrame` of a spatially regular spacetime family with the
  Gram–Schmidt `frameMapCM` of a time slice, at every parameter where the
  family sits over that slice.  This is the missing bridge between the
  ambient frame machinery of `FramedMorseEventExcision` and the fiber
  frame-path machinery of `ProductionMorseSaddleFrameSpliceSupply`.

* `CompactTimeTamedField.flowSquare` is the regular spacetime square swept by
  the compact-core flow between two safe flow times `d₀` and `d₁`, and
  `CompactTimeTamedField.frameSquare` is its frame.  The two edges are
  evaluated as slice frames by `frameSquare_zero` and `frameSquare_one`.

* `SaddleFlowBandMarking` is the geometric marking datum: three once-around
  orbit parametrizations of the three actual orbits, the eight cut
  parameters, and *two arcs in the compact flow core* whose safe flow by
  `d₀` realizes the two before exterior arcs and whose safe flow by `d₁`
  realizes the two after exterior arcs.  `SaddleFlowBandMarking.toMarking`
  converts it into a `SaddleFrameBandMarkingData` whose transport squares are
  the flow frame squares.

* `orbitFrameClass_splice_of_flowBandWinding` is the resulting splice
  theorem: a geometric flow marking plus one band winding realization on its
  eight derived arcs proves `βhat = β₁ + β₂ + 1` for the three actual orbits.
  No homotopy class occurs anywhere in the hypotheses.

* `SaddleFlowBandMarking.ofAfterArcs` builds a flow marking by taking the two
  core arcs to be the backward flow of the two after exterior arcs; both
  `coreArc_after` conditions then hold by the flow group law, so only the two
  `coreArc_before` conditions remain.

* `CompactTimeTamedField.orbitFrameClass_eq_of_flowLoop` is the arbitrary-loop
  form of `CriticalExteriorFlowCapture.orbitFrameClass_eq`, proved directly
  from the flow frame square.

* `ProductionMorseSaddleChartFlowBandInputs` packages the marking at the
  embedded chart, and
  `productionMorseSaddleChartFrameSpliceInputs_of_chartFlowBandInputs`
  together with `productionMorseSaddleSupplies_final_of_chartFlowBand` feeds
  the complete production saddle frontier from it.

## What this does and does not change

It does *not* weaken `ProductionMorseSaddleChartFrameSpliceInputs`.  By the
universal calibration that residual cannot be weakened by any choice of
marking, cut, transport or parametrization, and indeed
`ProductionMorseSaddleChartFlowBandInputs` is a *stronger* proposition: it
demands genuine critical-slab flow data, which no `ZMod 2` equation supplies.

What it changes is the *shape* of the residual, and this is the point.  The
existing winding residual `ProductionMorseSaddleChartBandWindingInputs` is
equivalent to the splice equation precisely because its exterior transports
are arbitrary squares; the connectors of such a marking are then arbitrary
paths and the "local" angle ledger secretly encodes the global classes, so it
is not computable from the chart.  With the flow squares the four connectors
are frame paths along four actual flow lines, so the band boundary loop lies
over the chart and its ledger is a local `SO(2)` computation, of exactly the
kind already carried out for the concrete model in
`ConcreteZeroPairCassiniFrameLedger`.  The geometric half of the new residual
(the flow conditions) is the standard Morse-theoretic exterior transport for
which `CompactTimeTamedField`, `saddleCriticalExteriorArcOfSafeFlow`,
`cyclicCutCriticalExteriorArc` and the uniform exterior cut lemmas of
`ProductionMorseSaddlePuncturedArcFlow` already provide the machinery.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

variable {n : ℕ}

/-! ## Ambient regular frames are slice frames -/

/-- The canonical ambient `SO(n+1)` frame of a spatially regular family agrees
with the Gram–Schmidt frame of the time slice at every parameter where the
family sits over that slice. -/
theorem regularZeroFrame_apply_eq_frameMapCM
    {C : LevelCobordismData n} {t : ℝ} (ht : sliceRegular C.G t)
    {P : Type*} [TopologicalSpace P]
    {z : C(P, EuclideanSpace ℝ (Fin (n + 2)))}
    (hz : ∀ q, Function.Surjective (spatialDeriv C.G (z q)))
    (q : P) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (SlabTamedField.sliceFLSAt C t ht).fiber)
    (hq : z q = cobSpaceTime x t) :
    regularZeroFrame C.smooth z hz q =
      (SlabTamedField.sliceFLSAt C t ht).frameMapCM ⟨x, hx⟩ := by
  apply Subtype.ext
  show regularZeroFrameMatrix C.G z q = _
  unfold regularZeroFrameMatrix
  rw [hq, tcoord_spaceTime, spacePart_spaceTime]
  rfl

/-! ## The frame square of the compact-core flow -/

namespace CompactTimeTamedField

variable {C : LevelCobordismData n} {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}

/-- **The flow square.**  The spacetime square swept by flowing a compact-core
family from flow time `d₀` to flow time `d₁`. -/
def flowSquare (R : CompactTimeTamedField C K)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (d₀ d₁ : ℝ) :
    C(I × I, EuclideanSpace ℝ (Fin (n + 2))) where
  toFun q := R.base.flow (z q.2) ((1 - (q.1 : ℝ)) * d₀ + (q.1 : ℝ) * d₁)
  continuous_toFun := R.base.continuous_flow_uncurry.comp
    ((z.continuous.comp continuous_snd).prodMk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const |>.add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)))

@[simp] theorem flowSquare_apply (R : CompactTimeTamedField C K)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (d₀ d₁ : ℝ) (q : I × I) :
    R.flowSquare z d₀ d₁ q =
      R.base.flow (z q.2) ((1 - (q.1 : ℝ)) * d₀ + (q.1 : ℝ) * d₁) := rfl

theorem flowSquare_zero (R : CompactTimeTamedField C K)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (d₀ d₁ : ℝ) (u : I) :
    R.flowSquare z d₀ d₁ (0, u) = R.base.flow (z u) d₀ := by
  show R.base.flow (z u) ((1 - ((0 : I) : ℝ)) * d₀ + ((0 : I) : ℝ) * d₁) = _
  norm_num

theorem flowSquare_one (R : CompactTimeTamedField C K)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (d₀ d₁ : ℝ) (u : I) :
    R.flowSquare z d₀ d₁ (1, u) = R.base.flow (z u) d₁ := by
  show R.base.flow (z u) ((1 - ((1 : I) : ℝ)) * d₀ + ((1 : I) : ℝ) * d₁) = _
  norm_num

/-- Every point of the flow square is spatially regular: the interpolated flow
time stays inside the safe window of the compact core. -/
theorem flowSquare_regular (R : CompactTimeTamedField C K)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (hzK : ∀ q, z q ∈ K)
    {d₀ d₁ : ℝ} (hd₀ : |d₀| ≤ R.safeTime) (hd₁ : |d₁| ≤ R.safeTime)
    (q : I × I) :
    Function.Surjective (spatialDeriv C.G (R.flowSquare z d₀ d₁ q)) := by
  apply R.flow_spatialDeriv_surjective (hzK q.2)
  have hw₀ : (0 : ℝ) ≤ (q.1 : ℝ) := q.1.property.1
  have hw₁ : (q.1 : ℝ) ≤ 1 := q.1.property.2
  have h₀ := abs_le.mp hd₀
  have h₁ := abs_le.mp hd₁
  have habs : |(1 - (q.1 : ℝ)) * d₀ + (q.1 : ℝ) * d₁| ≤ R.safeTime := by
    rw [abs_le]
    constructor
    · nlinarith only [h₀.1, h₀.2, h₁.1, h₁.2, hw₀, hw₁]
    · nlinarith only [h₀.1, h₀.2, h₁.1, h₁.2, hw₀, hw₁]
  calc
    |(1 - (q.1 : ℝ)) * d₀ + (q.1 : ℝ) * d₁| ≤ R.safeTime := habs
    _ < 2 * R.safeTime := by linarith [R.safeTime_pos]

/-- **The flow frame square.**  The `SO(n+1)` frame read along the regular
spacetime square swept by the compact-core flow. -/
def frameSquare (R : CompactTimeTamedField C K)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (hzK : ∀ q, z q ∈ K)
    {d₀ d₁ : ℝ} (hd₀ : |d₀| ≤ R.safeTime) (hd₁ : |d₁| ≤ R.safeTime) :
    C(I × I, SOGroup (n + 1)) :=
  regularZeroFrame C.smooth (R.flowSquare z d₀ d₁)
    (R.flowSquare_regular z hzK hd₀ hd₁)

/-- The flow frame square at any parameter is the Gram–Schmidt frame of the
slice through the corresponding flowed point. -/
theorem frameSquare_apply_eq_frameMapCM (R : CompactTimeTamedField C K)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (hzK : ∀ q, z q ∈ K)
    {d₀ d₁ : ℝ} (hd₀ : |d₀| ≤ R.safeTime) (hd₁ : |d₁| ≤ R.safeTime)
    {t : ℝ} (ht : sliceRegular C.G t) (q : I × I)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (SlabTamedField.sliceFLSAt C t ht).fiber)
    (hq : R.base.flow (z q.2) ((1 - (q.1 : ℝ)) * d₀ + (q.1 : ℝ) * d₁) =
      cobSpaceTime x t) :
    R.frameSquare z hzK hd₀ hd₁ q =
      (SlabTamedField.sliceFLSAt C t ht).frameMapCM ⟨x, hx⟩ :=
  regularZeroFrame_apply_eq_frameMapCM ht _ q hx hq

/-- The lower edge of the flow frame square is the frame of the slice reached
at flow time `d₀`. -/
theorem frameSquare_zero (R : CompactTimeTamedField C K)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (hzK : ∀ q, z q ∈ K)
    {d₀ d₁ : ℝ} (hd₀ : |d₀| ≤ R.safeTime) (hd₁ : |d₁| ≤ R.safeTime)
    {t : ℝ} (ht : sliceRegular C.G t) (u : I)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (SlabTamedField.sliceFLSAt C t ht).fiber)
    (hq : R.base.flow (z u) d₀ = cobSpaceTime x t) :
    R.frameSquare z hzK hd₀ hd₁ (0, u) =
      (SlabTamedField.sliceFLSAt C t ht).frameMapCM ⟨x, hx⟩ :=
  regularZeroFrame_apply_eq_frameMapCM ht _ (0, u) hx
    ((R.flowSquare_zero z d₀ d₁ u).trans hq)

/-- The upper edge of the flow frame square is the frame of the slice reached
at flow time `d₁`. -/
theorem frameSquare_one (R : CompactTimeTamedField C K)
    (z : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (hzK : ∀ q, z q ∈ K)
    {d₀ d₁ : ℝ} (hd₀ : |d₀| ≤ R.safeTime) (hd₁ : |d₁| ≤ R.safeTime)
    {t : ℝ} (ht : sliceRegular C.G t) (u : I)
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (SlabTamedField.sliceFLSAt C t ht).fiber)
    (hq : R.base.flow (z u) d₁ = cobSpaceTime x t) :
    R.frameSquare z hzK hd₀ hd₁ (1, u) =
      (SlabTamedField.sliceFLSAt C t ht).frameMapCM ⟨x, hx⟩ :=
  regularZeroFrame_apply_eq_frameMapCM ht _ (1, u) hx
    ((R.flowSquare_one z d₀ d₁ u).trans hq)

/-- Push a continuous spacetime family along the flow for a fixed time. -/
def flowShift (R : CompactTimeTamedField C K)
    (y : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (d : ℝ) :
    C(I, EuclideanSpace ℝ (Fin (n + 2))) where
  toFun q := R.base.flow (y q) d
  continuous_toFun := R.base.continuous_flow_uncurry.comp
    (y.continuous.prodMk continuous_const)

@[simp] theorem flowShift_apply (R : CompactTimeTamedField C K)
    (y : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (d : ℝ) (q : I) :
    R.flowShift y d q = R.base.flow (y q) d := rfl

/-- Flowing backwards and then forwards returns the original family. -/
theorem flow_flowShift_neg (R : CompactTimeTamedField C K)
    (y : C(I, EuclideanSpace ℝ (Fin (n + 2)))) (d : ℝ) (q : I) :
    R.base.flow (R.flowShift y (-d) q) d = y q := by
  show R.base.flow (R.base.flow (y q) (-d)) d = y q
  rw [congrFun (R.base.flow_shift (y q) (-d)) d]
  simp

/-- **Flow transport of the orbit frame class.**  A closed loop in the compact
core whose two safe flow images are once-around parametrizations of two actual
orbits forces those orbits to have equal stable frame class.  This is the
arbitrary-loop form of `CriticalExteriorFlowCapture.orbitFrameClass_eq`, proved
directly from the flow frame square. -/
theorem orbitFrameClass_eq_of_flowLoop
    {R : CompactTimeTamedField C K}
    {z : C(I, EuclideanSpace ℝ (Fin (n + 2)))} (hzK : ∀ q, z q ∈ K)
    (hzclosed : z 0 = z 1)
    {d₀ d₁ : ℝ} (hd₀ : |d₀| ≤ R.safeTime) (hd₁ : |d₁| ≤ R.safeTime)
    {t₀ t₁ : ℝ} {ht₀ : sliceRegular C.G t₀} {ht₁ : sliceRegular C.G t₁}
    {V₀ : TamedField (SlabTamedField.sliceFLSAt C t₀ ht₀)}
    {V₁ : TamedField (SlabTamedField.sliceFLSAt C t₁ ht₁)}
    (P₀ : SimpleClosedOrbitParam (SlabTamedField.sliceFLSAt C t₀ ht₀) V₀)
    (P₁ : SimpleClosedOrbitParam (SlabTamedField.sliceFLSAt C t₁ ht₁) V₁)
    {O₀ : V₀.OrbitIndex} {O₁ : V₁.OrbitIndex}
    (hO₀ : V₀.orbitPoint O₀ ∈ V₀.orbit P₀.p)
    (hO₁ : V₁.orbitPoint O₁ ∈ V₁.orbit P₁.p)
    (h₀ : ∀ q : I, R.base.flow (z q) d₀ = cobSpaceTime (P₀.curve q) t₀)
    (h₁ : ∀ q : I, R.base.flow (z q) d₁ = cobSpaceTime (P₁.curve q) t₁) :
    V₀.orbitFrameClass O₀ = V₁.orbitFrameClass O₁ := by
  rw [← P₀.pathLoopClassZ2_framePath_of_orbit O₀ hO₀,
    ← P₁.pathLoopClassZ2_framePath_of_orbit O₁ hO₁]
  unfold pathLoopClassZ2
  refine loopClassZ2_congr _ _
    { toContinuousMap := R.frameSquare z hzK hd₀ hd₁
      map_zero_left := fun u => ?_
      map_one_left := fun u => ?_ } (fun s => ?_)
  · exact R.frameSquare_zero z hzK hd₀ hd₁ ht₀ u
      (V₀.orbit_subset_fiber P₀.hp (P₀.curve_mem_orbit u)) (h₀ u)
  · exact R.frameSquare_one z hzK hd₀ hd₁ ht₁ u
      (V₁.orbit_subset_fiber P₁.hp (P₁.curve_mem_orbit u)) (h₁ u)
  · have hq : R.flowSquare z d₀ d₁ (s, 0) = R.flowSquare z d₀ d₁ (s, 1) := by
      show R.base.flow (z 0) ((1 - (s : ℝ)) * d₀ + (s : ℝ) * d₁) =
        R.base.flow (z 1) ((1 - (s : ℝ)) * d₀ + (s : ℝ) * d₁)
      rw [hzclosed]
    apply Subtype.ext
    show regularZeroFrameMatrix C.G (R.flowSquare z d₀ d₁) (s, 0) =
      regularZeroFrameMatrix C.G (R.flowSquare z d₀ d₁) (s, 1)
    unfold regularZeroFrameMatrix
    rw [hq]

end CompactTimeTamedField

/-! ## The geometric flow band marking -/

variable {C : LevelCobordismData n} {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}

/-- The ambient realization of one cut arc of a once-around slice orbit
parametrization, as a continuous spacetime family. -/
def SimpleClosedOrbitParam.sliceAmbientSubarc {t : ℝ} {ht : sliceRegular C.G t}
    {V : TamedField (SlabTamedField.sliceFLSAt C t ht)}
    (P : SimpleClosedOrbitParam (SlabTamedField.sliceFLSAt C t ht) V)
    (c₀ c₁ : I) : C(I, EuclideanSpace ℝ (Fin (n + 2))) where
  toFun q := cobSpaceTime
    ((P.fiberCurve.subpath c₀ c₁ q :
        ↥(SlabTamedField.sliceFLSAt C t ht).fiber) :
      EuclideanSpace ℝ (Fin (n + 1))) t
  continuous_toFun := by
    have hcob : Continuous
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) => cobSpaceTime x t) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact (hasFDerivAt_cobSpaceTime t x).continuousAt
    exact hcob.comp (continuous_subtype_val.comp
      (P.fiberCurve.subpath c₀ c₁).continuous)

@[simp] theorem SimpleClosedOrbitParam.sliceAmbientSubarc_apply
    {t : ℝ} {ht : sliceRegular C.G t}
    {V : TamedField (SlabTamedField.sliceFLSAt C t ht)}
    (P : SimpleClosedOrbitParam (SlabTamedField.sliceFLSAt C t ht) V)
    (c₀ c₁ : I) (q : I) :
    P.sliceAmbientSubarc c₀ c₁ q =
      cobSpaceTime (P.curve (Set.Icc.convexComb c₀ c₁ q)) t := rfl

/-- **The geometric saddle band marking.**  The data behind one saddle band
splice, with *no* abstract `SO` square:

* once-around parametrizations of the after orbit and the two before orbits,
  marked as carrying the three given orbit indices;
* four cut parameters on the after orbit and two on each before orbit;
* two arcs `coreArc₁`, `coreArc₂` in the compact flow core, whose safe flow by
  `dbefore` runs along the two before exterior arcs and whose safe flow by
  `dafter` runs along the two after exterior arcs.

Both flow times are free reals, so the same record describes the merge
orientation (`dbefore < 0 < dafter`, two components below) and the split
orientation (`dafter < 0 < dbefore`).

The point of the last two conditions is that they are *geometry*, not
topology.  In `SaddleFrameBandMarkingData` the exterior transports are
arbitrary continuous squares in the path-connected group `SOGroup (n + 1)`,
which always exist and therefore constrain nothing; here they are the actual
flow of the critical slab, so the four connector paths of the induced marking
are the frame paths along the four flow lines through the marked cuts. -/
structure SaddleFlowBandMarking (R : CompactTimeTamedField C K)
    {tbefore tafter : ℝ}
    (hbefore : sliceRegular C.G tbefore) (hafter : sliceRegular C.G tafter)
    (Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore))
    (Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter))
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) where
  /-- The flow time from the core to the before slice. -/
  dbefore : ℝ
  /-- The flow time from the core to the after slice. -/
  dafter : ℝ
  dbefore_safe : |dbefore| ≤ R.safeTime
  dafter_safe : |dafter| ≤ R.safeTime
  afterParam : SimpleClosedOrbitParam
    (SlabTamedField.sliceFLSAt C tafter hafter) Vafter
  afterParam_orbit : Vafter.orbitPoint Ohat ∈ Vafter.orbit afterParam.p
  before₁Param : SimpleClosedOrbitParam
    (SlabTamedField.sliceFLSAt C tbefore hbefore) Vbefore
  before₁Param_orbit : Vbefore.orbitPoint O₁ ∈ Vbefore.orbit before₁Param.p
  before₂Param : SimpleClosedOrbitParam
    (SlabTamedField.sliceFLSAt C tbefore hbefore) Vbefore
  before₂Param_orbit : Vbefore.orbitPoint O₂ ∈ Vbefore.orbit before₂Param.p
  afterCut₀ : I
  afterCut₁ : I
  afterCut₂ : I
  afterCut₃ : I
  before₁Cut₀ : I
  before₁Cut₁ : I
  before₂Cut₀ : I
  before₂Cut₁ : I
  /-- The first core arc, flowing to the first exterior arc on both sides. -/
  coreArc₁ : C(I, EuclideanSpace ℝ (Fin (n + 2)))
  /-- The second core arc, flowing to the second exterior arc on both sides. -/
  coreArc₂ : C(I, EuclideanSpace ℝ (Fin (n + 2)))
  coreArc₁_mem : ∀ q : I, coreArc₁ q ∈ K
  coreArc₂_mem : ∀ q : I, coreArc₂ q ∈ K
  coreArc₁_before : ∀ q : I, R.base.flow (coreArc₁ q) dbefore =
    cobSpaceTime
      (before₁Param.curve (Set.Icc.convexComb before₁Cut₀ before₁Cut₁ q))
      tbefore
  coreArc₁_after : ∀ q : I, R.base.flow (coreArc₁ q) dafter =
    cobSpaceTime
      (afterParam.curve (Set.Icc.convexComb afterCut₀ afterCut₁ q))
      tafter
  coreArc₂_before : ∀ q : I, R.base.flow (coreArc₂ q) dbefore =
    cobSpaceTime
      (before₂Param.curve (Set.Icc.convexComb before₂Cut₀ before₂Cut₁ q))
      tbefore
  coreArc₂_after : ∀ q : I, R.base.flow (coreArc₂ q) dafter =
    cobSpaceTime
      (afterParam.curve (Set.Icc.convexComb afterCut₂ afterCut₃ q))
      tafter

namespace SaddleFlowBandMarking

variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **The flow marking is a band marking.**  The two abstract transport
squares are the flow frame squares of the two core arcs; their edges are
exactly the required exterior frame subpaths, by
`CompactTimeTamedField.frameSquare_zero` and `frameSquare_one`. -/
def toMarking
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    SaddleFrameBandMarkingData Vbefore Vafter O₁ O₂ Ohat where
  afterParam := F.afterParam
  afterParam_orbit := F.afterParam_orbit
  before₁Param := F.before₁Param
  before₁Param_orbit := F.before₁Param_orbit
  before₂Param := F.before₂Param
  before₂Param_orbit := F.before₂Param_orbit
  afterCut₀ := F.afterCut₀
  afterCut₁ := F.afterCut₁
  afterCut₂ := F.afterCut₂
  afterCut₃ := F.afterCut₃
  before₁Cut₀ := F.before₁Cut₀
  before₁Cut₁ := F.before₁Cut₁
  before₂Cut₀ := F.before₂Cut₀
  before₂Cut₁ := F.before₂Cut₁
  transport₁ :=
    R.frameSquare F.coreArc₁ F.coreArc₁_mem F.dbefore_safe F.dafter_safe
  transport₂ :=
    R.frameSquare F.coreArc₂ F.coreArc₂_mem F.dbefore_safe F.dafter_safe
  transport₁_before := fun u =>
    R.frameSquare_zero F.coreArc₁ F.coreArc₁_mem F.dbefore_safe F.dafter_safe
      hbefore u
      (Vbefore.orbit_subset_fiber F.before₁Param.hp
        (F.before₁Param.curve_mem_orbit _))
      (F.coreArc₁_before u)
  transport₁_after := fun u =>
    R.frameSquare_one F.coreArc₁ F.coreArc₁_mem F.dbefore_safe F.dafter_safe
      hafter u
      (Vafter.orbit_subset_fiber F.afterParam.hp
        (F.afterParam.curve_mem_orbit _))
      (F.coreArc₁_after u)
  transport₂_before := fun u =>
    R.frameSquare_zero F.coreArc₂ F.coreArc₂_mem F.dbefore_safe F.dafter_safe
      hbefore u
      (Vbefore.orbit_subset_fiber F.before₂Param.hp
        (F.before₂Param.curve_mem_orbit _))
      (F.coreArc₂_before u)
  transport₂_after := fun u =>
    R.frameSquare_one F.coreArc₂ F.coreArc₂_mem F.dbefore_safe F.dafter_safe
      hafter u
      (Vafter.orbit_subset_fiber F.afterParam.hp
        (F.afterParam.curve_mem_orbit _))
      (F.coreArc₂_after u)

/-- **Building a flow marking from the after side.**  Taking the two core arcs
to be the backward flow of the two after exterior arcs makes both
`coreArc_after` conditions automatic.  Only the two `coreArc_before`
conditions remain, and they are the genuinely Morse-theoretic statement: the
critical-slab flow carries the two after exterior arcs onto the two before
exterior arcs. -/
def ofAfterArcs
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
      R.flowShift (afterParam.sliceAmbientSubarc afterCut₀ afterCut₁)
        (-dafter) q ∈ K)
    (mem₂ : ∀ q : I,
      R.flowShift (afterParam.sliceAmbientSubarc afterCut₂ afterCut₃)
        (-dafter) q ∈ K)
    (flow₁ : ∀ q : I, R.base.flow
        (R.flowShift (afterParam.sliceAmbientSubarc afterCut₀ afterCut₁)
          (-dafter) q) dbefore =
      cobSpaceTime
        (before₁Param.curve (Set.Icc.convexComb before₁Cut₀ before₁Cut₁ q))
        tbefore)
    (flow₂ : ∀ q : I, R.base.flow
        (R.flowShift (afterParam.sliceAmbientSubarc afterCut₂ afterCut₃)
          (-dafter) q) dbefore =
      cobSpaceTime
        (before₂Param.curve (Set.Icc.convexComb before₂Cut₀ before₂Cut₁ q))
        tbefore) :
    SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat where
  dbefore := dbefore
  dafter := dafter
  dbefore_safe := dbefore_safe
  dafter_safe := dafter_safe
  afterParam := afterParam
  afterParam_orbit := afterParam_orbit
  before₁Param := before₁Param
  before₁Param_orbit := before₁Param_orbit
  before₂Param := before₂Param
  before₂Param_orbit := before₂Param_orbit
  afterCut₀ := afterCut₀
  afterCut₁ := afterCut₁
  afterCut₂ := afterCut₂
  afterCut₃ := afterCut₃
  before₁Cut₀ := before₁Cut₀
  before₁Cut₁ := before₁Cut₁
  before₂Cut₀ := before₂Cut₀
  before₂Cut₁ := before₂Cut₁
  coreArc₁ :=
    R.flowShift (afterParam.sliceAmbientSubarc afterCut₀ afterCut₁) (-dafter)
  coreArc₂ :=
    R.flowShift (afterParam.sliceAmbientSubarc afterCut₂ afterCut₃) (-dafter)
  coreArc₁_mem := mem₁
  coreArc₂_mem := mem₂
  coreArc₁_before := flow₁
  coreArc₂_before := flow₂
  coreArc₁_after := fun q =>
    R.flow_flowShift_neg (afterParam.sliceAmbientSubarc afterCut₀ afterCut₁)
      dafter q
  coreArc₂_after := fun q =>
    R.flow_flowShift_neg (afterParam.sliceAmbientSubarc afterCut₂ afterCut₃)
      dafter q

/-- The first connector of the induced marking is the frame path along the
flow line through the start of the first exterior arc. -/
theorem toMarking_connectorPath₀_apply
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (s : I) :
    F.toMarking.connectorPath₀ s =
      R.frameSquare F.coreArc₁ F.coreArc₁_mem F.dbefore_safe F.dafter_safe
        (s, 0) := rfl

/-- The second connector of the induced marking is the frame path along the
flow line through the end of the first exterior arc. -/
theorem toMarking_connectorPath₁_apply
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (s : I) :
    F.toMarking.connectorPath₁ s =
      R.frameSquare F.coreArc₁ F.coreArc₁_mem F.dbefore_safe F.dafter_safe
        (s, 1) := rfl

/-- The third connector of the induced marking is the frame path along the
flow line through the start of the second exterior arc. -/
theorem toMarking_connectorPath₂_apply
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (s : I) :
    F.toMarking.connectorPath₂ s =
      R.frameSquare F.coreArc₂ F.coreArc₂_mem F.dbefore_safe F.dafter_safe
        (s, 0) := rfl

/-- The fourth connector of the induced marking is the frame path along the
flow line through the end of the second exterior arc. -/
theorem toMarking_connectorPath₃_apply
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (s : I) :
    F.toMarking.connectorPath₃ s =
      R.frameSquare F.coreArc₂ F.coreArc₂_mem F.dbefore_safe F.dafter_safe
        (s, 1) := rfl

/-- The band winding realization on the eight arcs derived from a geometric
flow marking: the local `SO(2)` angle ledger of the saddle band boundary,
whose four connectors are now frame paths along actual flow lines. -/
abbrev BandWinding
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :=
  F.toMarking.BandWinding

/-- The universal calibration, read on a flow marking: its band comparison
class is the sum of the three actual orbit frame classes. -/
theorem pathLoopClassZ2_bandComparisonLoop
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    pathLoopClassZ2 F.toMarking.bandComparisonLoop =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ +
        Vafter.orbitFrameClass Ohat :=
  F.toMarking.pathLoopClassZ2_bandComparisonLoop

end SaddleFlowBandMarking

/-- **The geometric splice.**  A flow band marking together with one band
winding realization on its eight derived arcs proves the Theorem 20 frame
splice equation for the three actual orbits.  No homotopy class occurs in the
hypotheses: the exterior transports are the actual critical-slab flow, and the
only remaining input is the local `SO(2)` angle ledger along the boundary of
the saddle band. -/
theorem orbitFrameClass_splice_of_flowBandWinding
    {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
    {hbefore : sliceRegular C.G tbefore}
    {hafter : sliceRegular C.G tafter}
    {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
    {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (hn : 3 ≤ n + 1)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (W : F.BandWinding) :
    Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 :=
  orbitFrameClass_splice_of_bandWinding hn F.toMarking W

/-! ## The chart-local flow band residual -/

/-- **The chart-local geometric residual.**  Per embedded saddle chart,
cutting radius, level scale and tamed fields on the two adjacent regular
slices: on whichever side the branch topology selects, a compact-core time
field together with a *geometric* flow band marking on the three actual branch
orbits, carrying an odd `SO(2)` angle ledger along the band boundary.

This is the winding residual of `ProductionMorseSaddleChartBandWindingInputs`
with the two exterior transports upgraded from arbitrary continuous squares in
`SOGroup (a + 3)` to the actual flow of the critical slab.  The upgrade is
what makes the ledger a local computation: with an arbitrary square the four
connectors of the marking are arbitrary paths, and the universal calibration
`SaddleFrameBandMarkingData.pathLoopClassZ2_bandComparisonLoop` shows the
ledger then merely restates the splice equation; with the flow squares the
connectors are the frame paths along the four flow lines through the marked
cut points, so the band boundary loop lies over the chart. -/
abbrev ProductionMorseSaddleChartFlowBandInputs (a : ℕ) :=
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
        Nonempty F.BandWinding) ∧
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
        Nonempty F.BandWinding)

/-- **The geometric route lands on the chart splice.**  A chart-local flow
band marking with an odd winding ledger proves the chart-local splice
equation. -/
theorem productionMorseSaddleChartFrameSpliceInputs_of_chartFlowBandInputs
    {a : ℕ} (KB : ProductionMorseSaddleChartFlowBandInputs a) :
    ProductionMorseSaddleChartFrameSpliceInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  obtain ⟨hmerge, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
  have hdim : 3 ≤ a + 2 + 1 := by omega
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨Kcore, R, F, ⟨W⟩⟩ := hmerge hne heq
    exact orbitFrameClass_splice_of_flowBandWinding hdim F W
  · obtain ⟨Kcore, R, F, ⟨W⟩⟩ := hsplit hne heq
    exact orbitFrameClass_splice_of_flowBandWinding hdim F W

/-- **Final capstone, geometric route.**  A pairing family plus one chart-local
flow band marking with an odd `SO(2)` angle ledger feed the complete production
saddle frontier.  No frame class equation and no abstract exterior square is
assumed anywhere: the Theorem 20 splice is derived from the local winding of a
band whose exterior transports are the actual critical-slab flow. -/
theorem productionMorseSaddleSupplies_final_of_chartFlowBand
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (KB : ProductionMorseSaddleChartFlowBandInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_final KA
    (productionMorseSaddleChartFrameSpliceInputs_of_chartFlowBandInputs KB)

end Submission
