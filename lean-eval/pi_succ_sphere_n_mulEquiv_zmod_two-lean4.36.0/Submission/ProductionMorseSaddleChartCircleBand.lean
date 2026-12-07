import Submission.ProductionMorseSaddleFlowBandExistence
import Submission.ProductionMorseEventEmbeddedGeometry

/-!
# The saddle band ledger, split into a chart-circle computation and a
localization statement

`ProductionMorseSaddleChartSafeFlowConjugateBandInputs a` is the residual
recommended by `Submission.ProductionMorseSaddleFlowBandExistence`: per
embedded saddle chart, a *geometric* flow band marking on the three actual
branch orbits whose band boundary frame loop is homotopic to a conjugate of
a chart-coset loop of odd winding.

By `SaddleFrameBandMarkingData.conjugateCosetBandLift_iff_bandClass` the
conjugate lift on a marking is *exactly* the statement that the band
comparison loop has stable class `1`.  So the residual is one `ZMod 2`
number per chart, and this file factors that number through the **chart
circle**.

## The chart circle

`StandardMorseEventAt.EmbeddedShrink.definiteCircleCurve` is the literal
radius-`r` circle of the event chart, transported by the chart parameter.
Nothing in its definition mentions the Morse index: it is available at a
saddle exactly as at a birth or a death, and by
`StandardMorseEventAt.definiteCircle_spatialDeriv_surjective` every one of
its points is spatially regular, since the chart isolates its center in the
critical locus.  Hence the canonical ambient Gram–Schmidt frame
`regularZeroFrame` is defined along it and closes up:
`EmbeddedShrink.chartCircleFrameLoop`, with stable class
`EmbeddedShrink.chartCircleFrameClass`.

At a *definite* event the chart circle lies in one slice and *is* the born
orbit, which is why `ProductionMorseDefiniteFrameClass` computes the class
directly and lands
`EmbeddedShrink.minimumSimpleClosedOrbitParam_frame_class_one`.  At a saddle
the chart circle crosses the critical slab: it meets each of the four
hyperbola quarters of the two adjacent slices, and the ambient frame along
it is the local `SO(2)` ledger of the saddle band.

## What this file does

Two independent inputs are separated.

* `ProductionMorseSaddleChartCircleFrameClassOne a` — the **local `SO(2)`
  ledger**: the ambient Gram–Schmidt frame around a saddle chart circle has
  stable class `1`.  This is the analogue of the definite computation, with
  the block angle running *backwards* (`modelFrameUnit_saddle_circle_eq_rotBlock`:
  formula (13) at a saddle is `rotBlock 2 a` read at the chart circle
  position, and the four `saddleQuarterIncrement` quarters accumulate one
  full turn of winding `−1`, which is odd, hence class `1`).

* `ProductionMorseSaddleChartBandCircleInputs a` — the **localization**: on
  the side the branch topology selects there is a geometric flow band marking
  on the three actual branch orbits whose band boundary frame loop has the
  same stable class as the chart circle frame loop.  Geometrically this says
  that the band boundary — four hyperbola quarters joined by four
  critical-slab flow lines — sweeps the chart circle once; it involves no
  frame computation at all.

`productionMorseSaddleChartSafeFlowConjugateBandInputs_of_chartBandCircle`
combines them into the committed residual, and
`productionMorseSaddleSupplies_of_chartCircleFrameClassOne_of_chartBandCircle`
into the complete production saddle frontier, together with
`ProductionMorseSaddlePairingFamily a`.

Neither input restates the other: the first mentions no orbit, no marking
and no flow, and the second mentions no angle, no winding and no
`SO(2)` block.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- Every point of an embedded chart circle of positive radius is spatially
regular: the chart isolates its center in the critical locus, and the circle
misses the center. -/
theorem chartCircle_regular (T : M.EmbeddedShrink)
    {r : ℝ} (hr : 0 < r) (hrrad : r < T.radius) (u : I) :
    Surjective (spatialDeriv C.G (T.definiteCircleCurve r hr hrrad u)) :=
  M.definiteCircle_spatialDeriv_surjective hr (hrrad.trans_le T.radius_le)

/-- **The chart circle frame loop.**  The canonical ambient Gram–Schmidt
frame `(τ, ∇g₁, …, ∇gₙ)` of the spatially regular zero surface, read along
the radius-`r` circle of the event chart.  At a saddle this is the frame
along the four hyperbola quarters of the two adjacent slices, joined through
the chart boundary. -/
def chartCircleFrameLoop (T : M.EmbeddedShrink)
    {r : ℝ} (hr : 0 < r) (hrrad : r < T.radius) :
    C(I, SOGroup (n + 1)) :=
  regularZeroFrame C.smooth (T.definiteCircleCurve r hr hrrad)
    (T.chartCircle_regular hr hrrad)

theorem chartCircleFrameLoop_closed (T : M.EmbeddedShrink)
    {r : ℝ} (hr : 0 < r) (hrrad : r < T.radius) :
    T.chartCircleFrameLoop hr hrrad 0 = T.chartCircleFrameLoop hr hrrad 1 :=
  regularZeroFrame_closed C.smooth (T.definiteCircleCurve r hr hrrad)
    (T.chartCircle_regular hr hrrad) (T.definiteCircleCurve_closed r hr hrrad)

/-- **The chart circle frame class**: one `ZMod 2` number per embedded event
chart and positive radius.  It is the entire local content of the saddle
band ledger. -/
def chartCircleFrameClass (T : M.EmbeddedShrink)
    {r : ℝ} (hr : 0 < r) (hrrad : r < T.radius) : ZMod 2 :=
  loopClassZ2 (T.chartCircleFrameLoop hr hrrad)
    (T.chartCircleFrameLoop_closed hr hrrad)

end StandardMorseEventAt.EmbeddedShrink

/-! ## The two separated inputs -/

/-- **The local `SO(2)` ledger of a saddle chart.**  The ambient Gram–Schmidt
frame around the circle of an embedded saddle chart has the nontrivial stable
class.

This is the saddle analogue of the definite computation of
`ProductionMorseDefiniteFrameClass`.  There the chart circle lies in a single
slice, is the born orbit, and formula (13) gives the block angle `+θ`
(`modelFrameUnit_minimum_circle`).  At a saddle the chart circle crosses the
critical slab and formula (13) gives the block angle `−θ`
(`modelFrameUnit_saddle_circle`, `modelFrameUnit_saddle_circle_eq_rotBlock`):
the four `saddleQuarterIncrement` quarters accumulate one full turn of
winding `−1`.  Both windings are odd, so both classes are `1`. -/
abbrev ProductionMorseSaddleChartCircleFrameClassOne (a : ℕ) :=
  ∀ {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (_hindex : M.index = .saddle)
    {ρ : ℝ} (hρ : 0 < ρ) (hρrad : ρ < T.radius),
    T.chartCircleFrameClass hρ hρrad = 1

/-- **The localization of the saddle band on its chart circle.**  Per
embedded saddle chart, cutting radius, level scale, tamed fields on the two
adjacent regular slices and a compact-core time field whose safe interval
already contains the level scale: on whichever side the branch topology
selects, a *geometric* flow band marking on the three actual branch orbits
whose band boundary frame loop has the same stable class as the chart circle
frame loop.

The band boundary is four hyperbola quarters — the chart-interior arcs of
the two before orbits and the two chart-interior arcs of the after orbit —
joined by the four frame paths along the actual critical-slab flow lines
through the marked cuts.  This input says that this closed circuit sweeps
the chart circle once; it mentions no angle, no winding, and no `SO(2)`
block, so it is disjoint from
`ProductionMorseSaddleChartCircleFrameClassOne`.

Compared with the committed `ProductionMorseSaddleChartFlowBandInputs` both
surpluses identified in `ProductionMorseSaddleFlowBandExistence` are absent:
the compact core, the field and the safe-scale inequality are *given*, and
the ledger is asked for only as an equality of stable classes. -/
abbrev ProductionMorseSaddleChartBandCircleInputs (a : ℕ) :=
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
        pathLoopClassZ2 F.toMarking.bandComparisonLoop =
          T.chartCircleFrameClass hρ hρrad) ∧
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
        pathLoopClassZ2 F.toMarking.bandComparisonLoop =
          T.chartCircleFrameClass hρ hρrad)

/-! ## Assembling the committed residual -/

/-- **The two inputs supply the recommended residual.**  A flow band marking
whose band comparison class equals the chart circle class, together with the
computation that the chart circle class is `1`, carries the conjugate
chart-coset lift by
`SaddleFrameBandMarkingData.conjugateCosetBandLift_of_bandClass`. -/
theorem productionMorseSaddleChartSafeFlowConjugateBandInputs_of_chartBandCircle
    {a : ℕ} (KL : ProductionMorseSaddleChartCircleFrameClassOne a)
    (KB : ProductionMorseSaddleChartBandCircleInputs a) :
    ProductionMorseSaddleChartSafeFlowConjugateBandInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
    r hr R hsafe
  have hdim : 3 ≤ a + 2 + 1 := by omega
  have hcircle : T.chartCircleFrameClass hρ hρrad = 1 := KL T hindex hρ hρrad
  obtain ⟨hmerge, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos r hr R hsafe
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨F, hF⟩ := hmerge hne heq
    exact ⟨F, F.toMarking.conjugateCosetBandLift_of_bandClass hdim
      (hF.trans hcircle)⟩
  · obtain ⟨F, hF⟩ := hsplit hne heq
    exact ⟨F, F.toMarking.conjugateCosetBandLift_of_bandClass hdim
      (hF.trans hcircle)⟩

/-- **Final capstone, chart-circle route.**  A pairing family, the local
`SO(2)` ledger of the saddle chart circle, and the localization of the band
boundary on that circle feed the complete production saddle frontier. -/
theorem productionMorseSaddleSupplies_of_chartCircleFrameClassOne_of_chartBandCircle
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (KL : ProductionMorseSaddleChartCircleFrameClassOne a)
    (KB : ProductionMorseSaddleChartBandCircleInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_final_of_chartSafeFlowConjugateBand KA
    (productionMorseSaddleChartSafeFlowConjugateBandInputs_of_chartBandCircle
      KL KB)

end Submission
