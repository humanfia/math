import Submission.ProductionMorseSaddleChartCircleFrameClass
import Submission.ProductionMorseSaddlePairingFamilyExistence

/-!
# The saddle side from one arc-transport datum

`ProductionMorseSaddleChartCircleFrameClass` proved the local `SO(2)` ledger
of a saddle chart: the ambient Gram–Schmidt frame around the chart circle has
stable class `1`.  What is left of the saddle frontier is therefore the
*localization* input `ProductionMorseSaddleChartBandCircleInputs`, which says
that the band boundary frame loop of a geometric flow band marking has the
same stable class as that chart circle.

This file writes that input in the exact shape in which the geometry has to
be supplied, namely on a marking produced by the committed constructor
`SaddleFlowBandMarking.ofChartArcTransport` (and by its split mirror
`ofChartArcTransportSplit`, added here): eight cut parameters on the three
canonical intrinsic branch orbit parametrizations, two compact-core
memberships, and the two arc transport identities saying that flowing the two
chart-exterior subarcs of the after orbit across the critical slab — by the
total time `∓ 2 s²` — runs them along the two chart-exterior subarcs of the
two before orbits.

`ProductionMorseSaddleChartBandArcInputs a` is that datum together with the
single `ZMod 2` comparison, and
`productionMorseSaddleSupplies_of_chartBandArc` turns it, alone, into the
complete production saddle frontier: the pairing family is discharged by
`productionMorseSaddlePairingFamily` and the angle ledger by
`productionMorseSaddleChartCircleFrameClassOne`.

Nothing about frames, angles, windings, cosets or homotopy classes of `SO`
loops occurs in the remaining hypothesis beyond the one comparison of stable
classes; everything else in it is the flow of the critical slab.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

variable {n : ℕ}
variable {C : LevelCobordismData n} {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}

namespace SaddleFlowBandMarking

/-- **The split mirror of the chart constructor.**  On the split side the two
branch orbits sit on the *upper* slice `tcoord center + s ²` and the merged
orbit on the lower one, so the two symmetric flow times are `± s²` and the
total flow time across the critical slab is `+2 s²`.

This is `SaddleFlowBandMarking.ofChartArcTransport` with the two slices
exchanged; as there, no frame, no homotopy class and no `flowShift`
bookkeeping appears in the hypotheses. -/
def ofChartArcTransportSplit {R : CompactTimeTamedField C K}
    {center : EuclideanSpace ℝ (Fin (n + 2))} {s : ℝ}
    {hregneg : sliceRegular C.G (tcoord center - s ^ 2)}
    {hregpos : sliceRegular C.G (tcoord center + s ^ 2)}
    {Vneg : TamedField
      (SlabTamedField.sliceFLSAt C (tcoord center - s ^ 2) hregneg)}
    {Vpos : TamedField
      (SlabTamedField.sliceFLSAt C (tcoord center + s ^ 2) hregpos)}
    {Opos₁ Opos₂ : Vpos.OrbitIndex} {Oneg : Vneg.OrbitIndex}
    (hsafe : s ^ 2 ≤ R.safeTime)
    (afterCut₀ afterCut₁ afterCut₂ afterCut₃ : I)
    (before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁ : I)
    (mem₁ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vneg.intrinsicSimpleClosedOrbitParam Oneg).curve
              (Set.Icc.convexComb afterCut₀ afterCut₁ q))
            (tcoord center - s ^ 2))
          (s ^ 2) ∈ K)
    (mem₂ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vneg.intrinsicSimpleClosedOrbitParam Oneg).curve
              (Set.Icc.convexComb afterCut₂ afterCut₃ q))
            (tcoord center - s ^ 2))
          (s ^ 2) ∈ K)
    (transport₁ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vneg.intrinsicSimpleClosedOrbitParam Oneg).curve
              (Set.Icc.convexComb afterCut₀ afterCut₁ q))
            (tcoord center - s ^ 2))
          (2 * s ^ 2) =
        cobSpaceTime
          ((Vpos.intrinsicSimpleClosedOrbitParam Opos₁).curve
            (Set.Icc.convexComb before₁Cut₀ before₁Cut₁ q))
          (tcoord center + s ^ 2))
    (transport₂ : ∀ q : I,
      R.base.flow
          (cobSpaceTime
            ((Vneg.intrinsicSimpleClosedOrbitParam Oneg).curve
              (Set.Icc.convexComb afterCut₂ afterCut₃ q))
            (tcoord center - s ^ 2))
          (2 * s ^ 2) =
        cobSpaceTime
          ((Vpos.intrinsicSimpleClosedOrbitParam Opos₂).curve
            (Set.Icc.convexComb before₂Cut₀ before₂Cut₁ q))
          (tcoord center + s ^ 2)) :
    SaddleFlowBandMarking R hregpos hregneg Vpos Vneg Opos₁ Opos₂ Oneg :=
  SaddleFlowBandMarking.ofIntrinsicArcTransport (s ^ 2) (-(s ^ 2))
    (by rw [abs_of_nonneg (sq_nonneg s)]; exact hsafe)
    (by rw [abs_neg, abs_of_nonneg (sq_nonneg s)]; exact hsafe)
    afterCut₀ afterCut₁ afterCut₂ afterCut₃
    before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁
    (fun q => by rw [neg_neg]; exact mem₁ q)
    (fun q => by rw [neg_neg]; exact mem₂ q)
    (fun q => by
      rw [show (s ^ 2 - -(s ^ 2) : ℝ) = 2 * s ^ 2 from by ring]
      exact transport₁ q)
    (fun q => by
      rw [show (s ^ 2 - -(s ^ 2) : ℝ) = 2 * s ^ 2 from by ring]
      exact transport₂ q)

end SaddleFlowBandMarking

/-! ## The arc-transport form of the remaining saddle residual -/

/-- **The remaining saddle residual, in arc-transport form.**  Per embedded
saddle chart, cutting radius, level scale, tamed fields on the two adjacent
regular slices, and a compact-core time field whose safe interval already
contains the level scale: on whichever side the branch topology selects,

* eight cut parameters on the three canonical intrinsic branch orbit
  parametrizations,
* two compact-core memberships for the backward flow of the two
  chart-exterior after subarcs,
* the two arc transport identities — flowing those subarcs across the whole
  critical slab runs them along the two chart-exterior subarcs of the two
  before orbits,

and, for the flow band marking these data determine through
`SaddleFlowBandMarking.ofChartArcTransport` (respectively
`ofChartArcTransportSplit`), the single statement that its band boundary
frame loop has the *same stable class* as the frame loop around the chart
circle.

That last clause is the localization of the saddle band on its chart circle:
the band boundary — the four hyperbola quarters joined by the four
critical-slab flow lines through the marked cuts — sweeps the chart circle
once.  Its `SO(2)` content has already been computed:
`productionMorseSaddleChartCircleFrameClassOne` evaluates the chart circle
class to `1`. -/
abbrev ProductionMorseSaddleChartBandArcInputs (a : ℕ) :=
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
    (hsafe : s ^ 2 ≤ R.safeTime),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      ∃ (afterCut₀ afterCut₁ afterCut₂ afterCut₃ : I)
        (before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁ : I)
        (mem₁ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vpos.intrinsicSimpleClosedOrbitParam
                    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregpos Vpos)).curve
                  (Set.Icc.convexComb afterCut₀ afterCut₁ q))
                (tcoord center + s ^ 2))
              (-(s ^ 2)) ∈
            criticalSliceExteriorCore C.toLevelCobordismData center
              (tcoord center) r)
        (mem₂ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vpos.intrinsicSimpleClosedOrbitParam
                    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregpos Vpos)).curve
                  (Set.Icc.convexComb afterCut₂ afterCut₃ q))
                (tcoord center + s ^ 2))
              (-(s ^ 2)) ∈
            criticalSliceExteriorCore C.toLevelCobordismData center
              (tcoord center) r)
        (transport₁ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vpos.intrinsicSimpleClosedOrbitParam
                    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregpos Vpos)).curve
                  (Set.Icc.convexComb afterCut₀ afterCut₁ q))
                (tcoord center + s ^ 2))
              (-(2 * s ^ 2)) =
            cobSpaceTime
              ((Vneg.intrinsicSimpleClosedOrbitParam
                  (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                    hρ hs hρrad hregneg Vneg)).curve
                (Set.Icc.convexComb before₁Cut₀ before₁Cut₁ q))
              (tcoord center - s ^ 2))
        (transport₂ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vpos.intrinsicSimpleClosedOrbitParam
                    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregpos Vpos)).curve
                  (Set.Icc.convexComb afterCut₂ afterCut₃ q))
                (tcoord center + s ^ 2))
              (-(2 * s ^ 2)) =
            cobSpaceTime
              ((Vneg.intrinsicSimpleClosedOrbitParam
                  (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s
                    hρ hs hρrad hregneg Vneg)).curve
                (Set.Icc.convexComb before₂Cut₀ before₂Cut₁ q))
              (tcoord center - s ^ 2)),
        pathLoopClassZ2
            (SaddleFlowBandMarking.ofChartArcTransport (R := R)
              (Oneg₁ := T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                hρ hs hρrad hregneg Vneg)
              (Oneg₂ := T.saddleNegativeBranchOrbitIndex hindex .positive ρ s
                hρ hs hρrad hregneg Vneg)
              (Opos := T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                hρ hs hρrad hregpos Vpos)
              hsafe afterCut₀ afterCut₁ afterCut₂ afterCut₃
              before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁
              mem₁ mem₂ transport₁ transport₂).toMarking.bandComparisonLoop =
          T.chartCircleFrameClass hρ hρrad) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ (afterCut₀ afterCut₁ afterCut₂ afterCut₃ : I)
        (before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁ : I)
        (mem₁ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vneg.intrinsicSimpleClosedOrbitParam
                    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregneg Vneg)).curve
                  (Set.Icc.convexComb afterCut₀ afterCut₁ q))
                (tcoord center - s ^ 2))
              (s ^ 2) ∈
            criticalSliceExteriorCore C.toLevelCobordismData center
              (tcoord center) r)
        (mem₂ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vneg.intrinsicSimpleClosedOrbitParam
                    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregneg Vneg)).curve
                  (Set.Icc.convexComb afterCut₂ afterCut₃ q))
                (tcoord center - s ^ 2))
              (s ^ 2) ∈
            criticalSliceExteriorCore C.toLevelCobordismData center
              (tcoord center) r)
        (transport₁ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vneg.intrinsicSimpleClosedOrbitParam
                    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregneg Vneg)).curve
                  (Set.Icc.convexComb afterCut₀ afterCut₁ q))
                (tcoord center - s ^ 2))
              (2 * s ^ 2) =
            cobSpaceTime
              ((Vpos.intrinsicSimpleClosedOrbitParam
                  (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                    hρ hs hρrad hregpos Vpos)).curve
                (Set.Icc.convexComb before₁Cut₀ before₁Cut₁ q))
              (tcoord center + s ^ 2))
        (transport₂ : ∀ q : I,
          R.base.flow
              (cobSpaceTime
                ((Vneg.intrinsicSimpleClosedOrbitParam
                    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                      hρ hs hρrad hregneg Vneg)).curve
                  (Set.Icc.convexComb afterCut₂ afterCut₃ q))
                (tcoord center - s ^ 2))
              (2 * s ^ 2) =
            cobSpaceTime
              ((Vpos.intrinsicSimpleClosedOrbitParam
                  (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s
                    hρ hs hρrad hregpos Vpos)).curve
                (Set.Icc.convexComb before₂Cut₀ before₂Cut₁ q))
              (tcoord center + s ^ 2)),
        pathLoopClassZ2
            (SaddleFlowBandMarking.ofChartArcTransportSplit (R := R)
              (Opos₁ := T.saddlePositiveBranchOrbitIndex hindex .negative ρ s
                hρ hs hρrad hregpos Vpos)
              (Opos₂ := T.saddlePositiveBranchOrbitIndex hindex .positive ρ s
                hρ hs hρrad hregpos Vpos)
              (Oneg := T.saddleNegativeBranchOrbitIndex hindex .negative ρ s
                hρ hs hρrad hregneg Vneg)
              hsafe afterCut₀ afterCut₁ afterCut₂ afterCut₃
              before₁Cut₀ before₁Cut₁ before₂Cut₀ before₂Cut₁
              mem₁ mem₂ transport₁ transport₂).toMarking.bandComparisonLoop =
          T.chartCircleFrameClass hρ hρrad)

/-- The arc-transport form of the residual implies the marking-free one:
forget which marking realizes the class comparison. -/
theorem productionMorseSaddleChartBandCircleInputs_of_chartBandArcInputs
    {a : ℕ} (KB : ProductionMorseSaddleChartBandArcInputs a) :
    ProductionMorseSaddleChartBandCircleInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos
    r hr R hsafe
  obtain ⟨hmerge, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos r hr R hsafe
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨c₀, c₁, c₂, c₃, d₀, d₁, e₀, e₁, m₁, m₂, t₁, t₂, hclass⟩ :=
      hmerge hne heq
    exact ⟨_, hclass⟩
  · obtain ⟨c₀, c₁, c₂, c₃, d₀, d₁, e₀, e₁, m₁, m₂, t₁, t₂, hclass⟩ :=
      hsplit hne heq
    exact ⟨_, hclass⟩

/-- **The whole saddle side from one arc-transport datum.**  The pairing
family is `productionMorseSaddlePairingFamily`; the local `SO(2)` angle
ledger is `productionMorseSaddleChartCircleFrameClassOne`; the exterior
transports are the actual critical-slab flow.  What remains is exactly the
chart-local geometry of the saddle band and its single stable-class
comparison with the chart circle. -/
theorem productionMorseSaddleSupplies_of_chartBandArc
    {a : ℕ} (KB : ProductionMorseSaddleChartBandArcInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_chartBandCircle
    (productionMorseSaddlePairingFamily a)
    (productionMorseSaddleChartBandCircleInputs_of_chartBandArcInputs KB)

/-- The marking-free residual already suffices, with the pairing family and
the chart-circle ledger both discharged. -/
theorem productionMorseSaddleSupplies_of_chartBandCircle'
    {a : ℕ} (KB : ProductionMorseSaddleChartBandCircleInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_chartBandCircle
    (productionMorseSaddlePairingFamily a) KB

end Submission
