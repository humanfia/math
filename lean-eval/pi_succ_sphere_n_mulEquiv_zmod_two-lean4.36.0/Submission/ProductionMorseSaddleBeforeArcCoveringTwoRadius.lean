import Submission.ProductionMorseSaddleBeforeArcTwoRadius

/-!
# The set-level and covering before-arc residuals at the larger segment radius

Same three layers as `ProductionMorseSaddleBeforeArcSegments` and
`ProductionMorseSaddleBeforeArcCovering`, with the two local branch segments
taken at `chronologicalSaddleEndpointParamRadius` instead of
`chronologicalSaddleBoundaryRadius`.

The marking, the orbit indices, the provenance and the four connectors are
unchanged — only the radius at which the two before complementary arcs are read
grows, which is admissible by `ProductionMorseSaddleOctagonTwoRadius`, and is
*necessary*: the endpoints of those arcs are backward slab-flow images of chart
boundary ends of parameter norm `chronologicalSaddleBoundaryRadius`, whose own
parameter norm is bounded only by `chronologicalSaddleEndpointParamRadius`
(`exists_saddleEndpointLevelParamCapture`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- The level scale stays below the larger segment radius as well. -/
theorem shortScale_sq_lt_endpointParam_sq
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {b : ℝ} (hb : 0 < b)
    (hbw : b < D.chronologicalWindowRadius t ht) :
    b ^ 2 < D.chronologicalSaddleEndpointParamRadius t ht ^ 2 := by
  have h1 := D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw
  have h2 := D.chronologicalSaddleBoundaryRadius_lt_endpointParamRadius t ht
  have h3 := D.chronologicalSaddleBoundaryRadius_pos t ht
  nlinarith

def ChronologicalSaddleBeforeArcSegmentBandTwoRadius
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) : Prop :=
  ∀ (Vneg : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
        (D.bandCaptureScale t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (Vpos : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
        (D.bandCaptureScale t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)))),
    ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg ≠
        (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg →
      (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos =
        (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos →
      ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
        ∃ F : SaddleFlowBandMarking (D.bandTimeField t ht)
            (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
            ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex e₁ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
            ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex e₂ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
            ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos),
          (D.chronologicalEventEmbeddedShrink t ht).RebasedMergeBandProvenance
              hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht))
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
          (D.bandTimeField t ht) F ∧
            SaddleBandBeforeArcsInRange F
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeSpatialSegment e₁
                (D.chronologicalSaddleEndpointParamRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleEndpointParamRadius_pos t ht)
                (D.shortScale_sq_lt_endpointParam_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)))
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeSpatialSegment e₂
                (D.chronologicalSaddleEndpointParamRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleEndpointParamRadius_pos t ht)
                (D.shortScale_sq_lt_endpointParam_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)))) ∧
    ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos ≠
        (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos →
      (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg =
        (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg →
      ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
        ∃ F : SaddleFlowBandMarking (D.bandTimeField t ht)
            (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos Vneg
            ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex e₁ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
            ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex e₂ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
            ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg),
          (D.chronologicalEventEmbeddedShrink t ht).RebasedSplitBandProvenance
              hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht))
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
          (D.bandTimeField t ht) F ∧
            SaddleBandBeforeArcsInRange F
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveSpatialSegment e₁
                (D.chronologicalSaddleEndpointParamRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleEndpointParamRadius_pos t ht)
                (D.shortScale_sq_lt_endpointParam_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)))
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveSpatialSegment e₂
                (D.chronologicalSaddleEndpointParamRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleEndpointParamRadius_pos t ht)
                (D.shortScale_sq_lt_endpointParam_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht))))

end ValueSeparatedSignedMorsePackage

/-- The set-level before-arc residual at the larger segment radius. -/
abbrev ProductionMorseSaddleBeforeArcSegmentTwoRadiusInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleBeforeArcSegmentBandTwoRadius t ht hindex

/-- **The set-level residual implies the chart-locality residual.** -/
theorem productionMorseSaddleBeforeArcBandInputs_of_segmentsTwoRadius {a : ℕ}
    (KS : ProductionMorseSaddleBeforeArcSegmentTwoRadiusInputs a) :
    ProductionMorseSaddleBeforeArcBandTwoRadiusInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hs0 : D.bandCaptureScale t ht ≠ 0 := ne_of_gt hb
  constructor
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hseg⟩ := (KS C D t ht hindex Vneg Vpos).1 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov,
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleBandBeforeArcsChartLocal_of_negativeSegments hindex
        (D.chronologicalSaddleEndpointParamRadius_pos t ht) hs0
        (D.shortScale_sq_lt_endpointParam_sq t ht hb
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht) F hseg⟩
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hseg⟩ := (KS C D t ht hindex Vneg Vpos).2 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov,
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleBandBeforeArcsChartLocal_of_positiveSegments hindex
        (D.chronologicalSaddleEndpointParamRadius_pos t ht) hs0
        (D.shortScale_sq_lt_endpointParam_sq t ht hb
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht) F hseg⟩

/-- **The whole saddle side from the set-level before-arc residual.** -/
theorem productionMorseSaddleSupplies_of_beforeArcSegmentsTwoRadius {a : ℕ}
    (KS : ProductionMorseSaddleBeforeArcSegmentTwoRadiusInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_beforeArcBandTwoRadius
    (productionMorseSaddleBeforeArcBandInputs_of_segmentsTwoRadius KS)

namespace ValueSeparatedSignedMorsePackage

def ChronologicalSaddleBeforeArcCoveringBandTwoRadius
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) : Prop :=
  ∀ (Vneg : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
        (D.bandCaptureScale t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (Vpos : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
        (D.bandCaptureScale t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)))),
    ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg ≠
        (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg →
      (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos =
        (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos →
      ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
        ∃ F : SaddleFlowBandMarking (D.bandTimeField t ht)
            (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
            ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex e₁ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
            ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex e₂ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
            ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos),
          (D.chronologicalEventEmbeddedShrink t ht).RebasedMergeBandProvenance
              hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht))
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
          (D.bandTimeField t ht) F ∧
            SaddleBandBeforeCutsPinned F ∧ SaddleBandBeforeArcsCovering F
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeSpatialSegment e₁
                (D.chronologicalSaddleEndpointParamRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleEndpointParamRadius_pos t ht)
                (D.shortScale_sq_lt_endpointParam_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)))
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeSpatialSegment e₂
                (D.chronologicalSaddleEndpointParamRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleEndpointParamRadius_pos t ht)
                (D.shortScale_sq_lt_endpointParam_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)))) ∧
    ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos ≠
        (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos →
      (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg =
        (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg →
      ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
        ∃ F : SaddleFlowBandMarking (D.bandTimeField t ht)
            (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos Vneg
            ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex e₁ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
            ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
          hindex e₂ (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
            ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
          hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg),
          (D.chronologicalEventEmbeddedShrink t ht).RebasedSplitBandProvenance
              hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht))
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
          (D.bandTimeField t ht) F ∧
            SaddleBandBeforeCutsPinned F ∧ SaddleBandBeforeArcsCovering F
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveSpatialSegment e₁
                (D.chronologicalSaddleEndpointParamRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleEndpointParamRadius_pos t ht)
                (D.shortScale_sq_lt_endpointParam_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)))
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveSpatialSegment e₂
                (D.chronologicalSaddleEndpointParamRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleEndpointParamRadius_pos t ht)
                (D.shortScale_sq_lt_endpointParam_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht))))

end ValueSeparatedSignedMorsePackage

/-- The covering before-arc residual at the larger segment radius. -/
abbrev ProductionMorseSaddleBeforeArcCoveringTwoRadiusInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleBeforeArcCoveringBandTwoRadius t ht hindex

/-- **The covering residual implies the set-level residual.** -/
theorem productionMorseSaddleBeforeArcSegmentInputs_of_coveringTwoRadius {a : ℕ}
    (KC : ProductionMorseSaddleBeforeArcCoveringTwoRadiusInputs a) :
    ProductionMorseSaddleBeforeArcSegmentTwoRadiusInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  constructor
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hcov⟩ :=
      (KC C D t ht hindex Vneg Vpos).1 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov,
      saddleBandBeforeArcsInRange_of_covering F hpin
        ((D.chronologicalEventEmbeddedShrink t
            ht).isClosed_range_saddleNegativeSpatialSegment e₁
          (D.chronologicalSaddleEndpointParamRadius_pos t ht)
          (D.shortScale_sq_lt_endpointParam_sq t ht hb
            (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht))
        ((D.chronologicalEventEmbeddedShrink t
            ht).isClosed_range_saddleNegativeSpatialSegment e₂
          (D.chronologicalSaddleEndpointParamRadius_pos t ht)
          (D.shortScale_sq_lt_endpointParam_sq t ht hb
            (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht))
        hcov⟩
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hcov⟩ :=
      (KC C D t ht hindex Vneg Vpos).2 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov,
      saddleBandBeforeArcsInRange_of_covering F hpin
        ((D.chronologicalEventEmbeddedShrink t
            ht).isClosed_range_saddlePositiveSpatialSegment e₁
          (D.chronologicalSaddleEndpointParamRadius_pos t ht)
          (D.shortScale_sq_lt_endpointParam_sq t ht hb
            (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht))
        ((D.chronologicalEventEmbeddedShrink t
            ht).isClosed_range_saddlePositiveSpatialSegment e₂
          (D.chronologicalSaddleEndpointParamRadius_pos t ht)
          (D.shortScale_sq_lt_endpointParam_sq t ht hb
            (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht))
        hcov⟩

/-- **The whole saddle side from the covering residual alone.** -/
theorem productionMorseSaddleSupplies_of_beforeArcCoveringTwoRadius {a : ℕ}
    (KC : ProductionMorseSaddleBeforeArcCoveringTwoRadiusInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_beforeArcSegmentsTwoRadius
    (productionMorseSaddleBeforeArcSegmentInputs_of_coveringTwoRadius KC)

end Submission
