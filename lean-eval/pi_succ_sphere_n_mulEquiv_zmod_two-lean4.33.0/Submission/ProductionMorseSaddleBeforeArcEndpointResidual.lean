import Submission.ProductionMorseSaddleBeforeArcEndpointReduction

/-!
# The saddle side from the two chart-boundary endpoint memberships

This file replaces the two covering inclusions of the committed residual
`ProductionMorseSaddleBeforeArcCoveringTwoRadiusInputs` by the sharper, purely
*pointwise* statement they were reduced to in
`ProductionMorseSaddleBeforeArcEndpointReduction`:

> for the band `F` the pinned construction supplies, on each of the two before
> components,
>
> 1. the base point `F.beforeᵢParam.curve 0` of the transported exterior cut is
>    a point of the local branch segment at radius
>    `chronologicalSaddleEndpointParamRadius`,
> 2. that base point is neither of the two chart-boundary ends of the branch at
>    that radius, and
> 3. **both of those chart-boundary ends lie on the transported exterior cut
>    itself.**

`SaddleBandBeforeNegativeArcEndpoints` / `…Positive…` name the conjunction of
the three, and
`productionMorseSaddleSupplies_of_beforeArcEndpoints` closes the whole saddle
side — and hence the whole project — from the resulting residual.

The reduction is the circle-arc lemma of
`ProductionMorseSaddleBeforeArcCircleCut`: an embedded arc on a circle which
meets both marks of a two-mark marking and does not *start* at a mark must
contain the whole cut which misses its starting point.  Items 1 and 2 say
exactly that the starting point lies in the interior of the local-segment cut,
and item 3 that the arc meets both marks.

Items 1 and 2 are consequences of `exists_saddleEndpointLevelParamCapture`
(the base point of the transported cut is the twice-flowed chart-boundary end
recorded by `Rebased*BandProvenance`, whose captured chart parameter has norm
*strictly* below `chronologicalSaddleEndpointParamRadius`) together with
`spacePart_param_mem_own_saddleNegativeSpatialSegment` and
`spacePart_param_ne_saddleNegativeBoundaryEnd_of_norm_lt`.  Item 3 is the
remaining geometric content of the saddle side.

Note that no metric comparison between the chart image and the cover radius
occurs anywhere in this reduction; that comparison is unavailable
(`le_dist_of_cover_of_norm_eq`) and refuted every earlier route.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## The endpoint conditions of a band -/

namespace StandardMorseEventAt.EmbeddedShrink

section Endpoints

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}
variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C.toLevelCobordismData K}
variable {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
variable {Vafter : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **The three endpoint conditions of a merge-side band**, for both before
components at once.

For each `i`, the base point of the `i`-th transported exterior cut is an
interior point of the local branch segment of `eᵢ` at radius `ρ`, and both
chart-boundary ends of that branch at radius `ρ` lie on the cut. -/
def SaddleBandBeforeNegativeArcEndpoints
    (T : M.EmbeddedShrink) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (e₁ e₂ : SaddleBranch)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  ((F.before₁Param.curve 0 ∈
      Set.range (T.saddleNegativeSpatialSegment e₁ ρ s hρ hs hρrad) ∧
    (∀ e : SaddleBranch, F.before₁Param.curve 0 ≠
      spacePart (M.saddleNegativeBoundaryEnd e₁ e ρ s)) ∧
    (∀ e : SaddleBranch,
      spacePart (M.saddleNegativeBoundaryEnd e₁ e ρ s) ∈
        Set.range (halfArc F.before₁Param))) ∧
    (F.before₂Param.curve 0 ∈
      Set.range (T.saddleNegativeSpatialSegment e₂ ρ s hρ hs hρrad) ∧
    (∀ e : SaddleBranch, F.before₂Param.curve 0 ≠
      spacePart (M.saddleNegativeBoundaryEnd e₂ e ρ s)) ∧
    (∀ e : SaddleBranch,
      spacePart (M.saddleNegativeBoundaryEnd e₂ e ρ s) ∈
        Set.range (halfArc F.before₂Param))))

/-- **The three endpoint conditions of a split-side band.** -/
def SaddleBandBeforePositiveArcEndpoints
    (T : M.EmbeddedShrink) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (e₁ e₂ : SaddleBranch)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  ((F.before₁Param.curve 0 ∈
      Set.range (T.saddlePositiveSpatialSegment e₁ ρ s hρ hs hρrad) ∧
    (∀ e : SaddleBranch, F.before₁Param.curve 0 ≠
      spacePart (M.saddlePositiveBoundaryEnd e₁ e ρ s)) ∧
    (∀ e : SaddleBranch,
      spacePart (M.saddlePositiveBoundaryEnd e₁ e ρ s) ∈
        Set.range (halfArc F.before₁Param))) ∧
    (F.before₂Param.curve 0 ∈
      Set.range (T.saddlePositiveSpatialSegment e₂ ρ s hρ hs hρrad) ∧
    (∀ e : SaddleBranch, F.before₂Param.curve 0 ≠
      spacePart (M.saddlePositiveBoundaryEnd e₂ e ρ s)) ∧
    (∀ e : SaddleBranch,
      spacePart (M.saddlePositiveBoundaryEnd e₂ e ρ s) ∈
        Set.range (halfArc F.before₂Param))))

end Endpoints

end StandardMorseEventAt.EmbeddedShrink

/-! ## The endpoint form of the residual -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

def ChronologicalSaddleBeforeArcEndpointBandTwoRadius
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
            SaddleBandBeforeCutsPinned F ∧
            (D.chronologicalEventEmbeddedShrink t
                ht).SaddleBandBeforeNegativeArcEndpoints
              (D.chronologicalSaddleEndpointParamRadius_pos t ht)
              (D.shortScale_sq_lt_endpointParam_sq t ht
                (D.bandCaptureScale_pos t ht)
                (D.bandCaptureScale_lt_window t ht))
              (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
              e₁ e₂ F) ∧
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
            SaddleBandBeforeCutsPinned F ∧
            (D.chronologicalEventEmbeddedShrink t
                ht).SaddleBandBeforePositiveArcEndpoints
              (D.chronologicalSaddleEndpointParamRadius_pos t ht)
              (D.shortScale_sq_lt_endpointParam_sq t ht
                (D.bandCaptureScale_pos t ht)
                (D.bandCaptureScale_lt_window t ht))
              (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
              e₁ e₂ F)

end ValueSeparatedSignedMorsePackage

/-- The endpoint residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleBeforeArcEndpointTwoRadiusInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleBeforeArcEndpointBandTwoRadius t ht hindex

/-- **The endpoint residual implies the committed covering residual.** -/
theorem productionMorseSaddleBeforeArcCoveringTwoRadiusInputs_of_endpoints
    {a : ℕ} (KE : ProductionMorseSaddleBeforeArcEndpointTwoRadiusInputs a) :
    ProductionMorseSaddleBeforeArcCoveringTwoRadiusInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hs0 : D.bandCaptureScale t ht ≠ 0 := ne_of_gt hb
  have hle : D.chronologicalSaddleBoundaryRadius t ht ≤
      D.chronologicalSaddleEndpointParamRadius t ht :=
    (D.chronologicalSaddleBoundaryRadius_lt_endpointParamRadius t ht).le
  constructor
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hend⟩ :=
      (KE C D t ht hindex Vneg Vpos).1 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov, hpin,
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleBandBeforeArcsCovering_of_endpoints_merge hindex hs0
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht hb hbw)
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        hle F hpin hend.1.1 hend.1.2.1 hend.1.2.2
        hend.2.1 hend.2.2.1 hend.2.2.2⟩
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hend⟩ :=
      (KE C D t ht hindex Vneg Vpos).2 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov, hpin,
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleBandBeforeArcsCovering_of_endpoints_split hindex hs0
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht hb hbw)
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        hle F hpin hend.1.1 hend.1.2.1 hend.1.2.2
        hend.2.1 hend.2.2.1 hend.2.2.2⟩

/-- **The whole saddle side from the endpoint residual alone.** -/
theorem productionMorseSaddleSupplies_of_beforeArcEndpoints {a : ℕ}
    (KE : ProductionMorseSaddleBeforeArcEndpointTwoRadiusInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_beforeArcCoveringTwoRadius
    (productionMorseSaddleBeforeArcCoveringTwoRadiusInputs_of_endpoints KE)

end Submission
