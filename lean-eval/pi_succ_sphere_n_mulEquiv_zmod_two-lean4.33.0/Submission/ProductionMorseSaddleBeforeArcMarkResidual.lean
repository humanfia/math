import Submission.ProductionMorseSaddleBeforeArcBaseCapture

/-!
# The saddle side from the two mark memberships alone

`ProductionMorseSaddleBeforeArcBaseCapture` discharged the first two of the
three endpoint conditions.  What remains of the whole saddle side — and hence
of the whole project — is the single membership statement

> **the two chart-boundary ends of each before branch at radius
> `chronologicalSaddleEndpointParamRadius` lie on that component's transported
> exterior cut.**

`SaddleBandBeforeNegativeArcMarks` / `…Positive…` name it,
`ChronologicalSaddleBeforeArcMarkBandTwoRadius` is the residual carrying it,
and `productionMorseSaddleSupplies_of_beforeArcMarks` closes the saddle side
from it.

## Why this is the sharp form

`SaddleBandBeforeArcsCovering` asks that the transported exterior cut cover the
*open* complement of the local branch segment.  Since the cut is a compact —
hence closed — arc, that is equivalent to its covering the closed complementary
cyclic cut, whose two endpoints are exactly the two chart-boundary ends named
here.  So the residual of this file is neither stronger nor weaker than the
committed covering residual for the band the construction supplies: it is the
same statement read at the two endpoints, from which
`ProductionMorseSaddleBeforeArcCircleCut` recovers the whole inclusion by the
circle-arc dichotomy.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## The mark conditions of a band -/

namespace StandardMorseEventAt.EmbeddedShrink

section Marks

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

/-- **The mark condition of a merge-side band.**  Both chart-boundary ends of
each before branch at radius `ρ` lie on that component's transported exterior
cut. -/
def SaddleBandBeforeNegativeArcMarks
    (T : M.EmbeddedShrink) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (e₁ e₂ : SaddleBranch)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  (∀ e : SaddleBranch,
      spacePart (M.saddleNegativeBoundaryEnd e₁ e ρ s) ∈
        Set.range (halfArc F.before₁Param)) ∧
    (∀ e : SaddleBranch,
      spacePart (M.saddleNegativeBoundaryEnd e₂ e ρ s) ∈
        Set.range (halfArc F.before₂Param))

/-- **The mark condition of a split-side band.** -/
def SaddleBandBeforePositiveArcMarks
    (T : M.EmbeddedShrink) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (e₁ e₂ : SaddleBranch)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  (∀ e : SaddleBranch,
      spacePart (M.saddlePositiveBoundaryEnd e₁ e ρ s) ∈
        Set.range (halfArc F.before₁Param)) ∧
    (∀ e : SaddleBranch,
      spacePart (M.saddlePositiveBoundaryEnd e₂ e ρ s) ∈
        Set.range (halfArc F.before₂Param))

end Marks

end StandardMorseEventAt.EmbeddedShrink

/-! ## Discharging the base-point conditions -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **The base point of a merge-side transported exterior cut is an interior
point of its own local branch segment.** -/
theorem beforeArcBase_interior_merge
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (Vneg : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
        (D.bandCaptureScale t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (hne : (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg ≠
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg)
    (e : SaddleBranch)
    (P : SimpleClosedOrbitParam
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
        (D.bandCaptureScale t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))) Vneg)
    (horb : P.curve 0 ∈ (((D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex hindex e
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg : Vneg.OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (p : SaddleBranch × SaddleBranch)
    {arc0 : EuclideanSpace ℝ (Fin (n + 2))}
    (harcK : arc0 ∈ criticalSliceExteriorCore
      D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventCenter t ht)
      (tcoord (D.position.eventCenter t ht)) (D.bandCoverRadius t ht / 2))
    (hsrc : arc0 = (D.bandTimeField t ht).base.flow
      ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      (-(D.bandCaptureScale t ht ^ 2)))
    (hflow : (D.bandTimeField t ht).base.flow arc0
        (-(D.bandCaptureScale t ht ^ 2)) =
      cobSpaceTime (P.curve 0)
        (D.shortBeforeTimeAt t ht (D.bandCaptureScale t ht))) :
    P.curve 0 ∈ Set.range ((D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeSpatialSegment e
      (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
        (D.bandCaptureScale_lt_window t ht))
      (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)) ∧
    ∀ e' : SaddleBranch, P.curve 0 ≠ spacePart
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd e e'
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)) := by
  obtain ⟨u, hu, hup⟩ := D.exists_paramCapture_positiveEnd t ht hindex p harcK
    hsrc (by rw [abs_neg, abs_of_nonneg (sq_nonneg _)])
  refine D.mem_segment_and_ne_boundaryEnd_of_paramCapture_negative t ht hindex
    Vneg hne e hu ?_ horb
  rw [hup, hflow]
  rfl

/-- **The split-side counterpart.** -/
theorem beforeArcBase_interior_split
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (Vpos : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
        (D.bandCaptureScale t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (hne : (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos ≠
      (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos)
    (e : SaddleBranch)
    (P : SimpleClosedOrbitParam
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
        (D.bandCaptureScale t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))) Vpos)
    (horb : P.curve 0 ∈ (((D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex hindex e
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos : Vpos.OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (p : SaddleBranch × SaddleBranch)
    {arc0 : EuclideanSpace ℝ (Fin (n + 2))}
    (harcK : arc0 ∈ criticalSliceExteriorCore
      D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventCenter t ht)
      (tcoord (D.position.eventCenter t ht)) (D.bandCoverRadius t ht / 2))
    (hsrc : arc0 = (D.bandTimeField t ht).base.flow
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      (-(-(D.bandCaptureScale t ht ^ 2))))
    (hflow : (D.bandTimeField t ht).base.flow arc0
        (D.bandCaptureScale t ht ^ 2) =
      cobSpaceTime (P.curve 0)
        (D.shortAfterTimeAt t ht (D.bandCaptureScale t ht))) :
    P.curve 0 ∈ Set.range ((D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveSpatialSegment e
      (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
        (D.bandCaptureScale_lt_window t ht))
      (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)) ∧
    ∀ e' : SaddleBranch, P.curve 0 ≠ spacePart
      ((D.position.eventModel t ht).saddlePositiveBoundaryEnd e e'
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)) := by
  obtain ⟨u, hu, hup⟩ := D.exists_paramCapture_negativeEnd t ht hindex p harcK
    hsrc (by rw [abs_of_nonneg (sq_nonneg _)])
  refine D.mem_segment_and_ne_boundaryEnd_of_paramCapture_positive t ht hindex
    Vpos hne e hu ?_ horb
  rw [hup, hflow]
  rfl

def ChronologicalSaddleBeforeArcMarkBandTwoRadius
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
                ht).SaddleBandBeforeNegativeArcMarks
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
                ht).SaddleBandBeforePositiveArcMarks
              (D.chronologicalSaddleEndpointParamRadius_pos t ht)
              (D.shortScale_sq_lt_endpointParam_sq t ht
                (D.bandCaptureScale_pos t ht)
                (D.bandCaptureScale_lt_window t ht))
              (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
              e₁ e₂ F)

end ValueSeparatedSignedMorsePackage

/-- The mark residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleBeforeArcMarkTwoRadiusInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleBeforeArcMarkBandTwoRadius t ht hindex

/-- **The mark residual implies the endpoint residual.**  Its first two
conditions are discharged by `beforeArcBase_interior_merge` /
`…_split`. -/
theorem productionMorseSaddleBeforeArcEndpointTwoRadiusInputs_of_marks {a : ℕ}
    (KM : ProductionMorseSaddleBeforeArcMarkTwoRadiusInputs a) :
    ProductionMorseSaddleBeforeArcEndpointTwoRadiusInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hs0 : D.bandCaptureScale t ht ≠ 0 := ne_of_gt hb
  have hρ : 0 < D.chronologicalSaddleBoundaryRadius t ht :=
    D.chronologicalSaddleBoundaryRadius_pos t ht
  have hs : D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleBoundaryRadius t ht ^ 2 :=
    D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw
  have hρrad : D.chronologicalSaddleBoundaryRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius :=
    D.chronologicalSaddleBoundaryRadius_lt_embedded t ht
  have hρ' : 0 < D.chronologicalSaddleEndpointParamRadius t ht :=
    D.chronologicalSaddleEndpointParamRadius_pos t ht
  have hs' : D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleEndpointParamRadius t ht ^ 2 :=
    D.shortScale_sq_lt_endpointParam_sq t ht hb hbw
  have hρ'rad : D.chronologicalSaddleEndpointParamRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius :=
    D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht
  have hle : D.chronologicalSaddleBoundaryRadius t ht ≤
      D.chronologicalSaddleEndpointParamRadius t ht :=
    (D.chronologicalSaddleBoundaryRadius_lt_endpointParamRadius t ht).le
  constructor
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hmark⟩ :=
      (KM C D t ht hindex Vneg Vpos).1 h1 h2
    have hpc := hprov
    obtain ⟨hd, -, -, -, -, -, hc₁, -, hc₂, -⟩ := hpc
    obtain ⟨p₁, hp₁⟩ := hc₁
    obtain ⟨p₂, hp₂⟩ := hc₂
    have hidxN := (D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex_radius_le hindex .negative hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    have hidxP := (D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex_radius_le hindex .positive hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    have hne' : (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg ≠
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg := by
      intro hEq
      exact h1 (by rw [hidxN, hidxP, hEq])
    have hidx₁ := (D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex_radius_le hindex e₁ hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    have hOrb₁ : ∀ O : Vneg.OrbitIndex,
        Vneg.orbitPoint O ∈ Vneg.orbit F.before₁Param.p →
        F.before₁Param.curve 0 ∈ (O : Set _) := by
      intro O hO
      rw [Vneg.orbitPoint_orbit O, Vneg.orbit_eq_of_mem hO,
        F.before₁Param.curve_zero]
      exact Vneg.mem_orbit_self _
    have hstep₁ : Vneg.orbitPoint ((D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex e₁
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg) ∈
        Vneg.orbit F.before₁Param.p := by
      rw [← congrArg Vneg.orbitPoint hidx₁]
      exact F.before₁Param_orbit
    have horb₁ := hOrb₁ _ hstep₁
    have hflow₁ : (D.bandTimeField t ht).base.flow (F.coreArc₁ 0)
        (-(D.bandCaptureScale t ht ^ 2)) = cobSpaceTime (F.before₁Param.curve 0)
          (D.shortBeforeTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₁_before 0
      rw [Set.Icc.convexComb_zero, hpin.1] at h
      rw [← hd]
      exact h
    have hbase₁ := D.beforeArcBase_interior_merge t ht hindex Vneg hne' e₁
      F.before₁Param horb₁ p₁ (F.coreArc₁_mem 0) hp₁ hflow₁
    have hidx₂ := (D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex_radius_le hindex e₂ hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    have hOrb₂ : ∀ O : Vneg.OrbitIndex,
        Vneg.orbitPoint O ∈ Vneg.orbit F.before₂Param.p →
        F.before₂Param.curve 0 ∈ (O : Set _) := by
      intro O hO
      rw [Vneg.orbitPoint_orbit O, Vneg.orbit_eq_of_mem hO,
        F.before₂Param.curve_zero]
      exact Vneg.mem_orbit_self _
    have hstep₂ : Vneg.orbitPoint ((D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex e₂
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg) ∈
        Vneg.orbit F.before₂Param.p := by
      rw [← congrArg Vneg.orbitPoint hidx₂]
      exact F.before₂Param_orbit
    have horb₂ := hOrb₂ _ hstep₂
    have hflow₂ : (D.bandTimeField t ht).base.flow (F.coreArc₂ 0)
        (-(D.bandCaptureScale t ht ^ 2)) = cobSpaceTime (F.before₂Param.curve 0)
          (D.shortBeforeTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₂_before 0
      rw [Set.Icc.convexComb_zero, hpin.2.2.1] at h
      rw [← hd]
      exact h
    have hbase₂ := D.beforeArcBase_interior_merge t ht hindex Vneg hne' e₂
      F.before₂Param horb₂ p₂ (F.coreArc₂_mem 0) hp₂ hflow₂
    exact ⟨e₁, e₂, hlab, F, hprov, hpin,
      ⟨⟨hbase₁.1, hbase₁.2, hmark.1⟩, ⟨hbase₂.1, hbase₂.2, hmark.2⟩⟩⟩
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hmark⟩ :=
      (KM C D t ht hindex Vneg Vpos).2 h1 h2
    have hpc := hprov
    obtain ⟨hd, -, -, -, -, -, hc₁, -, hc₂, -⟩ := hpc
    obtain ⟨p₁, hp₁⟩ := hc₁
    obtain ⟨p₂, hp₂⟩ := hc₂
    have hidxN := (D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex_radius_le hindex .negative hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    have hidxP := (D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex_radius_le hindex .positive hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    have hne' : (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortAfterTimeAt_regular t ht hb hbw) Vpos ≠
      (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortAfterTimeAt_regular t ht hb hbw) Vpos := by
      intro hEq
      exact h1 (by rw [hidxN, hidxP, hEq])
    have hidx₁ := (D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex_radius_le hindex e₁ hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    have hOrb₁ : ∀ O : Vpos.OrbitIndex,
        Vpos.orbitPoint O ∈ Vpos.orbit F.before₁Param.p →
        F.before₁Param.curve 0 ∈ (O : Set _) := by
      intro O hO
      rw [Vpos.orbitPoint_orbit O, Vpos.orbit_eq_of_mem hO,
        F.before₁Param.curve_zero]
      exact Vpos.mem_orbit_self _
    have hstep₁ : Vpos.orbitPoint ((D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex e₁
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortAfterTimeAt_regular t ht hb hbw) Vpos) ∈
        Vpos.orbit F.before₁Param.p := by
      rw [← congrArg Vpos.orbitPoint hidx₁]
      exact F.before₁Param_orbit
    have horb₁ := hOrb₁ _ hstep₁
    have hflow₁ : (D.bandTimeField t ht).base.flow (F.coreArc₁ 0)
        (D.bandCaptureScale t ht ^ 2) = cobSpaceTime (F.before₁Param.curve 0)
          (D.shortAfterTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₁_before 0
      rw [Set.Icc.convexComb_zero, hpin.1] at h
      rw [← hd]
      exact h
    have hbase₁ := D.beforeArcBase_interior_split t ht hindex Vpos hne' e₁
      F.before₁Param horb₁ p₁ (F.coreArc₁_mem 0) hp₁ hflow₁
    have hidx₂ := (D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex_radius_le hindex e₂ hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    have hOrb₂ : ∀ O : Vpos.OrbitIndex,
        Vpos.orbitPoint O ∈ Vpos.orbit F.before₂Param.p →
        F.before₂Param.curve 0 ∈ (O : Set _) := by
      intro O hO
      rw [Vpos.orbitPoint_orbit O, Vpos.orbit_eq_of_mem hO,
        F.before₂Param.curve_zero]
      exact Vpos.mem_orbit_self _
    have hstep₂ : Vpos.orbitPoint ((D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex e₂
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortAfterTimeAt_regular t ht hb hbw) Vpos) ∈
        Vpos.orbit F.before₂Param.p := by
      rw [← congrArg Vpos.orbitPoint hidx₂]
      exact F.before₂Param_orbit
    have horb₂ := hOrb₂ _ hstep₂
    have hflow₂ : (D.bandTimeField t ht).base.flow (F.coreArc₂ 0)
        (D.bandCaptureScale t ht ^ 2) = cobSpaceTime (F.before₂Param.curve 0)
          (D.shortAfterTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₂_before 0
      rw [Set.Icc.convexComb_zero, hpin.2.2.1] at h
      rw [← hd]
      exact h
    have hbase₂ := D.beforeArcBase_interior_split t ht hindex Vpos hne' e₂
      F.before₂Param horb₂ p₂ (F.coreArc₂_mem 0) hp₂ hflow₂
    exact ⟨e₁, e₂, hlab, F, hprov, hpin,
      ⟨⟨hbase₁.1, hbase₁.2, hmark.1⟩, ⟨hbase₂.1, hbase₂.2, hmark.2⟩⟩⟩

/-- **The whole saddle side from the mark residual alone.** -/
theorem productionMorseSaddleSupplies_of_beforeArcMarks {a : ℕ}
    (KM : ProductionMorseSaddleBeforeArcMarkTwoRadiusInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_beforeArcEndpoints
    (productionMorseSaddleBeforeArcEndpointTwoRadiusInputs_of_marks KM)

end Submission
