import Submission.ProductionMorseSaddleBeforeArcEndpointResidual

/-!
# The base point of a transported exterior cut is an interior chart point

The first two of the three endpoint conditions of
`SaddleBandBeforeNegativeArcEndpoints` are *theorems*.  The base point
`F.beforeᵢParam.curve 0` of a transported exterior cut is, by
`Rebased*BandProvenance`, the twice-flowed image of a marked chart-boundary
end, so `exists_saddleEndpointLevelParamCapture` reads it in the chart with
parameter norm **strictly** below `chronologicalSaddleEndpointParamRadius`.
Then

* `spacePart_param_mem_own_saddleNegativeSpatialSegment` places it on the local
  branch segment of its own component at that radius, and
* `spacePart_param_ne_saddleNegativeBoundaryEnd_of_norm_lt` separates it from
  the two chart-boundary ends at that radius, whose parameter norm is exactly
  that radius.

So the endpoint residual reduces further to its third condition alone: **the
two chart-boundary ends at radius `chronologicalSaddleEndpointParamRadius` lie
on the transported exterior cut**.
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

/-! ## The sharp parameter capture at a marked end -/

/-- **Sharp chart capture along a merge-side connector.**  Same hypotheses as
`exists_chartMap_connector_positive`, but for a single flow time and with the
*strict* parameter bound of `exists_saddleEndpointLevelParamCapture`. -/
theorem exists_paramCapture_positiveEnd
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (p : SaddleBranch × SaddleBranch)
    {x₀ : EuclideanSpace ℝ (Fin (n + 2))} {d : ℝ}
    (hx₀ : x₀ ∈ criticalSliceExteriorCore
      D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventCenter t ht)
      (tcoord (D.position.eventCenter t ht)) (D.bandCoverRadius t ht / 2))
    (hx₀eq : x₀ = (D.bandTimeField t ht).base.flow
      ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      (-(D.bandCaptureScale t ht ^ 2)))
    (hd : |d| ≤ D.bandCaptureScale t ht ^ 2) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ < D.chronologicalSaddleEndpointParamRadius t ht ∧
      (D.position.eventModel t ht).param u =
        (D.bandTimeField t ht).base.flow x₀ d := by
  have hfib : D.signedOutput.cobordism.G x₀ = 0 :=
    ((mem_criticalSliceExteriorCore _ _ _ _ _).mp hx₀).1
  have hd' : |d| ≤ (D.bandTimeField t ht).safeTime :=
    hd.trans (D.bandCaptureScale_sq_le_safeTime t ht)
  have hmove : dist x₀ ((D.position.eventModel t ht).saddlePositiveBoundaryEnd
      p.1 p.2 (D.chronologicalSaddleBoundaryRadius t ht)
      (D.bandCaptureScale t ht)) ≤
      ((D.bandTimeField t ht).base.bound : ℝ) * D.bandCaptureScale t ht ^ 2 := by
    rw [hx₀eq]
    calc dist ((D.bandTimeField t ht).base.flow _
          (-(D.bandCaptureScale t ht ^ 2))) _
        = dist ((D.bandTimeField t ht).base.flow _
            (-(D.bandCaptureScale t ht ^ 2)))
          ((D.bandTimeField t ht).base.flow _ 0) := by
          rw [(D.bandTimeField t ht).base.flow_zero]
      _ ≤ ((D.bandTimeField t ht).base.bound : ℝ) *
          |(-(D.bandCaptureScale t ht ^ 2)) - 0| :=
        (D.bandTimeField t ht).base.dist_flow_self_le _ _ _
      _ = ((D.bandTimeField t ht).base.bound : ℝ) *
          D.bandCaptureScale t ht ^ 2 := by
          rw [sub_zero, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hclose : dist x₀
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht)) +
      ((D.bandTimeField t ht).base.bound : ℝ) * |d| <
      D.chronologicalSaddleRecoveryMargin t ht
        (D.chronologicalSaddleEndpointLocalFiberCover t ht) p := by
    have h0 := D.bandCaptureScale_positive_close t ht p
    have htri := dist_triangle x₀
      ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht))
    have hb2 : ((D.bandTimeField t ht).base.bound : ℝ) * |d| ≤
        ((D.bandTimeField t ht).base.bound : ℝ) *
          D.bandCaptureScale t ht ^ 2 :=
      mul_le_mul_of_nonneg_left hd
        (D.bandTimeField t ht).base.bound.coe_nonneg
    linarith
  obtain ⟨u, hu, hup, -, -⟩ :=
    D.exists_saddleEndpointLevelParamCapture t ht hindex
      (D.chronologicalSaddleEndpointLocalFiberCover t ht)
      (D.bandTimeField t ht) p hx₀ hfib hd' hclose
  exact ⟨u, hu, hup⟩

/-- **Sharp chart capture along a split-side connector.** -/
theorem exists_paramCapture_negativeEnd
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (p : SaddleBranch × SaddleBranch)
    {x₀ : EuclideanSpace ℝ (Fin (n + 2))} {d : ℝ}
    (hx₀ : x₀ ∈ criticalSliceExteriorCore
      D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventCenter t ht)
      (tcoord (D.position.eventCenter t ht)) (D.bandCoverRadius t ht / 2))
    (hx₀eq : x₀ = (D.bandTimeField t ht).base.flow
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      (-(-(D.bandCaptureScale t ht ^ 2))))
    (hd : |d| ≤ D.bandCaptureScale t ht ^ 2) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ < D.chronologicalSaddleEndpointParamRadius t ht ∧
      (D.position.eventModel t ht).param u =
        (D.bandTimeField t ht).base.flow x₀ d := by
  have hfib : D.signedOutput.cobordism.G x₀ = 0 :=
    ((mem_criticalSliceExteriorCore _ _ _ _ _).mp hx₀).1
  have hd' : |d| ≤ (D.bandTimeField t ht).safeTime :=
    hd.trans (D.bandCaptureScale_sq_le_safeTime t ht)
  have hmove : dist x₀ ((D.position.eventModel t ht).saddleNegativeBoundaryEnd
      p.2 p.1 (D.chronologicalSaddleBoundaryRadius t ht)
      (D.bandCaptureScale t ht)) ≤
      ((D.bandTimeField t ht).base.bound : ℝ) * D.bandCaptureScale t ht ^ 2 := by
    rw [hx₀eq]
    calc dist ((D.bandTimeField t ht).base.flow _
          (-(-(D.bandCaptureScale t ht ^ 2)))) _
        = dist ((D.bandTimeField t ht).base.flow _
            (-(-(D.bandCaptureScale t ht ^ 2))))
          ((D.bandTimeField t ht).base.flow _ 0) := by
          rw [(D.bandTimeField t ht).base.flow_zero]
      _ ≤ ((D.bandTimeField t ht).base.bound : ℝ) *
          |(-(-(D.bandCaptureScale t ht ^ 2))) - 0| :=
        (D.bandTimeField t ht).base.dist_flow_self_le _ _ _
      _ = ((D.bandTimeField t ht).base.bound : ℝ) *
          D.bandCaptureScale t ht ^ 2 := by
          rw [sub_zero, neg_neg, abs_of_nonneg (sq_nonneg _)]
  have hclose : dist x₀
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht)) +
      ((D.bandTimeField t ht).base.bound : ℝ) * |d| <
      D.chronologicalSaddleRecoveryMargin t ht
        (D.chronologicalSaddleEndpointLocalFiberCover t ht) p := by
    have h0 := D.bandCaptureScale_negative_close t ht p
    have htri := dist_triangle x₀
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht))
    have hb2 : ((D.bandTimeField t ht).base.bound : ℝ) * |d| ≤
        ((D.bandTimeField t ht).base.bound : ℝ) *
          D.bandCaptureScale t ht ^ 2 :=
      mul_le_mul_of_nonneg_left hd
        (D.bandTimeField t ht).base.bound.coe_nonneg
    linarith
  obtain ⟨u, hu, hup, -, -⟩ :=
    D.exists_saddleEndpointLevelParamCapture t ht hindex
      (D.chronologicalSaddleEndpointLocalFiberCover t ht)
      (D.bandTimeField t ht) p hx₀ hfib hd' hclose
  exact ⟨u, hu, hup⟩

/-! ## Reading the captured base point on the branch segment -/

/-- **A captured before-slice point of a known component is an interior point
of that component's local branch segment at the endpoint parameter radius.** -/
theorem mem_segment_and_ne_boundaryEnd_of_paramCapture_negative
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
    (b : SaddleBranch) {y : EuclideanSpace ℝ (Fin (n + 1))}
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ < D.chronologicalSaddleEndpointParamRadius t ht)
    (hup : (D.position.eventModel t ht).param u =
      cobSpaceTime y (tcoord (D.position.eventCenter t ht) -
        D.bandCaptureScale t ht ^ 2))
    (horb : y ∈ (((D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex hindex b
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg : Vneg.OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    y ∈ Set.range ((D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeSpatialSegment b
      (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
        (D.bandCaptureScale_lt_window t ht))
      (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)) ∧
    ∀ e : SaddleBranch, y ≠ spacePart
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd b e
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)) := by
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hρ' : 0 < D.chronologicalSaddleEndpointParamRadius t ht :=
    D.chronologicalSaddleEndpointParamRadius_pos t ht
  have hs' : D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleEndpointParamRadius t ht ^ 2 :=
    D.shortScale_sq_lt_endpointParam_sq t ht hb hbw
  have hρ'rad : D.chronologicalSaddleEndpointParamRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius :=
    D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht
  have huM : ‖u‖ < (D.position.eventModel t ht).radius :=
    (hu.trans hρ'rad).trans_le
      (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hspace : spacePart ((D.position.eventModel t ht).param u) = y := by
    rw [hup, spacePart_spaceTime]
  have hquad : morseQuadratic .saddle (u 0, u 1) =
      -(D.bandCaptureScale t ht ^ 2) := by
    have htime := (D.position.eventModel t ht).time_model u huM
    rw [hup, tcoord_spaceTime, hindex] at htime
    linarith
  constructor
  · have hmem := (D.chronologicalEventEmbeddedShrink t
        ht).spacePart_param_mem_own_saddleNegativeSpatialSegment hindex b
      (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht) hρ' hb hs' hρ'rad
      (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg hne u hquad hu.le
      (by rw [hspace]; exact horb)
    rwa [hspace] at hmem
  · intro e
    have hne' := (D.chronologicalEventEmbeddedShrink t
        ht).spacePart_param_ne_saddleNegativeBoundaryEnd_of_norm_lt hindex
      (b, e) (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht) hρ' hs' hρ'rad u hquad hu
    rwa [hspace] at hne'

/-- **The positive-slice counterpart.** -/
theorem mem_segment_and_ne_boundaryEnd_of_paramCapture_positive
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
    (b : SaddleBranch) {y : EuclideanSpace ℝ (Fin (n + 1))}
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ < D.chronologicalSaddleEndpointParamRadius t ht)
    (hup : (D.position.eventModel t ht).param u =
      cobSpaceTime y (tcoord (D.position.eventCenter t ht) +
        D.bandCaptureScale t ht ^ 2))
    (horb : y ∈ (((D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex hindex b
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos : Vpos.OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    y ∈ Set.range ((D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveSpatialSegment b
      (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
        (D.bandCaptureScale_lt_window t ht))
      (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)) ∧
    ∀ e : SaddleBranch, y ≠ spacePart
      ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b e
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)) := by
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hρ' : 0 < D.chronologicalSaddleEndpointParamRadius t ht :=
    D.chronologicalSaddleEndpointParamRadius_pos t ht
  have hs' : D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleEndpointParamRadius t ht ^ 2 :=
    D.shortScale_sq_lt_endpointParam_sq t ht hb hbw
  have hρ'rad : D.chronologicalSaddleEndpointParamRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius :=
    D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht
  have huM : ‖u‖ < (D.position.eventModel t ht).radius :=
    (hu.trans hρ'rad).trans_le
      (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hspace : spacePart ((D.position.eventModel t ht).param u) = y := by
    rw [hup, spacePart_spaceTime]
  have hquad : morseQuadratic .saddle (u 0, u 1) =
      D.bandCaptureScale t ht ^ 2 := by
    have htime := (D.position.eventModel t ht).time_model u huM
    rw [hup, tcoord_spaceTime, hindex] at htime
    linarith
  constructor
  · have hmem := (D.chronologicalEventEmbeddedShrink t
        ht).spacePart_param_mem_own_saddlePositiveSpatialSegment hindex b
      (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht) hρ' hb hs' hρ'rad
      (D.shortAfterTimeAt_regular t ht hb hbw) Vpos hne u hquad hu.le
      (by rw [hspace]; exact horb)
    rwa [hspace] at hmem
  · intro e
    have hne' := (D.chronologicalEventEmbeddedShrink t
        ht).spacePart_param_ne_saddlePositiveBoundaryEnd_of_norm_lt hindex
      (b, e) (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht) hρ' hs' hρ'rad u hquad hu
    rwa [hspace] at hne'

end ValueSeparatedSignedMorsePackage

end Submission
