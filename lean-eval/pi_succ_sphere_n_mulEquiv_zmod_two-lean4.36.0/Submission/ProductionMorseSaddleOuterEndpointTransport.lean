import Submission.ProductionMorseSaddleOuterEndpointCapture

/-!
# The slab transport of an outer boundary end misses both local segments

This is the exclusion the saddle side was missing.  A chart point of parameter
norm **strictly above** the boundary radius is not on either local branch
segment at that radius, because those segments are chart images of parameters
of norm at most the boundary radius and the chart is injective on the embedded
ball.  Combined with `ProductionMorseSaddleOuterEndpointCapture` this says:

> the slab transport of a marked chart-boundary end at the outer radius
> `chronologicalSaddleEndpointParamRadius` lies on a branch component of the
> opposite regular slice and on **neither** of that slice's two local branch
> segments at `chronologicalSaddleBoundaryRadius`.

Both statements are unconditional apart from the single scalar residual
`ChronologicalSaddleOuterEndpointSmallness`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## A chart point of large parameter norm is off both local segments -/

namespace StandardMorseEventAt.EmbeddedShrink

section Exclusion

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

theorem spacePart_param_not_mem_saddlePositiveSpatialSegment_of_lt_norm
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < T.radius) (hlow : ρ < ‖u‖)
    (hquad : morseQuadratic .saddle (u 0, u 1) = s ^ 2) :
    spacePart (M.param u) ∉
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad) := by
  rintro ⟨q, hq⟩
  have hnorm : ‖saddlePositiveSegmentParam b ρ s q‖ ≤ ρ :=
    norm_saddlePositiveSegmentParam_le b hρ hs q
  have huM : ‖u‖ < M.radius := hu.trans_le T.radius_le
  have htimeu : tcoord (M.param u) =
      tcoord center + s ^ 2 := by
    rw [M.time_model u huM, hindex, hquad]
  have htimeseg : tcoord (M.param (saddlePositiveSegmentParam b ρ s q)) =
      tcoord center + s ^ 2 :=
    T.saddlePositiveSegment_time hindex b ρ s hρ hs hρrad q
  have hspace : spacePart (M.param (saddlePositiveSegmentParam b ρ s q)) =
      spacePart (M.param u) := hq
  have hamb : M.param (saddlePositiveSegmentParam b ρ s q) = M.param u := by
    calc M.param (saddlePositiveSegmentParam b ρ s q)
        = cobSpaceTime
            (spacePart (M.param (saddlePositiveSegmentParam b ρ s q)))
            (tcoord (M.param (saddlePositiveSegmentParam b ρ s q))) :=
          (spaceTime_spacePart _).symm
      _ = cobSpaceTime (spacePart (M.param u)) (tcoord (M.param u)) := by
          rw [hspace, htimeseg, htimeu]
      _ = M.param u := spaceTime_spacePart _
  have hball₁ : saddlePositiveSegmentParam b ρ s q ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hnorm.trans_lt hρrad
  have hball₂ : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hu
  have heq : saddlePositiveSegmentParam b ρ s q = u :=
    T.param_injOn hball₁ hball₂ hamb
  rw [heq] at hnorm
  linarith

theorem spacePart_param_not_mem_saddleNegativeSpatialSegment_of_lt_norm
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < T.radius) (hlow : ρ < ‖u‖)
    (hquad : morseQuadratic .saddle (u 0, u 1) = -(s ^ 2)) :
    spacePart (M.param u) ∉
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad) := by
  rintro ⟨q, hq⟩
  have hnorm : ‖saddleNegativeSegmentParam b ρ s q‖ ≤ ρ :=
    norm_saddleNegativeSegmentParam_le b hρ hs q
  have huM : ‖u‖ < M.radius := hu.trans_le T.radius_le
  have htimeu : tcoord (M.param u) = tcoord center - s ^ 2 := by
    rw [M.time_model u huM, hindex, hquad]
    ring
  have htimeseg : tcoord (M.param (saddleNegativeSegmentParam b ρ s q)) =
      tcoord center - s ^ 2 :=
    T.saddleNegativeSegment_time hindex b ρ s hρ hs hρrad q
  have hspace : spacePart (M.param (saddleNegativeSegmentParam b ρ s q)) =
      spacePart (M.param u) := hq
  have hamb : M.param (saddleNegativeSegmentParam b ρ s q) = M.param u := by
    calc M.param (saddleNegativeSegmentParam b ρ s q)
        = cobSpaceTime
            (spacePart (M.param (saddleNegativeSegmentParam b ρ s q)))
            (tcoord (M.param (saddleNegativeSegmentParam b ρ s q))) :=
          (spaceTime_spacePart _).symm
      _ = cobSpaceTime (spacePart (M.param u)) (tcoord (M.param u)) := by
          rw [hspace, htimeseg, htimeu]
      _ = M.param u := spaceTime_spacePart _
  have hball₁ : saddleNegativeSegmentParam b ρ s q ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hnorm.trans_lt hρrad
  have hball₂ : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hu
  have heq : saddleNegativeSegmentParam b ρ s q = u :=
    T.param_injOn hball₁ hball₂ hamb
  rw [heq] at hnorm
  linarith

end Exclusion

end StandardMorseEventAt.EmbeddedShrink

/-! ## A branch label for a nonvanishing coordinate -/

theorem exists_signedBranch_pos {x : ℝ} (hx : x ≠ 0) :
    ∃ b : SaddleBranch, 0 < signedBranch b x := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact ⟨.negative, by simpa [signedBranch] using h⟩
  · exact absurd h hx
  · exact ⟨.positive, by simpa [signedBranch] using h⟩

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **The slab transport of a lower outer boundary end, read on the upper
slice.**  It lies on some branch component and on neither local branch
segment. -/
theorem flowedOuterNegativeBoundaryEnd_transport
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hsmall : D.ChronologicalSaddleOuterEndpointSmallness t ht)
    (b e : SaddleBranch)
    (Vpos : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
        (D.bandCaptureScale t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)))) :
    (∃ b' : SaddleBranch,
      spacePart ((D.bandTimeField t ht).base.flow
          ((D.position.eventModel t ht).saddleNegativeBoundaryEnd b e
            (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht))
          (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2))) ∈
        (((D.chronologicalEventEmbeddedShrink t
              ht).saddlePositiveBranchOrbitIndex hindex b'
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht
              (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
              (D.bandCaptureScale_lt_window t ht)) Vpos : Vpos.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
    ∀ b'' : SaddleBranch,
      spacePart ((D.bandTimeField t ht).base.flow
          ((D.position.eventModel t ht).saddleNegativeBoundaryEnd b e
            (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht))
          (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2))) ∉
        Set.range ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveSpatialSegment b''
          (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)) := by
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hρ : 0 < D.chronologicalSaddleBoundaryRadius t ht :=
    D.chronologicalSaddleBoundaryRadius_pos t ht
  have hs : D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleBoundaryRadius t ht ^ 2 :=
    D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw
  have hρrad : D.chronologicalSaddleBoundaryRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius :=
    D.chronologicalSaddleBoundaryRadius_lt_embedded t ht
  obtain ⟨u, hu, hlow, hup, hquad⟩ :=
    D.exists_flowedOuterNegativeBoundaryEnd_chartParam t ht hindex hsmall b e
  have huT : ‖u‖ < (D.chronologicalEventEmbeddedShrink t ht).radius :=
    hu.trans (D.chronologicalSaddleOuterParamRadius_lt_embedded t ht)
  have huM : ‖u‖ < (D.position.eventModel t ht).radius :=
    huT.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hu0 : u 0 ≠ 0 := by
    intro h0
    have : morseQuadratic .saddle (u 0, u 1) = -(u 1) ^ 2 := by
      show (u 0) ^ 2 - (u 1) ^ 2 = -(u 1) ^ 2
      rw [h0]
      ring
    rw [this] at hquad
    nlinarith [sq_nonneg (u 1), sq_nonneg (D.bandCaptureScale t ht), hb]
  constructor
  · obtain ⟨b', hb'⟩ := exists_signedBranch_pos hu0
    refine ⟨b', ?_⟩
    exact (D.chronologicalEventEmbeddedShrink t
        ht).mem_saddlePositiveBranchOrbit_of_chartParam
      (D.chronologicalEventFullRadiusSmooth t ht) hindex b'
      (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht) u
      hquad hb' hρ hs hρrad huM
      (D.shortAfterTimeAt_regular t ht hb hbw) Vpos (by rw [hup])
  · intro b''
    have h := (D.chronologicalEventEmbeddedShrink t
        ht).spacePart_param_not_mem_saddlePositiveSpatialSegment_of_lt_norm
      hindex b'' hρ hs hρrad huT hlow hquad
    rwa [hup] at h

/-- **The slab transport of an upper outer boundary end, read on the lower
slice.** -/
theorem flowedOuterPositiveBoundaryEnd_transport
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hsmall : D.ChronologicalSaddleOuterEndpointSmallness t ht)
    (b e : SaddleBranch)
    (Vneg : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
        (D.bandCaptureScale t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)))) :
    (∃ b' : SaddleBranch,
      spacePart ((D.bandTimeField t ht).base.flow
          ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b e
            (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht))
          (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2)) ∈
        (((D.chronologicalEventEmbeddedShrink t
              ht).saddleNegativeBranchOrbitIndex hindex b'
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht
              (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
              (D.bandCaptureScale_lt_window t ht)) Vneg : Vneg.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
    ∀ b'' : SaddleBranch,
      spacePart ((D.bandTimeField t ht).base.flow
          ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b e
            (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht))
          (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2)) ∉
        Set.range ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeSpatialSegment b''
          (D.chronologicalSaddleBoundaryRadius t ht)
          (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)) := by
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hρ : 0 < D.chronologicalSaddleBoundaryRadius t ht :=
    D.chronologicalSaddleBoundaryRadius_pos t ht
  have hs : D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleBoundaryRadius t ht ^ 2 :=
    D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw
  have hρrad : D.chronologicalSaddleBoundaryRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius :=
    D.chronologicalSaddleBoundaryRadius_lt_embedded t ht
  obtain ⟨u, hu, hlow, hup, hquad⟩ :=
    D.exists_flowedOuterPositiveBoundaryEnd_chartParam t ht hindex hsmall b e
  have huT : ‖u‖ < (D.chronologicalEventEmbeddedShrink t ht).radius :=
    hu.trans (D.chronologicalSaddleOuterParamRadius_lt_embedded t ht)
  have huM : ‖u‖ < (D.position.eventModel t ht).radius :=
    huT.trans_le (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hu1 : u 1 ≠ 0 := by
    intro h0
    have : morseQuadratic .saddle (u 0, u 1) = (u 0) ^ 2 := by
      show (u 0) ^ 2 - (u 1) ^ 2 = (u 0) ^ 2
      rw [h0]
      ring
    rw [this] at hquad
    nlinarith [sq_nonneg (u 0), sq_nonneg (D.bandCaptureScale t ht), hb]
  constructor
  · obtain ⟨b', hb'⟩ := exists_signedBranch_pos hu1
    refine ⟨b', ?_⟩
    exact (D.chronologicalEventEmbeddedShrink t
        ht).mem_saddleNegativeBranchOrbit_of_chartParam
      (D.chronologicalEventFullRadiusSmooth t ht) hindex b'
      (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht) u
      hquad hb' hρ hs hρrad huM
      (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg (by rw [hup])
  · intro b''
    have h := (D.chronologicalEventEmbeddedShrink t
        ht).spacePart_param_not_mem_saddleNegativeSpatialSegment_of_lt_norm
      hindex b'' hρ hs hρrad huT hlow hquad
    rwa [hup] at h

end ValueSeparatedSignedMorsePackage

end Submission
