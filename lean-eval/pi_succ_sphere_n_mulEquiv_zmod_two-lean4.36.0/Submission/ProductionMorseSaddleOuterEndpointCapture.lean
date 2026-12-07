import Submission.ProductionMorseSaddleOuterEndpointResidual

/-!
# Reading the flowed outer boundary end in the chart

With the eight outer margins of `ProductionMorseSaddleOuterEndpointCover` and
the single scalar residual `ChronologicalSaddleOuterEndpointSmallness`, the
slab transport of a marked chart-boundary end at the **outer** radius
`chronologicalSaddleEndpointParamRadius` is a chart point whose parameter norm
is *strictly above* `chronologicalSaddleBoundaryRadius`.

Two consequences follow at once.

* The transported point lies on a branch component of the opposite regular
  slice (`mem_saddle*BranchOrbit_of_chartParam`, the branch label read off the
  sign of the surviving chart coordinate — the Morse level identity
  `u₀ ^ 2 - u₁ ^ 2 = ± s ^ 2` makes that coordinate nonzero).
* The transported point is **not** on either local branch segment of that
  slice at the boundary radius: those consist of chart points of parameter
  norm at most `chronologicalSaddleBoundaryRadius`, and the chart is injective
  on the embedded ball.

The second item is exactly the exclusion which no cover centred at the
*critical* boundary ends can supply.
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

/-! ## Distance of an outer boundary end from the centre -/

theorem bandCoverRadius_le_dist_outerNegativeBoundaryEnd
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) (b e : SaddleBranch) :
    D.bandCoverRadius t ht ≤
      dist ((D.position.eventModel t ht).saddleNegativeBoundaryEnd b e
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)) (D.position.eventCenter t ht) := by
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hnorm : ‖saddleNegativeBoundaryEndParam b e
      (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht)‖ =
      D.chronologicalSaddleEndpointParamRadius t ht :=
    norm_saddleNegativeBoundaryEndParam b e
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.outerScale_sq_lt_endpointParam_sq t ht hb hbw)
  refine (D.chronologicalEventEmbeddedShrink t ht).le_dist_of_cover_of_le_norm
    (D.bandCoverRadius_cover t ht) ?_ ?_
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) ?_
  · rw [hnorm]
    exact (D.chronologicalSaddleBoundaryRadius_lt_endpointParamRadius t ht).le
  · rw [hnorm]
    exact D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht
  · exact (D.position.eventModel t ht).saddleNegativeBoundaryEnd_fiber b e
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.outerScale_sq_lt_endpointParam_sq t ht hb hbw)
      ((D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht).trans_le
        (D.chronologicalEventEmbeddedShrink t ht).radius_le)

theorem bandCoverRadius_le_dist_outerPositiveBoundaryEnd
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) (b e : SaddleBranch) :
    D.bandCoverRadius t ht ≤
      dist ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b e
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)) (D.position.eventCenter t ht) := by
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hnorm : ‖saddlePositiveBoundaryEndParam b e
      (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht)‖ =
      D.chronologicalSaddleEndpointParamRadius t ht :=
    norm_saddlePositiveBoundaryEndParam b e
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.outerScale_sq_lt_endpointParam_sq t ht hb hbw)
  refine (D.chronologicalEventEmbeddedShrink t ht).le_dist_of_cover_of_le_norm
    (D.bandCoverRadius_cover t ht) ?_ ?_
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) ?_
  · rw [hnorm]
    exact (D.chronologicalSaddleBoundaryRadius_lt_endpointParamRadius t ht).le
  · rw [hnorm]
    exact D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht
  · exact (D.position.eventModel t ht).saddlePositiveBoundaryEnd_fiber b e
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.outerScale_sq_lt_endpointParam_sq t ht hb hbw)
      ((D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht).trans_le
        (D.chronologicalEventEmbeddedShrink t ht).radius_le)

/-! ## The chart reading of the flowed outer end -/

/-- **The slab transport of a lower outer boundary end is a chart point of
parameter norm above the boundary radius.** -/
theorem exists_flowedOuterNegativeBoundaryEnd_chartParam
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hsmall : D.ChronologicalSaddleOuterEndpointSmallness t ht)
    (b e : SaddleBranch) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ < D.chronologicalSaddleOuterParamRadius t ht ∧
      D.chronologicalSaddleBoundaryRadius t ht < ‖u‖ ∧
      (D.position.eventModel t ht).param u =
        (D.bandTimeField t ht).base.flow
          ((D.position.eventModel t ht).saddleNegativeBoundaryEnd b e
            (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht))
          (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2)) ∧
      morseQuadratic .saddle (u 0, u 1) = D.bandCaptureScale t ht ^ 2 := by
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hρ' : 0 < D.chronologicalSaddleEndpointParamRadius t ht :=
    D.chronologicalSaddleEndpointParamRadius_pos t ht
  have hs' : D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleEndpointParamRadius t ht ^ 2 :=
    D.outerScale_sq_lt_endpointParam_sq t ht hb hbw
  have hρ'M : D.chronologicalSaddleEndpointParamRadius t ht <
      (D.position.eventModel t ht).radius :=
    (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht).trans_le
      (D.chronologicalEventEmbeddedShrink t ht).radius_le
  set x₀ := (D.position.eventModel t ht).saddleNegativeBoundaryEnd b e
    (D.chronologicalSaddleEndpointParamRadius t ht)
    (D.bandCaptureScale t ht) with hx₀
  have hfib : D.signedOutput.cobordism.G x₀ = 0 :=
    (D.position.eventModel t ht).saddleNegativeBoundaryEnd_fiber b e hρ' hs' hρ'M
  have htime : tcoord x₀ =
      tcoord (D.position.eventCenter t ht) - D.bandCaptureScale t ht ^ 2 :=
    (D.position.eventModel t ht).saddleNegativeBoundaryEnd_time hindex b e
      hρ' hs' hρ'M
  have hfar := D.bandCoverRadius_le_dist_outerNegativeBoundaryEnd t ht b e
  have hflowlt := D.bandCaptureScale_flowDistance_lt t ht
  have habs : |D.bandCaptureScale t ht ^ 2| = D.bandCaptureScale t ht ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  have habsn : |(-(D.bandCaptureScale t ht ^ 2) : ℝ)| =
      D.bandCaptureScale t ht ^ 2 := by rw [abs_neg, habs]
  -- the flowed point
  have hdisp : dist ((D.bandTimeField t ht).base.flow x₀
        (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2))) x₀ ≤
      2 * ((D.bandTimeField t ht).base.bound : ℝ) *
        D.bandCaptureScale t ht ^ 2 := by
    have h := (D.bandTimeField t ht).base.dist_flow_self_le x₀
      (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2)) 0
    rw [(D.bandTimeField t ht).base.flow_zero, sub_zero] at h
    have hval : |D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2)| =
        2 * D.bandCaptureScale t ht ^ 2 := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    rw [hval] at h
    calc dist _ x₀ ≤ ((D.bandTimeField t ht).base.bound : ℝ) *
        (2 * D.bandCaptureScale t ht ^ 2) := h
      _ = 2 * ((D.bandTimeField t ht).base.bound : ℝ) *
        D.bandCaptureScale t ht ^ 2 := by ring
  have hfibflow : D.signedOutput.cobordism.G
      ((D.bandTimeField t ht).base.flow x₀
        (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2))) = 0 :=
    (D.bandTimeField t ht).flow_mem_fiber hfib _
  have hsm := (hsmall (e, b)).2
  rw [← hx₀] at hsm
  have hclose : dist ((D.bandTimeField t ht).base.flow x₀
      (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2)))
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd (e, b)
        (D.chronologicalSaddleEndpointParamRadius t ht)) <
      D.chronologicalSaddleOuterCriticalMargin t ht (e, b) := by
    have htri := dist_triangle ((D.bandTimeField t ht).base.flow x₀
      (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2))) x₀
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd (e, b)
        (D.chronologicalSaddleEndpointParamRadius t ht))
    linarith
  obtain ⟨u, hu, hlow, hup⟩ :=
    D.chronologicalSaddleOuterCriticalMargin_cover t ht (e, b) _ hclose hfibflow
  -- the ambient time of the flowed point
  have hsafe : D.bandCaptureScale t ht ^ 2 ≤ (D.bandTimeField t ht).safeTime :=
    D.bandCaptureScale_sq_le_safeTime t ht
  have hdafter : |(-(D.bandCaptureScale t ht ^ 2) : ℝ)| ≤
      (D.bandTimeField t ht).safeTime := by rw [habsn]; exact hsafe
  have hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      D.signedOutput.cobordism.G x = 0 →
      tcoord x = tcoord (D.position.eventCenter t ht) -
        D.bandCaptureScale t ht ^ 2 →
      D.bandCoverRadius t ht / 2 ≤ dist x (D.position.eventCenter t ht) →
      ∀ d : ℝ, |d| ≤ (D.bandTimeField t ht).safeTime →
        tcoord ((D.bandTimeField t ht).base.flow x d) = tcoord x + d :=
    fun x hx ht' hf d hd => D.bandExterior_tcoord_flow_before t ht hb hbw x hx
      ht' hf d hd
  have hfar' : D.bandCoverRadius t ht / 2 +
      ((D.bandTimeField t ht).base.bound : ℝ) *
        |(-(D.bandCaptureScale t ht ^ 2) : ℝ)| ≤
      dist x₀ (D.position.eventCenter t ht) := by
    rw [habsn]; linarith
  have hcore := slabFlowBack_mem_core
    (R := D.bandTimeField t ht) (eps := D.bandCoverRadius t ht)
    (dafter := -(D.bandCaptureScale t ht ^ 2))
    (tafter := tcoord (D.position.eventCenter t ht) -
      D.bandCaptureScale t ht ^ 2)
    hunit (by ring) hdafter hfib htime hfar'
  have hcore' := hcore
  rw [mem_criticalSliceExteriorCore] at hcore'
  have hstep : (D.bandTimeField t ht).base.flow x₀
      (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2)) =
      (D.bandTimeField t ht).base.flow
        ((D.bandTimeField t ht).base.flow x₀
          (-(-(D.bandCaptureScale t ht ^ 2))))
        (D.bandCaptureScale t ht ^ 2) :=
    flow_sub_eq_flow_flow x₀ (D.bandCaptureScale t ht ^ 2)
      (-(D.bandCaptureScale t ht ^ 2))
  have hdpos : |(D.bandCaptureScale t ht ^ 2 : ℝ)| ≤
      (D.bandTimeField t ht).safeTime := by rw [habs]; exact hsafe
  have htcoord : tcoord ((D.bandTimeField t ht).base.flow x₀
      (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2))) =
      tcoord (D.position.eventCenter t ht) + D.bandCaptureScale t ht ^ 2 := by
    rw [hstep, (D.bandTimeField t ht).tcoord_flow hcore hdpos, hcore'.2.1]
  refine ⟨u, hu, hlow, hup, ?_⟩
  have huM : ‖u‖ < (D.position.eventModel t ht).radius :=
    (hu.trans (D.chronologicalSaddleOuterParamRadius_lt_embedded t ht)).trans_le
      (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hq := (D.position.eventModel t ht).time_model u huM
  rw [hindex, hup, htcoord] at hq
  linarith

/-- **The slab transport of an upper outer boundary end is a chart point of
parameter norm above the boundary radius.** -/
theorem exists_flowedOuterPositiveBoundaryEnd_chartParam
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (hsmall : D.ChronologicalSaddleOuterEndpointSmallness t ht)
    (b e : SaddleBranch) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ < D.chronologicalSaddleOuterParamRadius t ht ∧
      D.chronologicalSaddleBoundaryRadius t ht < ‖u‖ ∧
      (D.position.eventModel t ht).param u =
        (D.bandTimeField t ht).base.flow
          ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b e
            (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht))
          (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2) ∧
      morseQuadratic .saddle (u 0, u 1) = -(D.bandCaptureScale t ht ^ 2) := by
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hρ' : 0 < D.chronologicalSaddleEndpointParamRadius t ht :=
    D.chronologicalSaddleEndpointParamRadius_pos t ht
  have hs' : D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleEndpointParamRadius t ht ^ 2 :=
    D.outerScale_sq_lt_endpointParam_sq t ht hb hbw
  have hρ'M : D.chronologicalSaddleEndpointParamRadius t ht <
      (D.position.eventModel t ht).radius :=
    (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht).trans_le
      (D.chronologicalEventEmbeddedShrink t ht).radius_le
  set x₀ := (D.position.eventModel t ht).saddlePositiveBoundaryEnd b e
    (D.chronologicalSaddleEndpointParamRadius t ht)
    (D.bandCaptureScale t ht) with hx₀
  have hfib : D.signedOutput.cobordism.G x₀ = 0 :=
    (D.position.eventModel t ht).saddlePositiveBoundaryEnd_fiber b e hρ' hs' hρ'M
  have htime : tcoord x₀ =
      tcoord (D.position.eventCenter t ht) + D.bandCaptureScale t ht ^ 2 :=
    (D.position.eventModel t ht).saddlePositiveBoundaryEnd_time hindex b e
      hρ' hs' hρ'M
  have hfar := D.bandCoverRadius_le_dist_outerPositiveBoundaryEnd t ht b e
  have hflowlt := D.bandCaptureScale_flowDistance_lt t ht
  have habs : |D.bandCaptureScale t ht ^ 2| = D.bandCaptureScale t ht ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  have hdisp : dist ((D.bandTimeField t ht).base.flow x₀
        (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2)) x₀ ≤
      2 * ((D.bandTimeField t ht).base.bound : ℝ) *
        D.bandCaptureScale t ht ^ 2 := by
    have h := (D.bandTimeField t ht).base.dist_flow_self_le x₀
      (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2) 0
    rw [(D.bandTimeField t ht).base.flow_zero, sub_zero] at h
    have hval : |(-(D.bandCaptureScale t ht ^ 2) -
        D.bandCaptureScale t ht ^ 2 : ℝ)| =
        2 * D.bandCaptureScale t ht ^ 2 := by
      rw [show (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2 :
        ℝ) = -(2 * D.bandCaptureScale t ht ^ 2) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    rw [hval] at h
    calc dist _ x₀ ≤ ((D.bandTimeField t ht).base.bound : ℝ) *
        (2 * D.bandCaptureScale t ht ^ 2) := h
      _ = 2 * ((D.bandTimeField t ht).base.bound : ℝ) *
        D.bandCaptureScale t ht ^ 2 := by ring
  have hfibflow : D.signedOutput.cobordism.G
      ((D.bandTimeField t ht).base.flow x₀
        (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2)) = 0 :=
    (D.bandTimeField t ht).flow_mem_fiber hfib _
  have hsm := (hsmall (b, e)).1
  rw [← hx₀] at hsm
  have hclose : dist ((D.bandTimeField t ht).base.flow x₀
      (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2))
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd (b, e)
        (D.chronologicalSaddleEndpointParamRadius t ht)) <
      D.chronologicalSaddleOuterCriticalMargin t ht (b, e) := by
    have htri := dist_triangle ((D.bandTimeField t ht).base.flow x₀
      (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2)) x₀
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd (b, e)
        (D.chronologicalSaddleEndpointParamRadius t ht))
    linarith
  obtain ⟨u, hu, hlow, hup⟩ :=
    D.chronologicalSaddleOuterCriticalMargin_cover t ht (b, e) _ hclose hfibflow
  have hsafe : D.bandCaptureScale t ht ^ 2 ≤ (D.bandTimeField t ht).safeTime :=
    D.bandCaptureScale_sq_le_safeTime t ht
  have hdafter : |(D.bandCaptureScale t ht ^ 2 : ℝ)| ≤
      (D.bandTimeField t ht).safeTime := by rw [habs]; exact hsafe
  have hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)),
      D.signedOutput.cobordism.G x = 0 →
      tcoord x = tcoord (D.position.eventCenter t ht) +
        D.bandCaptureScale t ht ^ 2 →
      D.bandCoverRadius t ht / 2 ≤ dist x (D.position.eventCenter t ht) →
      ∀ d : ℝ, |d| ≤ (D.bandTimeField t ht).safeTime →
        tcoord ((D.bandTimeField t ht).base.flow x d) = tcoord x + d :=
    fun x hx ht' hf d hd => D.bandExterior_tcoord_flow_after t ht hb hbw x hx
      ht' hf d hd
  have hfar' : D.bandCoverRadius t ht / 2 +
      ((D.bandTimeField t ht).base.bound : ℝ) *
        |(D.bandCaptureScale t ht ^ 2 : ℝ)| ≤
      dist x₀ (D.position.eventCenter t ht) := by
    rw [habs]; linarith
  have hcore := slabFlowBack_mem_core
    (R := D.bandTimeField t ht) (eps := D.bandCoverRadius t ht)
    (dafter := D.bandCaptureScale t ht ^ 2)
    (tafter := tcoord (D.position.eventCenter t ht) +
      D.bandCaptureScale t ht ^ 2)
    hunit rfl hdafter hfib htime hfar'
  have hcore' := hcore
  rw [mem_criticalSliceExteriorCore] at hcore'
  have hstep : (D.bandTimeField t ht).base.flow x₀
      (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2) =
      (D.bandTimeField t ht).base.flow
        ((D.bandTimeField t ht).base.flow x₀
          (-(D.bandCaptureScale t ht ^ 2)))
        (-(D.bandCaptureScale t ht ^ 2)) :=
    flow_sub_eq_flow_flow x₀ (-(D.bandCaptureScale t ht ^ 2))
      (D.bandCaptureScale t ht ^ 2)
  have hdneg : |(-(D.bandCaptureScale t ht ^ 2) : ℝ)| ≤
      (D.bandTimeField t ht).safeTime := by rw [abs_neg, habs]; exact hsafe
  have htcoord : tcoord ((D.bandTimeField t ht).base.flow x₀
      (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2)) =
      tcoord (D.position.eventCenter t ht) - D.bandCaptureScale t ht ^ 2 := by
    rw [hstep, (D.bandTimeField t ht).tcoord_flow hcore hdneg, hcore'.2.1]
    ring
  refine ⟨u, hu, hlow, hup, ?_⟩
  have huM : ‖u‖ < (D.position.eventModel t ht).radius :=
    (hu.trans (D.chronologicalSaddleOuterParamRadius_lt_embedded t ht)).trans_le
      (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hq := (D.position.eventModel t ht).time_model u huM
  rw [hindex, hup, htcoord] at hq
  linarith

end ValueSeparatedSignedMorsePackage

end Submission
