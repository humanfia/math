import Submission.ProductionMorseSaddleFlowCompatibilityExistence

/-!
# The endpoint-local fiber cover at the *outer* chart-boundary ends

`chronologicalSaddleEndpointLocalFiberCover` is the instantiation of the
general tool

```
StandardMorseEventAt.EmbeddedShrink.exists_endpointLocalFiberCover
```

at the four **critical** boundary ends, whose chart parameters have norm
exactly `chronologicalSaddleBoundaryRadius`.  Every chart reading in the
development comes from it, and consequently every chart reading it supplies
carries only the upper parameter bound `‖u‖ < chronologicalSaddleEndpointParamRadius`.

The saddle side needs one more chart reading which that cover cannot give: a
reading of the flowed boundary end at the **larger** radius
`chronologicalSaddleEndpointParamRadius`, together with the *lower* bound
`chronologicalSaddleBoundaryRadius < ‖u‖`, which is what excludes the flowed
point from the two after-slice local branch segments at the boundary radius.

This file supplies exactly that, by instantiating the same general tool at the
outer ends and adding a parameter-norm localization:

* `le_dist_of_cover_of_le_norm` — the boundary-end distance lemma of
  `ProductionMorseSaddleScaleLayer` for parameter norm `≥ ρ` rather than `= ρ`;
* `exists_param_normLower_neighborhood` — the norm analogue of
  `exists_param_signedBranch_neighborhood`: near a chart point of parameter
  norm above `ρ`, every chart point of bounded parameter norm again has
  parameter norm above `ρ`;
* `exists_outerEndpointLocalFiberCover` — the two combined;
* `chronologicalSaddleOuterCriticalMargin` — the canonical such margins at the
  four marked critical ends read at the outer radius.

Nothing here mentions the band capture scale, so this file sits *upstream* of
`ProductionMorseSaddleBandCaptureScale`; the residual which consumes it is
stated in `ProductionMorseSaddleOuterEndpointResidual`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

namespace StandardMorseEventAt.EmbeddedShrink

section Outer

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **A cover at chart radius `ρ` forces every chart point of parameter norm at
least `ρ` to lie at distance at least `eps` from the centre.**  This is
`le_dist_of_cover_of_norm_eq` with the equality relaxed to an inequality. -/
theorem le_dist_of_cover_of_le_norm (T : M.EmbeddedShrink) {ρ eps : ℝ}
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ρ ≤ ‖w‖) (hwrad : ‖w‖ < T.radius)
    (hρrad : ρ < T.radius)
    (hfib : C.G (M.param w) = 0) :
    eps ≤ dist (M.param w) center := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨u, hu, hup⟩ := hcover (M.param w) hlt hfib
  have hballu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hu.trans hρrad
  have hballw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hwrad
  have huw : u = w := T.param_injOn hballu hballw hup
  rw [huw] at hu
  linarith

/-- **Localization of the chart parameter norm from below.**

Near a chart point whose parameter norm is above `ρ`, every chart point of
parameter norm below `r` again has parameter norm above `ρ`.  Same compactness
and injectivity proof as `exists_param_signedBranch_neighborhood`: the bad set
`{‖u‖ ≤ r} ∩ {‖u‖ ≤ ρ}` is compact, its chart image is compact, and `u₀` is
not in that image. -/
theorem exists_param_normLower_neighborhood
    (T : M.EmbeddedShrink) (H : M.FullRadiusSmooth)
    (u₀ : EuclideanSpace ℝ (Fin 2)) {r rInj ρ : ℝ}
    (hrrInj : r < rInj) (hrInj : rInj ≤ T.radius) (hu₀ : ‖u₀‖ < rInj)
    (hρ : ρ < ‖u₀‖) :
    ∃ ε > 0, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < r →
      dist (M.param u) (M.param u₀) < ε → ρ < ‖u‖ := by
  classical
  let Φ := M.param
  let bad : Set (EuclideanSpace ℝ (Fin 2)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩
      {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ≤ ρ}
  have hbadCompact : IsCompact bad := by
    apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).inter_right
    exact isClosed_le continuous_norm continuous_const
  have hbadBall : ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ bad →
      u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    intro u hu
    have hur : ‖u‖ ≤ r := by
      simpa [bad, mem_closedBall, dist_zero_right] using hu.1
    rw [Metric.mem_ball, dist_zero_right]
    exact (hur.trans_lt hrrInj).trans_le hrInj
  have hbadSub : bad ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) M.radius := by
    intro u hu
    have := hbadBall u hu
    rw [Metric.mem_ball, dist_zero_right] at this ⊢
    exact this.trans_le T.radius_le
  have hΦcont : ContinuousOn Φ bad := by
    intro u hu
    exact (H.differentiableAt u
      (by simpa [Metric.mem_ball, dist_zero_right] using
        hbadSub hu)).continuousAt.continuousWithinAt
  have himageCompact : IsCompact (Φ '' bad) :=
    hbadCompact.image_of_continuousOn hΦcont
  have hu₀Ball : u₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hu₀.trans_le hrInj
  have hnotmem : Φ u₀ ∉ Φ '' bad := by
    rintro ⟨u, huBad, hu⟩
    have heq : u = u₀ := T.param_injOn (hbadBall u huBad) hu₀Ball hu
    have hbadNorm : ‖u‖ ≤ ρ := huBad.2
    rw [heq] at hbadNorm
    linarith
  have hnhds : (Φ '' bad)ᶜ ∈ nhds (Φ u₀) :=
    himageCompact.isClosed.isOpen_compl.mem_nhds hnotmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨ε, hε, ?_⟩
  intro u hu hdist
  by_contra hnot
  rw [not_lt] at hnot
  have huBad : u ∈ bad := by
    constructor
    · simpa [mem_closedBall, dist_zero_right] using hu.le
    · exact hnot
  have himage : Φ u ∈ Φ '' bad := ⟨u, huBad, rfl⟩
  have hballmem : Φ u ∈ Metric.ball (Φ u₀) ε := by
    simpa [Metric.mem_ball] using hdist
  exact (hball hballmem) himage

/-- **The endpoint-local fiber cover at an outer chart point.**

At a chart parameter `u₀` of norm strictly between `ρ` and `R`, every zero
fiber point sufficiently close to `M.param u₀` is a chart point of parameter
norm strictly between `ρ` and `R`.  The upper bound is
`exists_endpointLocalFiberCover`; the lower bound is
`exists_param_normLower_neighborhood`. -/
theorem exists_outerEndpointLocalFiberCover
    (T : M.EmbeddedShrink) (H : M.FullRadiusSmooth)
    (hCD : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < M.radius →
      ContDiffAt ℝ 1 M.param u)
    (u₀ : EuclideanSpace ℝ (Fin 2)) {R ρ : ℝ}
    (hu₀R : ‖u₀‖ < R) (hR : R < T.radius) (hρ : ρ < ‖u₀‖) :
    ∃ δ > 0, ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v (M.param u₀) < δ → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < R ∧ ρ < ‖u‖ ∧ M.param u = v := by
  obtain ⟨δ₁, hδ₁, hcov⟩ := T.exists_endpointLocalFiberCover hCD u₀
    (hu₀R.trans hR) hu₀R (hR.le.trans T.radius_le)
  obtain ⟨ε, hε, hloc⟩ := T.exists_param_normLower_neighborhood H u₀
    (r := R) (rInj := T.radius) hR le_rfl (hu₀R.trans hR) hρ
  refine ⟨min δ₁ ε, lt_min hδ₁ hε, ?_⟩
  intro v hv hG
  obtain ⟨u, hu, hup⟩ := hcov v (hv.trans_le (min_le_left _ _)) hG
  refine ⟨u, hu, ?_, hup⟩
  refine hloc u hu ?_
  rw [hup]
  exact hv.trans_le (min_le_right _ _)

end Outer

end StandardMorseEventAt.EmbeddedShrink

/-! ## The eight outer margins of the chronological saddle event -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- A parameter radius strictly between the outer endpoint radius and the
embedded injectivity radius. -/
def chronologicalSaddleOuterParamRadius (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : ℝ :=
  (D.chronologicalSaddleEndpointParamRadius t ht +
    (D.chronologicalEventEmbeddedShrink t ht).radius) / 2

theorem chronologicalSaddleEndpointParamRadius_lt_outerParamRadius
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalSaddleEndpointParamRadius t ht <
      D.chronologicalSaddleOuterParamRadius t ht := by
  have h := D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht
  unfold chronologicalSaddleOuterParamRadius
  linarith

theorem chronologicalSaddleOuterParamRadius_lt_embedded
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalSaddleOuterParamRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius := by
  have h := D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht
  unfold chronologicalSaddleOuterParamRadius
  linarith

/-- **The outer local fiber cover at a marked critical end, read at the outer
radius.**  Note that the centre `M.saddleCriticalBoundaryEnd p ρ'` is the
*level-zero* boundary end at the outer radius, so the margin does not depend on
the band capture scale. -/
theorem exists_chronologicalSaddleOuterCriticalCover
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) :
    ∃ δ > 0, ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleEndpointParamRadius t ht)) < δ →
      D.signedOutput.cobordism.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2),
        ‖u‖ < D.chronologicalSaddleOuterParamRadius t ht ∧
        D.chronologicalSaddleBoundaryRadius t ht < ‖u‖ ∧
        (D.position.eventModel t ht).param u = v := by
  have hρ' : 0 < D.chronologicalSaddleEndpointParamRadius t ht :=
    D.chronologicalSaddleEndpointParamRadius_pos t ht
  have hnorm : ‖saddleCriticalBoundaryEndParam p
      (D.chronologicalSaddleEndpointParamRadius t ht)‖ =
      D.chronologicalSaddleEndpointParamRadius t ht :=
    norm_saddlePositiveBoundaryEndParam p.1 p.2 hρ'
      (by nlinarith [sq_pos_of_pos hρ'])
  exact StandardMorseEventAt.EmbeddedShrink.exists_outerEndpointLocalFiberCover
    (T := D.chronologicalEventEmbeddedShrink t ht)
    (D.chronologicalEventFullRadiusSmooth t ht)
    (D.eventModel_param_contDiffAt_one t ht)
    (saddleCriticalBoundaryEndParam p
      (D.chronologicalSaddleEndpointParamRadius t ht))
    (R := D.chronologicalSaddleOuterParamRadius t ht)
    (ρ := D.chronologicalSaddleBoundaryRadius t ht)
    (by
      rw [hnorm]
      exact D.chronologicalSaddleEndpointParamRadius_lt_outerParamRadius t ht)
    (D.chronologicalSaddleOuterParamRadius_lt_embedded t ht)
    (by
      rw [hnorm]
      exact D.chronologicalSaddleBoundaryRadius_lt_endpointParamRadius t ht)

/-- The canonical outer margin at a marked critical end. -/
def chronologicalSaddleOuterCriticalMargin
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) : ℝ :=
  (D.exists_chronologicalSaddleOuterCriticalCover t ht p).choose

theorem chronologicalSaddleOuterCriticalMargin_pos
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) :
    0 < D.chronologicalSaddleOuterCriticalMargin t ht p :=
  (D.exists_chronologicalSaddleOuterCriticalCover t ht p).choose_spec.1

theorem chronologicalSaddleOuterCriticalMargin_cover
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch)
    (v : EuclideanSpace ℝ (Fin (n + 2)))
    (hv : dist v ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
      (D.chronologicalSaddleEndpointParamRadius t ht)) <
        D.chronologicalSaddleOuterCriticalMargin t ht p)
    (hfib : D.signedOutput.cobordism.G v = 0) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ < D.chronologicalSaddleOuterParamRadius t ht ∧
      D.chronologicalSaddleBoundaryRadius t ht < ‖u‖ ∧
      (D.position.eventModel t ht).param u = v :=
  (D.exists_chronologicalSaddleOuterCriticalCover t ht p).choose_spec.2 v hv hfib

/-! ## The scale continuity of the outer boundary ends

These are the outer-radius copies of `continuousAt_saddlePositiveBoundaryEnd_scale`
and `continuousAt_saddleNegativeBoundaryEnd_scale`, together with the two
level-zero identifications.  They are exactly what a strengthening of
`exists_bandCaptureScale` by the residual below consumes. -/

theorem continuousAt_outerSaddlePositiveBoundaryEnd_scale
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) :
    ContinuousAt (fun c : ℝ =>
      (D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleEndpointParamRadius t ht) c) 0 := by
  have hrho : 0 < D.chronologicalSaddleEndpointParamRadius t ht :=
    D.chronologicalSaddleEndpointParamRadius_pos t ht
  have hparam : Continuous (fun c : ℝ =>
      saddlePositiveBoundaryEndParam p.1 p.2
        (D.chronologicalSaddleEndpointParamRadius t ht) c) := by
    rcases p with ⟨b, e⟩
    cases b <;> cases e <;>
      simp only [saddlePositiveBoundaryEndParam, saddlePositiveArc,
        saddleBoundaryParameter, pairToMorseParam, signedBranch] <;>
      fun_prop
  have hnorm0 : ‖saddlePositiveBoundaryEndParam p.1 p.2
      (D.chronologicalSaddleEndpointParamRadius t ht) 0‖ <
      (D.position.eventModel t ht).radius := by
    rw [norm_saddlePositiveBoundaryEndParam p.1 p.2 hrho
      (by nlinarith [sq_pos_of_pos hrho])]
    exact (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht).trans_le
      (D.chronologicalEventEmbeddedShrink t ht).radius_le
  exact (((D.chronologicalEventFullRadiusSmooth t ht).differentiableAt _
    hnorm0).continuousAt).comp hparam.continuousAt

theorem continuousAt_outerSaddleNegativeBoundaryEnd_scale
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) :
    ContinuousAt (fun c : ℝ =>
      (D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleEndpointParamRadius t ht) c) 0 := by
  have hrho : 0 < D.chronologicalSaddleEndpointParamRadius t ht :=
    D.chronologicalSaddleEndpointParamRadius_pos t ht
  have hparam : Continuous (fun c : ℝ =>
      saddleNegativeBoundaryEndParam p.2 p.1
        (D.chronologicalSaddleEndpointParamRadius t ht) c) := by
    rcases p with ⟨b, e⟩
    cases b <;> cases e <;>
      simp only [saddleNegativeBoundaryEndParam, saddleNegativeArc,
        saddleBoundaryParameter, pairToMorseParam, signedBranch] <;>
      fun_prop
  have hnorm0 : ‖saddleNegativeBoundaryEndParam p.2 p.1
      (D.chronologicalSaddleEndpointParamRadius t ht) 0‖ <
      (D.position.eventModel t ht).radius := by
    rw [norm_saddleNegativeBoundaryEndParam p.2 p.1 hrho
      (by nlinarith [sq_pos_of_pos hrho])]
    exact (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht).trans_le
      (D.chronologicalEventEmbeddedShrink t ht).radius_le
  exact (((D.chronologicalEventFullRadiusSmooth t ht).differentiableAt _
    hnorm0).continuousAt).comp hparam.continuousAt

theorem outerSaddlePositiveBoundaryEnd_zero_eq_criticalBoundaryEnd
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) :
    (D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleEndpointParamRadius t ht) 0 =
      (D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleEndpointParamRadius t ht) := rfl

theorem outerSaddleNegativeBoundaryEnd_zero_eq_criticalBoundaryEnd
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (p : SaddleBranch × SaddleBranch) :
    (D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleEndpointParamRadius t ht) 0 =
      (D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleEndpointParamRadius t ht) :=
  congrArg (D.position.eventModel t ht).localPoint
    (saddleCriticalBoundaryEndParam_eq_negative p
      (D.chronologicalSaddleEndpointParamRadius t ht)).symm

end ValueSeparatedSignedMorsePackage

end Submission
