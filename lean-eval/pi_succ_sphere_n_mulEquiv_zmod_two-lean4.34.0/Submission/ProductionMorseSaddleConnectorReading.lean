import Submission.ProductionMorseSaddleLocalSegmentReading
import Submission.ProductionMorseSaddleBandCaptureFinal

/-!
# Chart readings of the four band connectors

The four connectors of `SaddleFlowBandMarking.ambientBandLoop` are the actual
critical-slab flow lines through the four marked cuts:

```
ambientConnector₀ w = R.base.flow (F.coreArc₁ 0) ((1 - w) * dbefore + w * dafter)
```

and similarly for the three others.  At the capture scale of
`ProductionMorseSaddleBandCaptureScale` the base point `F.coreArcᵢ j` of such a
line sits in the compact critical core, within the recovery margin of a marked
critical chart-boundary end, and the whole flow time interval is bounded by
`s ^ 2`.  `exists_saddleEndpointLevelCapture` therefore captures *every* point
of the line in the endpoint-local chart — pointwise.

Two things are missing to turn that into a `ChartReads`, and this file supplies
both.

* `exists_saddleEndpointLevelParamCapture` — the sharp form of
  `exists_saddleEndpointLevelCapture`, keeping the parameter bound
  `‖u‖ < chronologicalSaddleEndpointParamRadius` instead of relaxing it to
  `T.radius`.  A *uniform* bound strictly below `T.radius` is exactly what the
  compactness argument of
  `StandardMorseEventAt.EmbeddedShrink.exists_continuous_chartParam_of_param_image`
  needs.

* `exists_continuous_chartParam_of_param_image_ne_zero` — the variant of that
  compactness argument which also transports non-vanishing of the pointwise
  parameters to the continuous choice, by injectivity of the chart.

* `exists_chartReads_flowLine` — the resulting statement: a safe flow line
  issuing from a point of the compact core which stays inside the recovery
  margin of a marked critical end reads continuously in the event chart.  This
  is one of the eight fields of `BandChartPolar`, for each of the four
  connectors.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## Non-vanishing continuous chart parameters -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **Non-vanishing form of the continuous chart parameter.**  Because the
chart is injective on the ball of radius `T.radius`, the continuously chosen
parameter *is* the pointwise one, so it inherits non-vanishing. -/
theorem exists_continuous_chartParam_of_param_image_ne_zero
    (T : M.EmbeddedShrink) {r : ℝ} (hr : r < T.radius)
    (ζ : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hmem : ∀ u : I, ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ r ∧ v ≠ 0 ∧
      M.param v = ζ u) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ r) ∧
      (∀ u : I, η u ≠ 0) ∧ (∀ u : I, M.localPoint (η u) = ζ u) := by
  obtain ⟨η, hle, hchart⟩ :=
    T.exists_continuous_chartParam_of_param_image hr ζ
      (fun u => by obtain ⟨v, hv, _, hpv⟩ := hmem u; exact ⟨v, hv, hpv⟩)
  refine ⟨η, hle, fun u => ?_, hchart⟩
  obtain ⟨v, hv, hvne, hpv⟩ := hmem u
  have hball : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ r →
      w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt hr
  have heq : η u = v :=
    T.param_injOn (hball _ (hle u)) (hball _ hv) ((hchart u).trans hpv.symm)
  rw [heq]
  exact hvne

end StandardMorseEventAt.EmbeddedShrink

/-! ## The sharp endpoint capture -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **The endpoint capture with its sharp parameter bound.**  This is
`exists_saddleEndpointLevelCapture` without the final relaxation of the
parameter bound from `chronologicalSaddleEndpointParamRadius` to the embedded
radius: a bound *uniform in the point being captured* and strictly below
`T.radius` is what a continuous choice of chart parameters needs. -/
theorem exists_saddleEndpointLevelParamCapture
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (L : ChronologicalSaddleEndpointLocalFiberCover
      (D := D) (t := t) (ht := ht))
    {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (R : CompactTimeTamedField
      D.signedOutput.cobordism.toLevelCobordismData K)
    (p : SaddleBranch × SaddleBranch)
    {x₀ : EuclideanSpace ℝ (Fin (n + 2))} (hx₀K : x₀ ∈ K)
    (hx₀fiber : D.signedOutput.cobordism.G x₀ = 0)
    {d : ℝ} (hd : |d| ≤ R.safeTime)
    (hclose : dist x₀
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht)) +
        (R.base.bound : ℝ) * |d| <
      D.chronologicalSaddleRecoveryMargin t ht L p) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      ‖u‖ < D.chronologicalSaddleEndpointParamRadius t ht ∧
      (D.position.eventModel t ht).param u = R.base.flow x₀ d ∧
      0 < signedBranch p.1 (u 0) ∧ 0 < signedBranch p.2 (u 1) := by
  set M := D.position.eventModel t ht with hM
  set w := R.base.flow x₀ d with hw
  have hw_move : dist w x₀ ≤ (R.base.bound : ℝ) * |d| := by
    calc
      dist w x₀ = dist (R.base.flow x₀ d) (R.base.flow x₀ 0) := by
        rw [hw, R.base.flow_zero]
      _ ≤ (R.base.bound : ℝ) * |d - 0| := R.base.dist_flow_self_le x₀ d 0
      _ = (R.base.bound : ℝ) * |d| := by rw [sub_zero]
  have hw_crit : dist w (M.saddleCriticalBoundaryEnd p
      (D.chronologicalSaddleBoundaryRadius t ht)) <
      D.chronologicalSaddleRecoveryMargin t ht L p := by
    calc
      dist w (M.saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht)) ≤
          dist w x₀ + dist x₀ (M.saddleCriticalBoundaryEnd p
            (D.chronologicalSaddleBoundaryRadius t ht)) :=
        dist_triangle _ _ _
      _ < D.chronologicalSaddleRecoveryMargin t ht L p := by
        have := hw_move
        linarith
  have hwfiber : D.signedOutput.cobordism.G w = 0 :=
    R.flow_mem_fiber hx₀fiber d
  obtain ⟨u, hu, hup⟩ := L.cover p w
    (hw_crit.trans_le (D.chronologicalSaddleRecoveryMargin_le_cover t ht L p))
    hwfiber
  have hcritParam : M.param (saddleCriticalBoundaryEndParam p
      (D.chronologicalSaddleBoundaryRadius t ht)) =
      M.saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht) := rfl
  have hdistu : dist (M.param u)
      (M.param (saddleCriticalBoundaryEndParam p
        (D.chronologicalSaddleBoundaryRadius t ht))) <
      D.chronologicalSaddlePositiveBranchRadius t ht p := by
    rw [hup, hcritParam]
    exact hw_crit.trans_le
      (D.chronologicalSaddleRecoveryMargin_le_positiveBranch t ht L p)
  have hdistu' : dist (M.param u)
      (M.param (saddleCriticalBoundaryEndParam p
        (D.chronologicalSaddleBoundaryRadius t ht))) <
      D.chronologicalSaddleNegativeBranchRadius t ht p := by
    rw [hup, hcritParam]
    exact hw_crit.trans_le
      (D.chronologicalSaddleRecoveryMargin_le_negativeBranch t ht L p)
  exact ⟨u, hu, hup,
    D.chronologicalSaddlePositiveBranchRadius_spec t ht p u hu hdistu,
    D.chronologicalSaddleNegativeBranchRadius_spec t ht p u hu hdistu'⟩

/-! ## A whole safe flow line reads in the chart -/

/-- **A safe flow line issuing from a captured core point is chart local, with
a continuous reading.**

This is the chart reading of one band connector: `ζ` is the flow line, `x₀` its
base point in the compact core, and the two hypotheses are exactly the safe
time bound and the recovery margin bound at the capture scale. -/
theorem exists_chartMap_flowLine
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (L : ChronologicalSaddleEndpointLocalFiberCover
      (D := D) (t := t) (ht := ht))
    {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (R : CompactTimeTamedField
      D.signedOutput.cobordism.toLevelCobordismData K)
    (p : SaddleBranch × SaddleBranch)
    {x₀ : EuclideanSpace ℝ (Fin (n + 2))} (hx₀K : x₀ ∈ K)
    (hx₀fiber : D.signedOutput.cobordism.G x₀ = 0)
    (dt : C(I, ℝ)) (hd : ∀ w : I, |dt w| ≤ R.safeTime)
    (hclose : ∀ w : I, dist x₀
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht)) +
        (R.base.bound : ℝ) * |dt w| <
      D.chronologicalSaddleRecoveryMargin t ht L p)
    (ζ : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hζ : ∀ w : I, ζ w = R.base.flow x₀ (dt w)) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)),
      (∀ w : I, ‖η w‖ ≤ D.chronologicalSaddleEndpointParamRadius t ht) ∧
      (∀ w : I, η w ≠ 0) ∧
      (∀ w : I, (D.position.eventModel t ht).localPoint (η w) = ζ w) := by
  refine (D.chronologicalEventEmbeddedShrink t
      ht).exists_continuous_chartParam_of_param_image_ne_zero
    (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht) ζ ?_
  intro w
  obtain ⟨u, hu, hup, hs1, _hs2⟩ :=
    D.exists_saddleEndpointLevelParamCapture t ht hindex L R p hx₀K hx₀fiber
      (hd w) (hclose w)
  have hu0 : u 0 ≠ 0 := by
    intro h0
    have hsq : signedBranch p.1 (u 0) ^ 2 = (u 0) ^ 2 := signedBranch_sq _ _
    rw [h0] at hsq hs1
    nlinarith [hs1, hsq]
  refine ⟨u, hu.le, ?_, ?_⟩
  · intro hzero
    apply hu0
    rw [hzero]
    rfl
  · rw [hup, hζ w]

end ValueSeparatedSignedMorsePackage

/-! ## The connector reading as a `ChartReads` -/

variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- Packaging a nonvanishing chart map of an ambient path as a chart reading. -/
theorem exists_chartReads_of_chartMap (T : M.EmbeddedShrink) {r : ℝ}
    (hr : r < T.radius) {x y : ↥C.toLevelCobordismData.regularPoints}
    (z : Path x y) (η : C(I, EuclideanSpace ℝ (Fin 2)))
    (hne : ∀ u : I, η u ≠ 0) (hle : ∀ u : I, ‖η u‖ ≤ r)
    (hchart : ∀ u : I, M.localPoint (η u) = ambientOfRegularPath z u) :
    ∃ (p q : ℝ × ℝ) (w : Path p q), ChartReads M z w :=
  ⟨_, _, polarPath η hne,
    chartReads_polarPath z η hne
      (fun u => (hle u).trans_lt (hr.trans_le T.radius_le)) hchart⟩

end Submission
