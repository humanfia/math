import Submission.ProductionMorseSaddleOctagonSplit

/-!
# The saddle side from one purely local residual: the two before arcs

`ProductionMorseSaddleOctagonMerge` / `…Split` prove that a pinned saddle band
admits a full octagon chart reading — eight chart maps *and all twelve
coordinate signs* — as soon as its two **before complementary arcs** admit
chart maps at all.  Everything else is discharged there:

* the two after arcs from the band provenance
  (`exists_chartMap_sign_of_saddle*SpatialSegment`, which also delivers their
  coordinate sign);
* the four connectors from `exists_chartMap_flowLine_quadrant`, which delivers
  both of their signs;
* the *signs* of the two before arcs, from the level identity
  `x ^ 2 - y ^ 2 = ∓ s ^ 2` (so the relevant coordinate never vanishes) plus
  connectedness of the interval;
* the fact that the two before arcs sit on *opposite* sides of their axis, from
  `mem_saddle*BranchOrbit_of_chartParam` together with `e₁ ≠ e₂` and the branch
  hypothesis of the side in question.

So the whole saddle side, and hence the whole project, is reduced to

> **`ProductionMorseSaddleBeforeArcChartInputs`** — for a pinned band, each of
> the two before complementary arcs is the chart image of a continuous family
> of parameters of norm `≤ ρ`.

No angle, no winding number, no orientation, no sign, no distance: only chart
locality of `bandArc₁` and `bandArc₅`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## The residual, arc by arc -/

section BeforeArcs

variable {n : ℕ}
variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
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

/-- **Chart locality of the two before complementary arcs of a band.**  The
whole remaining content of the saddle side. -/
def SaddleBandBeforeArcsChartLocal
    (M : StandardMorseEventAt (n := n) C center) (r : ℝ)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  (∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ r) ∧
    ∀ u : I, M.localPoint (η u) = ambientOfRegularPath (bandArc₁ F) u) ∧
  (∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ r) ∧
    ∀ u : I, M.localPoint (η u) = ambientOfRegularPath (bandArc₅ F) u)

end BeforeArcs

/-! ## The connector chart maps, at the band capture scale -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **The chart reading of a merge-side connector.** -/
theorem exists_chartMap_connector_positive
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (p : SaddleBranch × SaddleBranch)
    (x₀ : EuclideanSpace ℝ (Fin (n + 2))) (dt : C(I, ℝ))
    (hx₀ : x₀ ∈ criticalSliceExteriorCore
      D.signedOutput.cobordism.toLevelCobordismData (D.position.eventCenter t ht)
      (tcoord (D.position.eventCenter t ht)) (D.bandCoverRadius t ht / 2))
    (hx₀eq : x₀ = (D.bandTimeField t ht).base.flow
      ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      (-(D.bandCaptureScale t ht ^ 2)))
    (hdt : ∀ w : I, |dt w| ≤ D.bandCaptureScale t ht ^ 2) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)),
      (∀ w : I, ‖η w‖ ≤ D.chronologicalSaddleEndpointParamRadius t ht) ∧
      (∀ w : I, 0 < signedBranch p.1 (η w 0)) ∧
      (∀ w : I, 0 < signedBranch p.2 (η w 1)) ∧
      (∀ w : I, (D.position.eventModel t ht).localPoint (η w) =
        (D.bandTimeField t ht).base.flow x₀ (dt w)) := by
  have hfib : D.signedOutput.cobordism.G x₀ = 0 :=
    ((mem_criticalSliceExteriorCore _ _ _ _ _).mp hx₀).1
  have hd : ∀ w : I, |dt w| ≤ (D.bandTimeField t ht).safeTime := fun w =>
    (hdt w).trans (D.bandCaptureScale_sq_le_safeTime t ht)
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
  have hclose : ∀ w : I, dist x₀
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht)) +
      ((D.bandTimeField t ht).base.bound : ℝ) * |dt w| <
      D.chronologicalSaddleRecoveryMargin t ht
        (D.chronologicalSaddleEndpointLocalFiberCover t ht) p := by
    intro w
    have h0 := D.bandCaptureScale_positive_close t ht p
    have htri := dist_triangle x₀
      ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht))
    have hb2 : ((D.bandTimeField t ht).base.bound : ℝ) * |dt w| ≤
        ((D.bandTimeField t ht).base.bound : ℝ) *
          D.bandCaptureScale t ht ^ 2 :=
      mul_le_mul_of_nonneg_left (hdt w) (D.bandTimeField t ht).base.bound.coe_nonneg
    linarith
  obtain ⟨η, h1, h2, h3, -, h5⟩ :=
    D.exists_chartMap_flowLine_quadrant t ht hindex
      (D.chronologicalSaddleEndpointLocalFiberCover t ht)
      (D.bandTimeField t ht) p hx₀ hfib dt hd hclose
      ⟨fun w => (D.bandTimeField t ht).base.flow x₀ (dt w),
        ((D.bandTimeField t ht).base.continuous_flow x₀).comp dt.continuous⟩
      (fun w => rfl)
  exact ⟨η, h1, h2, h3, h5⟩

/-- **The chart reading of a split-side connector.** -/
theorem exists_chartMap_connector_negative
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (p : SaddleBranch × SaddleBranch)
    (x₀ : EuclideanSpace ℝ (Fin (n + 2))) (dt : C(I, ℝ))
    (hx₀ : x₀ ∈ criticalSliceExteriorCore
      D.signedOutput.cobordism.toLevelCobordismData (D.position.eventCenter t ht)
      (tcoord (D.position.eventCenter t ht)) (D.bandCoverRadius t ht / 2))
    (hx₀eq : x₀ = (D.bandTimeField t ht).base.flow
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      (-(-(D.bandCaptureScale t ht ^ 2))))
    (hdt : ∀ w : I, |dt w| ≤ D.bandCaptureScale t ht ^ 2) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)),
      (∀ w : I, ‖η w‖ ≤ D.chronologicalSaddleEndpointParamRadius t ht) ∧
      (∀ w : I, 0 < signedBranch p.1 (η w 0)) ∧
      (∀ w : I, 0 < signedBranch p.2 (η w 1)) ∧
      (∀ w : I, (D.position.eventModel t ht).localPoint (η w) =
        (D.bandTimeField t ht).base.flow x₀ (dt w)) := by
  have hfib : D.signedOutput.cobordism.G x₀ = 0 :=
    ((mem_criticalSliceExteriorCore _ _ _ _ _).mp hx₀).1
  have hd : ∀ w : I, |dt w| ≤ (D.bandTimeField t ht).safeTime := fun w =>
    (hdt w).trans (D.bandCaptureScale_sq_le_safeTime t ht)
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
  have hclose : ∀ w : I, dist x₀
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht)) +
      ((D.bandTimeField t ht).base.bound : ℝ) * |dt w| <
      D.chronologicalSaddleRecoveryMargin t ht
        (D.chronologicalSaddleEndpointLocalFiberCover t ht) p := by
    intro w
    have h0 := D.bandCaptureScale_negative_close t ht p
    have htri := dist_triangle x₀
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
        (D.chronologicalSaddleBoundaryRadius t ht))
    have hb2 : ((D.bandTimeField t ht).base.bound : ℝ) * |dt w| ≤
        ((D.bandTimeField t ht).base.bound : ℝ) *
          D.bandCaptureScale t ht ^ 2 :=
      mul_le_mul_of_nonneg_left (hdt w) (D.bandTimeField t ht).base.bound.coe_nonneg
    linarith
  obtain ⟨η, h1, h2, h3, -, h5⟩ :=
    D.exists_chartMap_flowLine_quadrant t ht hindex
      (D.chronologicalSaddleEndpointLocalFiberCover t ht)
      (D.bandTimeField t ht) p hx₀ hfib dt hd hclose
      ⟨fun w => (D.bandTimeField t ht).base.flow x₀ (dt w),
        ((D.bandTimeField t ht).base.continuous_flow x₀).comp dt.continuous⟩
      (fun w => rfl)
  exact ⟨η, h1, h2, h3, h5⟩

end ValueSeparatedSignedMorsePackage


/-! ## The residual -/

namespace ValueSeparatedSignedMorsePackage

/-- **The before-arc band residual.**

On the side selected by the branch topology there is a *pinned* saddle band —
one with the provenance of `ProductionMorseSaddleRebasedProvenance`, exactly as
`exists_rebasedMergeBand` / `exists_rebasedSplitBand` already produce — whose
two **before complementary arcs** are chart local: each is the chart image of a
continuous family of parameters of norm at most the chart-boundary radius.

This is an *existential* statement about one band, not a universal statement
about every band with that provenance; the band an implementer has to exhibit
is the one those two theorems construct, whose before parametrizations are
`TamedField.arcClosedOrbitParam` applied to the two transported exterior cuts,
with cut parameters `0` and `1/2`.  Its two before complementary arcs are
therefore the two *closing halves*, and their chart locality is the statement
that a transported exterior cut covers all of its before component outside the
chart. -/
def ChronologicalSaddleBeforeArcBand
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
            SaddleBandBeforeArcsChartLocal (D.position.eventModel t ht)
              (D.chronologicalSaddleBoundaryRadius t ht) F) ∧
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
            SaddleBandBeforeArcsChartLocal (D.position.eventModel t ht)
              (D.chronologicalSaddleBoundaryRadius t ht) F)

end ValueSeparatedSignedMorsePackage

/-- The before-arc band residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleBeforeArcBandInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleBeforeArcBand t ht hindex

end Submission
