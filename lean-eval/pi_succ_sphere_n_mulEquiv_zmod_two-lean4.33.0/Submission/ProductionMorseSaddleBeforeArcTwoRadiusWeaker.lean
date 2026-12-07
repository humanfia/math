import Submission.ProductionMorseSaddleBeforeArcCoveringTwoRadius

/-!
# The two-radius covering residual is weaker than the committed one

`SaddleBandBeforeArcsCovering F S₁ S₂` is *antitone* in `S₁` and `S₂`: it says
the part of each before component outside `Sᵢ` is covered by the band's own
transported exterior cut, so enlarging `Sᵢ` weakens it.  Since the local branch
segments grow with the chart radius
(`range_saddleNegativeSpatialSegment_mono`) and
`chronologicalSaddleBoundaryRadius < chronologicalSaddleEndpointParamRadius`,

```
ProductionMorseSaddleBeforeArcCoveringInputs a →
  ProductionMorseSaddleBeforeArcCoveringTwoRadiusInputs a
```

so the two-radius residual of `ProductionMorseSaddleBeforeArcCoveringTwoRadius`
is a *strictly weaker* obligation than the committed one, and it closes the
whole saddle side just the same
(`productionMorseSaddleSupplies_of_beforeArcCoveringTwoRadius`).

## Why the weaker one is the right one to commit to

For the band produced by `exists_rebasedMergeBand_pinned` the two ends of the
first before complementary arc are `F.before₁Param.curve halfI` and
`F.before₁Param.curve 1`, i.e. the two ends of the transported exterior cut
`psi₁`, i.e. the backward slab-flow images of two chart-boundary ends of
parameter norm exactly `chronologicalSaddleBoundaryRadius`.
`mem_of_saddleBandBeforeArcsInRange` below extracts from the residual that both
of them must lie in `S₁`.  With `S₁` taken at the boundary radius that says the
backward slab flow moves a chart-boundary end *inwards* in the chart parameter,
which no hypothesis of the package provides — the only available bound,
`exists_saddleEndpointLevelParamCapture`, places the flowed end at parameter
norm below `chronologicalSaddleEndpointParamRadius`, which is strictly *above*
the boundary radius.  With `S₁` taken at
`chronologicalSaddleEndpointParamRadius` the requirement is exactly what that
capture theorem supplies.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## Antitonicity of the covering statement -/

section Antitone

variable {n : ℕ} {C : LevelCobordismData n}
variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **Enlarging the two prescribed sets weakens the covering statement.** -/
theorem saddleBandBeforeArcsCovering_mono
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    {S₁ S₂ S₁' S₂' : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h₁ : S₁ ⊆ S₁') (h₂ : S₂ ⊆ S₂')
    (h : SaddleBandBeforeArcsCovering F S₁ S₂) :
    SaddleBandBeforeArcsCovering F S₁' S₂' :=
  ⟨fun x hx => h.1 ⟨hx.1, fun hc => hx.2 (h₁ hc)⟩,
    fun x hx => h.2 ⟨hx.1, fun hc => hx.2 (h₂ hc)⟩⟩

/-- **The two ends of the first before complementary arc must lie in `S₁`.**

Taking `q = 0` and `q = 1` in the first clause of
`SaddleBandBeforeArcsInRange`. -/
theorem mem_of_saddleBandBeforeArcsInRange
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (h : SaddleBandBeforeArcsInRange F S₁ S₂) :
    F.before₁Param.curve F.before₁Cut₁ ∈ S₁ ∧
      F.before₁Param.curve 1 ∈ S₁ ∧
      F.before₂Param.curve F.before₂Cut₁ ∈ S₂ ∧
      F.before₂Param.curve 1 ∈ S₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 := h.1 0
    rwa [Set.Icc.convexComb_zero] at h0
  · have h1 := h.1 1
    rwa [Set.Icc.convexComb_one] at h1
  · have h0 := h.2.2.1 0
    rwa [Set.Icc.convexComb_zero] at h0
  · have h1 := h.2.2.1 1
    rwa [Set.Icc.convexComb_one] at h1

end Antitone

/-! ## The committed residual implies the two-radius one -/

theorem productionMorseSaddleBeforeArcCoveringTwoRadiusInputs_of_covering
    {a : ℕ} (KC : ProductionMorseSaddleBeforeArcCoveringInputs a) :
    ProductionMorseSaddleBeforeArcCoveringTwoRadiusInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hs0 : D.bandCaptureScale t ht ≠ 0 := ne_of_gt hb
  have hle : D.chronologicalSaddleBoundaryRadius t ht ≤
      D.chronologicalSaddleEndpointParamRadius t ht :=
    (D.chronologicalSaddleBoundaryRadius_lt_endpointParamRadius t ht).le
  have hsubNeg : ∀ e : SaddleBranch,
      Set.range ((D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeSpatialSegment e
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)) ⊆
      Set.range ((D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeSpatialSegment e
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht hb hbw)
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)) := by
    intro e
    exact (D.chronologicalEventEmbeddedShrink t
        ht).range_saddleNegativeSpatialSegment_mono e hs0
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.shortScale_sq_lt_endpointParam_sq t ht hb hbw)
      (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht) hle
  have hsubPos : ∀ e : SaddleBranch,
      Set.range ((D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveSpatialSegment e
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)) ⊆
      Set.range ((D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveSpatialSegment e
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht hb hbw)
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)) := by
    intro e
    exact (D.chronologicalEventEmbeddedShrink t
        ht).range_saddlePositiveSpatialSegment_mono e hs0
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.shortScale_sq_lt_endpointParam_sq t ht hb hbw)
      (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht) hle
  constructor
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hcov⟩ :=
      (KC C D t ht hindex Vneg Vpos).1 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov, hpin,
      saddleBandBeforeArcsCovering_mono F (hsubNeg e₁) (hsubNeg e₂) hcov⟩
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hcov⟩ :=
      (KC C D t ht hindex Vneg Vpos).2 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov, hpin,
      saddleBandBeforeArcsCovering_mono F (hsubPos e₁) (hsubPos e₂) hcov⟩

end Submission
