import Submission.ProductionMorseSaddleBandCaptureSplit

/-!
# The saddle side, conditional only on the band winding loop

`ProductionMorseSaddleBandScale` closes the saddle side from
`ProductionMorseSaddleBandScaleInputs`, whose remaining content —
after `ProductionMorseSaddleSuppliesFinal` and
`ProductionMorseSaddleBandAvoidExistence` — was

* the four cut parameters and the two chart-avoidance clauses (already
  constructed);
* the two `branch`/`hit` fields;
* one `FullChartWindingLoop` on the band boundary.

This file removes the two `hit` fields by re-instantiating the band at
`bandCaptureScale`, the scale of `ProductionMorseSaddleBandCaptureScale`, and
threading the unconditional
`chronologicalSaddleEndpointLocalFiberCover` into the residual.  What is left
is `ChronologicalSaddleBandCaptureWinding`: a chart reading of the band
boundary, for a band whose two marked subarcs are known to be two distinct
exterior cyclic cuts of the four-mark common-orbit marking, the other two cuts
being the two local branch segments.

## What the residual still asks, and what it is handed

`SaddleFlowBandMarking.ambientBandCurve` is the closed circuit

* the two complementary arcs of the two before loops,
* the two complementary arcs of the after loop,
* the four connector flow lines through the four marked cuts,

and `FullChartWindingLoop` asks for a continuous chart reading of all seven
pieces (`chartMap`, `ne_zero`, `norm_lt`, `chart`, `closed`) with total angle
increment `2 π` (`turn`).

Four of the seven pieces are chart-local at the capture scale, and
`MergeCaptureBandProvenance` / `SplitCaptureBandProvenance` are exactly the
data which say so:

* the two *after* complementary arcs are the two cuts complementary to `r₁`
  and `r₂`, and the provenance fields `iloc`, `jloc` identify the two
  remaining cuts as the ranges of `saddlePositiveSpatialSegment .negative`
  and `saddlePositiveSpatialSegment .positive` — literal `M.param` images of
  parameter norm `ρ < M.radius`, hence carrying their own chart reading;
* each of the four connectors runs from a marked chart-boundary end and stays
  within `bound * 2 * s ^ 2` of it, hence inside the endpoint-local chart at
  the capture scale, by the same estimate which
  `ProductionMorseSaddleBandCaptureHits` uses for the hits.

What is *not* supplied is that the two **before** complementary arcs are
chart-local, equivalently that the slab flow carries the marked after exterior
arcs onto the before exterior arcs.  That is the one genuinely Morse-theoretic
statement still outstanding on the saddle side.  The pieces prepared for it
are the exterior classification
`chronologicalSaddleBefore/AfterCovered_subset_union_orbits`, the uniform
exterior cut theorems `saddle*Branch_localSegment_range_eq_cut`, the scale
transport branch identifications `short*ToWindowOrbitEquiv_branch`, and — new
here — `orbitIndex_eq_of_slabFlowFamily`, which already shows that the slab
transport of a whole exterior cut lands on a *single* before component.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **Provenance of a merge-side capture band**: its two marked subarcs lie in
two distinct cyclic cuts of the four-mark common-orbit marking, and the other
two cuts are the two local branch segments. -/
def MergeCaptureBandProvenance
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos)
    (B : SaddleChartHitBand M ρ eps (-(s ^ 2)) (s ^ 2) R hregneg hregpos
      Vneg Vpos
      (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg)
      (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg)
      (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos)) : Prop :=
  ∃ iloc jloc r₁ r₂ : Fin 4,
    Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad) =
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutRange iloc ∧
    Set.range (T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad) =
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutRange jloc ∧
    iloc ≠ jloc ∧ r₁ ≠ r₂ ∧
    r₁ ≠ iloc ∧ r₁ ≠ jloc ∧ r₂ ≠ iloc ∧ r₂ ≠ jloc ∧
    (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
        hρrad hregpos Vpos).curve (Set.Icc.convexComb B.cut₀ B.cut₁ q) ∈
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutRange r₁) ∧
    (∀ q : I, (T.saddlePositiveBranchOrbitParam hindex .negative ρ s hρ hs
        hρrad hregpos Vpos).curve (Set.Icc.convexComb B.cut₂ B.cut₃ q) ∈
      (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregpos Vpos heq).cyclicCutRange r₂)

/-- The split-side analogue of `MergeCaptureBandProvenance`. -/
def SplitCaptureBandProvenance
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg)
    (B : SaddleChartHitBand M ρ eps (s ^ 2) (-(s ^ 2)) R hregpos hregneg
      Vpos Vneg
      (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos)
      (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos)
      (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg)) : Prop :=
  ∃ iloc jloc r₁ r₂ : Fin 4,
    Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad) =
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutRange iloc ∧
    Set.range (T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad) =
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutRange jloc ∧
    iloc ≠ jloc ∧ r₁ ≠ r₂ ∧
    r₁ ≠ iloc ∧ r₁ ≠ jloc ∧ r₂ ≠ iloc ∧ r₂ ≠ jloc ∧
    (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
        hρrad hregneg Vneg).curve (Set.Icc.convexComb B.cut₀ B.cut₁ q) ∈
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutRange r₁) ∧
    (∀ q : I, (T.saddleNegativeBranchOrbitParam hindex .negative ρ s hρ hs
        hρrad hregneg Vneg).curve (Set.Icc.convexComb B.cut₂ B.cut₃ q) ∈
      (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
        hregneg Vneg heq).cyclicCutRange r₂)

end StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-! ## The two capture bands at the chronological event -/

/-- **The merge-side capture band exists.** -/
theorem exists_chronologicalMergeCaptureBand
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (Vneg : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
        (D.bandCaptureScale t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (Vpos : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
        (D.bandCaptureScale t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (hne : (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg ≠
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg)
    (heq : (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos =
      (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos) :
    ∃ B : SaddleChartHitBand (D.position.eventModel t ht)
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCoverRadius t ht)
        (-(D.bandCaptureScale t ht ^ 2)) (D.bandCaptureScale t ht ^ 2)
        (D.bandTimeField t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex .negative
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex .positive
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex .negative
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos),
      (D.chronologicalEventEmbeddedShrink t ht).MergeCaptureBandProvenance
        hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
        (D.bandTimeField t ht) heq B :=
  (D.chronologicalEventEmbeddedShrink t ht).exists_mergeHitBand_of_endCapture
    hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
    (D.bandCaptureScale_pos t ht)
    (D.shortScale_sq_lt_saddleBoundary_sq t ht (D.bandCaptureScale_pos t ht)
      (D.bandCaptureScale_lt_window t ht))
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
    (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
      (D.bandCaptureScale_lt_window t ht))
    (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
      (D.bandCaptureScale_lt_window t ht)) Vneg Vpos (D.bandTimeField t ht)
    (D.bandCaptureScale_sq_le_safeTime t ht)
    (D.bandCaptureScale_flowDistance_lt t ht)
    (D.bandCoverRadius_cover t ht)
    (fun x hx ht' hf d hd => D.bandExterior_tcoord_flow_after t ht
      (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht)
      x hx ht' hf d hd)
    (fun p hfar => D.flowedPositiveBoundaryEnd_mem_negativeBranchOrbit t ht
      hindex (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht)
      Vneg p (D.bandCaptureScale_sq_le_safeTime t ht)
      (D.bandCaptureScale_positive_close t ht p) hfar)
    hne heq

/-- **The split-side capture band exists.** -/
theorem exists_chronologicalSplitCaptureBand
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (Vneg : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
        (D.bandCaptureScale t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (Vpos : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
        (D.bandCaptureScale t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (hne : (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos ≠
      (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos)
    (heq : (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg =
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg) :
    ∃ B : SaddleChartHitBand (D.position.eventModel t ht)
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCoverRadius t ht)
        (D.bandCaptureScale t ht ^ 2) (-(D.bandCaptureScale t ht ^ 2))
        (D.bandTimeField t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos Vneg
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex .negative
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex .positive
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex .negative
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg),
      (D.chronologicalEventEmbeddedShrink t ht).SplitCaptureBandProvenance
        hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
        (D.bandTimeField t ht) heq B :=
  (D.chronologicalEventEmbeddedShrink t ht).exists_splitHitBand_of_endCapture
    hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
    (D.bandCaptureScale_pos t ht)
    (D.shortScale_sq_lt_saddleBoundary_sq t ht (D.bandCaptureScale_pos t ht)
      (D.bandCaptureScale_lt_window t ht))
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
    (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
      (D.bandCaptureScale_lt_window t ht))
    (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
      (D.bandCaptureScale_lt_window t ht)) Vneg Vpos (D.bandTimeField t ht)
    (D.bandCaptureScale_sq_le_safeTime t ht)
    (D.bandCaptureScale_flowDistance_lt t ht)
    (D.bandCoverRadius_cover t ht)
    (fun x hx ht' hf d hd => D.bandExterior_tcoord_flow_before t ht
      (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht)
      x hx ht' hf d hd)
    (fun p hfar => D.flowedNegativeBoundaryEnd_mem_positiveBranchOrbit t ht
      hindex (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht)
      Vpos p (D.bandCaptureScale_sq_le_safeTime t ht)
      (D.bandCaptureScale_negative_close t ht p) hfar)
    hne heq

/-! ## The residual: a chart reading of the capture band boundary -/

/-- **The one remaining saddle-side obligation.**

For each of the two topology cases, and for every cut-and-hit band at the
capture scale whose two marked subarcs are two distinct exterior cyclic cuts of
the four-mark common-orbit marking, the band boundary carries a full chart
winding loop. -/
def ChronologicalSaddleBandCaptureWinding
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
    (∀ (heq : (D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex .negative
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos =
        (D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex .positive
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
      (B : SaddleChartHitBand (D.position.eventModel t ht)
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCoverRadius t ht)
        (-(D.bandCaptureScale t ht ^ 2)) (D.bandCaptureScale t ht ^ 2)
        (D.bandTimeField t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex .negative
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex .positive
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex .negative
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)),
      (D.chronologicalEventEmbeddedShrink t ht).MergeCaptureBandProvenance
        hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
        (D.bandTimeField t ht) heq B →
      Nonempty (FullChartWindingLoop (D.position.eventModel t ht)
        B.toTransport.marking.ambientBandCurve)) ∧
    (∀ (heq : (D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex .negative
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg =
        (D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex .positive
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
      (B : SaddleChartHitBand (D.position.eventModel t ht)
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCoverRadius t ht)
        (D.bandCaptureScale t ht ^ 2) (-(D.bandCaptureScale t ht ^ 2))
        (D.bandTimeField t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos Vneg
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex .negative
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex .positive
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex .negative
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)),
      (D.chronologicalEventEmbeddedShrink t ht).SplitCaptureBandProvenance
        hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
        (D.bandTimeField t ht) heq B →
      Nonempty (FullChartWindingLoop (D.position.eventModel t ht)
        B.toTransport.marking.ambientBandCurve))

end ValueSeparatedSignedMorsePackage

/-- The residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleBandCaptureWindingInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleBandCaptureWinding t ht hindex

/-- **The band-capture residual closes the saddle topology frame supply.** -/
theorem productionMorseSaddleTopologyFrameSupplies_of_bandCapture
    {a : ℕ} (KW : ProductionMorseSaddleBandCaptureWindingInputs a) :
    ProductionMorseSaddleTopologyFrameSupplies a := by
  intro X Y SX SY SC D t ht hpositive hindex
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  obtain ⟨Vpos⟩ := (D.shortAfterSlice t ht hb hbw).exists_tamedField
  obtain ⟨Vneg⟩ := (D.shortBeforeSlice t ht hb hbw).exists_tamedField
  obtain ⟨hmergeWind, hsplitWind⟩ := KW SC D t ht hindex Vneg Vpos
  have hmergeCase :
      (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
            hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg ≠
          (D.chronologicalEventEmbeddedShrink t
              ht).saddleNegativeBranchOrbitIndex hindex .positive
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg →
        (D.chronologicalEventEmbeddedShrink t
              ht).saddlePositiveBranchOrbitIndex hindex .negative
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos =
          (D.chronologicalEventEmbeddedShrink t
              ht).saddlePositiveBranchOrbitIndex hindex .positive
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos →
        ∃ Bd : SaddleBandTransport (D.bandTimeField t ht)
              (D.shortBeforeTimeAt_regular t ht hb hbw)
              (D.shortAfterTimeAt_regular t ht hb hbw) Vneg Vpos
              ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeBranchOrbitIndex hindex .negative
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
                (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg)
              ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeBranchOrbitIndex hindex .positive
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
                (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg)
              ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveBranchOrbitIndex hindex .negative
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
                (D.shortAfterTimeAt_regular t ht hb hbw) Vpos),
          Nonempty (FullChartWindingLoop (D.position.eventModel t ht)
            Bd.marking.ambientBandCurve) := by
    intro hne heq
    obtain ⟨B, hprov⟩ :=
      D.exists_chronologicalMergeCaptureBand t ht hindex Vneg Vpos hne heq
    exact ⟨B.toTransport, hmergeWind heq B hprov⟩
  have hsplitCase :
      (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
            hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos ≠
          (D.chronologicalEventEmbeddedShrink t
              ht).saddlePositiveBranchOrbitIndex hindex .positive
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos →
        (D.chronologicalEventEmbeddedShrink t
              ht).saddleNegativeBranchOrbitIndex hindex .negative
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg =
          (D.chronologicalEventEmbeddedShrink t
              ht).saddleNegativeBranchOrbitIndex hindex .positive
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg →
        ∃ Bd : SaddleBandTransport (D.bandTimeField t ht)
              (D.shortAfterTimeAt_regular t ht hb hbw)
              (D.shortBeforeTimeAt_regular t ht hb hbw) Vpos Vneg
              ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveBranchOrbitIndex hindex .negative
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
                (D.shortAfterTimeAt_regular t ht hb hbw) Vpos)
              ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveBranchOrbitIndex hindex .positive
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
                (D.shortAfterTimeAt_regular t ht hb hbw) Vpos)
              ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeBranchOrbitIndex hindex .negative
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
                (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg),
          Nonempty (FullChartWindingLoop (D.position.eventModel t ht)
            Bd.marking.ambientBandCurve) := by
    intro hne heq
    obtain ⟨B, hprov⟩ :=
      D.exists_chronologicalSplitCaptureBand t ht hindex Vneg Vpos hne heq
    exact ⟨B.toTransport, hsplitWind heq B hprov⟩
  have hdim : 3 ≤ a + 2 + 1 := by omega
  have hcircle := productionMorseSaddleChartCircleFrameClassOne a
    (D.chronologicalEventEmbeddedShrink t ht) hindex
    (D.chronologicalSaddleBoundaryRadius_pos t ht)
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
  have hframePosNeg := D.orbitFrameClass_shortAfter t ht hb hbw Vpos
    ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
      hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.shortAfterTimeAt_regular t ht hb hbw) Vpos)
  have hframePosPos := D.orbitFrameClass_shortAfter t ht hb hbw Vpos
    ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
      hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.shortAfterTimeAt_regular t ht hb hbw) Vpos)
  have hframeNegNeg := D.orbitFrameClass_shortBefore t ht hb hbw Vneg
    ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
      hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg)
  have hframeNegPos := D.orbitFrameClass_shortBefore t ht hb hbw Vneg
    ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
      hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg)
  constructor
  · intro Htop
    have hposEq :
        (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
            hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos =
          (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
            hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos := by
      apply (D.shortAfterToWindowOrbitEquiv t ht hb hbw Vpos).injective
      rw [D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos
          SaddleBranch.negative,
        D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos
          SaddleBranch.positive]
      exact Htop.positive_eq
    have hnegNe :
        (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
            hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg ≠
          (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
            hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg := by
      intro heq'
      apply Htop.negative_ne
      rw [← D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg
          SaddleBranch.negative,
        ← D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg
          SaddleBranch.positive, heq']
    obtain ⟨Bd, ⟨W⟩⟩ := hmergeCase hnegNe hposEq
    obtain ⟨H, hregH, hHclosed⟩ :=
      exists_regularHomotopy_of_fullChartWindingLoop
        (D.chronologicalEventFullRadiusSmooth t ht)
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) W
    have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
      (D.chronologicalEventEmbeddedShrink t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) Bd.marking H
      hregH hHclosed
    have hsplice := orbitFrameClass_splice_of_flowConjugateBandLift hdim
      Bd.marking
      (Bd.marking.toMarking.conjugateCosetBandLift_of_bandClass hdim
        (hF.trans hcircle))
    refine ⟨?_⟩
    rw [← D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos
        SaddleBranch.negative,
      ← D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg
        SaddleBranch.negative,
      ← D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg
        SaddleBranch.positive,
      ← hframePosNeg, ← hframeNegNeg, ← hframeNegPos]
    exact hsplice
  · intro Htop
    have hnegEq :
        (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
            hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg =
          (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
            hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg := by
      apply (D.shortBeforeToWindowOrbitEquiv t ht hb hbw Vneg).injective
      rw [D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg
          SaddleBranch.negative,
        D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg
          SaddleBranch.positive]
      exact Htop.negative_eq
    have hposNe :
        (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
            hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos ≠
          (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
            hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos := by
      intro heq'
      apply Htop.positive_ne
      rw [← D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos
          SaddleBranch.negative,
        ← D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos
          SaddleBranch.positive, heq']
    obtain ⟨Bd, ⟨W⟩⟩ := hsplitCase hposNe hnegEq
    obtain ⟨H, hregH, hHclosed⟩ :=
      exists_regularHomotopy_of_fullChartWindingLoop
        (D.chronologicalEventFullRadiusSmooth t ht)
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) W
    have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
      (D.chronologicalEventEmbeddedShrink t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) Bd.marking H
      hregH hHclosed
    have hsplice := orbitFrameClass_splice_of_flowConjugateBandLift hdim
      Bd.marking
      (Bd.marking.toMarking.conjugateCosetBandLift_of_bandClass hdim
        (hF.trans hcircle))
    refine ⟨?_⟩
    rw [← D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg
        SaddleBranch.negative,
      ← D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos
        SaddleBranch.negative,
      ← D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos
        SaddleBranch.positive,
      ← hframeNegNeg, ← hframePosNeg, ← hframePosPos]
    exact hsplice

/-- **The whole saddle side from the band winding loop alone.** -/
theorem productionMorseSaddleSupplies_of_bandCapture
    {a : ℕ} (KW : ProductionMorseSaddleBandCaptureWindingInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily
    (productionMorseSaddlePairingFamily a)
    (productionMorseSaddleTopologyFrameSupplies_of_bandCapture KW)

end Submission
