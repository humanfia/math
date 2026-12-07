import Submission.ProductionMorseSaddleOctagonPlacement
import Submission.ProductionMorseSaddleRebasedSignedCapstone

/-!
# The saddle side from eight local chart placements

This is the sign-free, ledger-free replacement for
`ChronologicalSaddleRebasedBandWindingSigned`.

`ProductionMorseSaddleOctagonPlacement` proves that a band circuit whose eight
arcs are read in the chart with signs running once around the four quadrants
winds exactly once — counterclockwise or clockwise according to the pattern, and
the orientation-free residual accepts either.  So the *entire angle ledger*
(item 2 of the committed satisfiability check: "the angle ledger `= ± 2 π`") is
discharged here, and what is left of the saddle residual is only item 1, in the
sharpest possible form:

> **Place the eight arcs of the band circuit in the event chart, with the eight
> coordinate signs.**

No angle, no winding number, no arctangent, no `2 π`.  Concretely
`ChronologicalSaddleRebasedBandOctagon` asks, for each pinned band `F`, for a
`SaddleBandOctagonReading`: a radius `r < T.radius`, eight continuous chart maps
of parameter norm `≤ r` whose chart images are the eight arcs, and *one of five*
cyclic sign patterns.

## Why this is strictly weaker than the committed residual

`productionMorseSaddleRebasedBandWindingSignedInputs_of_octagon` derives the
committed orientation-free residual from it, so
`productionMorseSaddleSupplies_of_octagon` closes the whole saddle side, exactly
as `productionMorseSaddleSupplies_of_rebasedBandCaptureSigned` does.

## Satisfiability check

The residual is checked against the instantiation as follows.  Write
`α = √((ρ² + s²)/2)`, `β = saddleBoundaryParameter ρ s = √((ρ² - s²)/2)`, so
`0 < β < α`, and recall that in the event chart the two levels are the
hyperbolas `x² - y² = ± s²`.

* **The two after arcs.**  `RebasedMergeBandProvenance` places them on
  `saddlePositiveSpatialSegment .positive` and `.negative`; those are the two
  branches of `x² - y² = s²`, so the third arc has `x > 0` throughout and the
  seventh `x < 0` (`signedBranch_saddlePositiveSegmentParam_apply_zero_pos`).
  On the split side `RebasedSplitBandProvenance` places them on the two
  branches of `x² - y² = -s²`, so the third has `y > 0` and the seventh
  `y < 0` (`signedBranch_saddleNegativeSegmentParam_apply_one_pos`).
* **The two before arcs** are arcs of the *other* level, so they constrain the
  other coordinate: on the merge side the first and fifth keep the sign of `y`,
  on the split side the sign of `x`.  Their two signs are opposite, because the
  two before orbits are the two distinct branch components (`hne`).
* **The four connectors** stay in the open quadrant named by the two labels of
  the marked chart-boundary end they issue from
  (`exists_chartMap_flowLine_quadrant`), and each joins the end of one segment
  arc to the start of the next, so the eight quadrants visited are consecutive.

Hence the merge side realizes `ClockwiseSigns` (first arc `y > 0`) or
`SouthSigns` (first arc `y < 0`) — both have third arc `x > 0`, seventh `x < 0`
— and the split side realizes `EastSigns` (first arc `x > 0`) or `WestSigns`
(first arc `x < 0`) — both have third arc `y > 0`, seventh `y < 0`.  All four
are among the five alternatives of `SaddleBandOctagonReading`, so no orientation
or labelling accident can make the residual unsatisfiable.  (The fifth,
`CounterclockwiseSigns`, is the `π`-rotation of `SouthSigns`; it is kept because
it costs nothing and only weakens the residual further.)

This is the reason the disjunction is five-fold rather than one: the earlier,
one-sided form of the winding residual was refuted precisely by an orientation
accident, and the sign of the winding is genuinely *not* constant across the two
band sides.  Here neither the orientation nor the starting quadrant has to be
predicted.

## What an implementer now has to supply

For the four *connectors* the chart map and both signs are already available:
`ValueSeparatedSignedMorsePackage.exists_chartMap_flowLine_quadrant` produces a
continuous chart map of parameter norm `≤ chronologicalSaddleEndpointParamRadius`
with `0 < signedBranch p.1 (η w 0)` and `0 < signedBranch p.2 (η w 1)`, i.e. the
connector confined to the open quadrant named by the labels of the marked end it
issues from.

For the two *after* arcs the band provenance places them on the two local branch
segments, and
`StandardMorseEventAt.EmbeddedShrink.exists_chartMap_of_saddlePositiveSpatialSegment`
turns that into a chart map with
`signedBranch_saddlePositiveSegmentParam_apply_zero_pos` giving the sign of the
first coordinate.

Only the two *before* arcs remain — item 1 of the committed check.  For those,
`exists_chartReads_of_near_center` and
`spacePart_param_mem_union_saddleNegativeSpatialSegments_of_norm_le` reduce the
sign to the chart locality, which is the last open statement of the project.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## The two admissible sign patterns -/

section Signs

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
variable {M : StandardMorseEventAt (n := n) C center}
variable {F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat}

/-- **The counterclockwise sign pattern.**  The circuit runs
`Q1 → Q2 → Q3 → Q4 → Q1`: the first before arc crosses the positive `y`-axis,
the first connector sits in `Q2`, the first after arc crosses the negative
`x`-axis, and so on. -/
def OctagonPlacement.CounterclockwiseSigns {T : M.EmbeddedShrink} {r : ℝ}
    (P : OctagonPlacement T F r) : Prop :=
  (∀ u : I, 0 < P.eta₁ u 1) ∧
    (∀ u : I, P.eta₂ u 0 < 0) ∧ (∀ u : I, 0 < P.eta₂ u 1) ∧
    (∀ u : I, P.eta₃ u 0 < 0) ∧
    (∀ u : I, P.eta₄ u 0 < 0) ∧ (∀ u : I, P.eta₄ u 1 < 0) ∧
    (∀ u : I, P.eta₅ u 1 < 0) ∧
    (∀ u : I, 0 < P.eta₆ u 0) ∧ (∀ u : I, P.eta₆ u 1 < 0) ∧
    (∀ u : I, 0 < P.eta₇ u 0) ∧
    (∀ u : I, 0 < P.eta₈ u 0) ∧ (∀ u : I, 0 < P.eta₈ u 1)

/-- **The clockwise sign pattern.**  The circuit runs
`Q2 → Q1 → Q4 → Q3 → Q2`. -/
def OctagonPlacement.ClockwiseSigns {T : M.EmbeddedShrink} {r : ℝ}
    (P : OctagonPlacement T F r) : Prop :=
  (∀ u : I, 0 < P.eta₁ u 1) ∧
    (∀ u : I, 0 < P.eta₂ u 0) ∧ (∀ u : I, 0 < P.eta₂ u 1) ∧
    (∀ u : I, 0 < P.eta₃ u 0) ∧
    (∀ u : I, 0 < P.eta₄ u 0) ∧ (∀ u : I, P.eta₄ u 1 < 0) ∧
    (∀ u : I, P.eta₅ u 1 < 0) ∧
    (∀ u : I, P.eta₆ u 0 < 0) ∧ (∀ u : I, P.eta₆ u 1 < 0) ∧
    (∀ u : I, P.eta₇ u 0 < 0) ∧
    (∀ u : I, P.eta₈ u 0 < 0) ∧ (∀ u : I, 0 < P.eta₈ u 1)

/-- **The counterclockwise pattern starting in the lower half-plane.**  This is
the `π`-rotation of `CounterclockwiseSigns`, and it is one of the two patterns
compatible with a *merge*-side band, whose two after arcs lie on the two upper
local branch segments and so keep the sign of their first coordinate. -/
def OctagonPlacement.SouthSigns {T : M.EmbeddedShrink} {r : ℝ}
    (P : OctagonPlacement T F r) : Prop :=
  (∀ u : I, P.eta₁ u 1 < 0) ∧
    (∀ u : I, 0 < P.eta₂ u 0) ∧ (∀ u : I, P.eta₂ u 1 < 0) ∧
    (∀ u : I, 0 < P.eta₃ u 0) ∧
    (∀ u : I, 0 < P.eta₄ u 0) ∧ (∀ u : I, 0 < P.eta₄ u 1) ∧
    (∀ u : I, 0 < P.eta₅ u 1) ∧
    (∀ u : I, P.eta₆ u 0 < 0) ∧ (∀ u : I, 0 < P.eta₆ u 1) ∧
    (∀ u : I, P.eta₇ u 0 < 0) ∧
    (∀ u : I, P.eta₈ u 0 < 0) ∧ (∀ u : I, P.eta₈ u 1 < 0)

/-- **The counterclockwise pattern starting in the right half-plane.**  One of
the two patterns compatible with a *split*-side band, whose two after arcs lie
on the two lower local branch segments and so keep the sign of their second
coordinate. -/
def OctagonPlacement.EastSigns {T : M.EmbeddedShrink} {r : ℝ}
    (P : OctagonPlacement T F r) : Prop :=
  (∀ u : I, 0 < P.eta₁ u 0) ∧
    (∀ u : I, 0 < P.eta₂ u 0) ∧ (∀ u : I, 0 < P.eta₂ u 1) ∧
    (∀ u : I, 0 < P.eta₃ u 1) ∧
    (∀ u : I, P.eta₄ u 0 < 0) ∧ (∀ u : I, 0 < P.eta₄ u 1) ∧
    (∀ u : I, P.eta₅ u 0 < 0) ∧
    (∀ u : I, P.eta₆ u 0 < 0) ∧ (∀ u : I, P.eta₆ u 1 < 0) ∧
    (∀ u : I, P.eta₇ u 1 < 0) ∧
    (∀ u : I, 0 < P.eta₈ u 0) ∧ (∀ u : I, P.eta₈ u 1 < 0)

/-- **The clockwise pattern starting in the left half-plane.**  The other
split-side pattern. -/
def OctagonPlacement.WestSigns {T : M.EmbeddedShrink} {r : ℝ}
    (P : OctagonPlacement T F r) : Prop :=
  (∀ u : I, P.eta₁ u 0 < 0) ∧
    (∀ u : I, P.eta₂ u 0 < 0) ∧ (∀ u : I, 0 < P.eta₂ u 1) ∧
    (∀ u : I, 0 < P.eta₃ u 1) ∧
    (∀ u : I, 0 < P.eta₄ u 0) ∧ (∀ u : I, 0 < P.eta₄ u 1) ∧
    (∀ u : I, 0 < P.eta₅ u 0) ∧
    (∀ u : I, 0 < P.eta₆ u 0) ∧ (∀ u : I, P.eta₆ u 1 < 0) ∧
    (∀ u : I, P.eta₇ u 1 < 0) ∧
    (∀ u : I, P.eta₈ u 0 < 0) ∧ (∀ u : I, P.eta₈ u 1 < 0)

/-- **An octagon chart reading of a saddle band.**  The whole of what the saddle
residual still needs: the eight arcs of the band circuit placed in the event
chart, with their coordinate signs running once around — in any one of the five
admissible cyclic patterns. -/
def SaddleBandOctagonReading (T : M.EmbeddedShrink)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  ∃ r : ℝ, r < T.radius ∧ ∃ P : OctagonPlacement T F r,
    P.CounterclockwiseSigns ∨ P.ClockwiseSigns ∨ P.SouthSigns ∨
      P.EastSigns ∨ P.WestSigns

/-- **An octagon chart reading gives the orientation-free winding loop.** -/
theorem windingLoop_or_rev_of_saddleBandOctagonReading (T : M.EmbeddedShrink)
    (h : SaddleBandOctagonReading T F) :
    Nonempty (FullChartWindingLoop M F.ambientBandCurve) ∨
      Nonempty (FullChartWindingLoop M (revCM F.ambientBandCurve)) := by
  obtain ⟨r, hr, P, hsigns⟩ := h
  rcases hsigns with hccw | hcw | hs | he | hw
  · obtain ⟨s₁, s₂, s₂', s₃, s₄, s₄', s₅, s₆, s₆', s₇, s₈, s₈'⟩ := hccw
    exact Or.inl ⟨fullChartWindingLoop_of_octagonPlacement T hr P s₁ s₂ s₂' s₃
      s₄ s₄' s₅ s₆ s₆' s₇ s₈ s₈'⟩
  · obtain ⟨s₁, s₂, s₂', s₃, s₄, s₄', s₅, s₆, s₆', s₇, s₈, s₈'⟩ := hcw
    exact Or.inr ⟨fullChartWindingLoop_rev_of_octagonPlacement T hr P s₁ s₂ s₂'
      s₃ s₄ s₄' s₅ s₆ s₆' s₇ s₈ s₈'⟩
  · obtain ⟨s₁, s₂, s₂', s₃, s₄, s₄', s₅, s₆, s₆', s₇, s₈, s₈'⟩ := hs
    exact Or.inl ⟨fullChartWindingLoop_of_octagonPlacement_south T hr P s₁ s₂
      s₂' s₃ s₄ s₄' s₅ s₆ s₆' s₇ s₈ s₈'⟩
  · obtain ⟨s₁, s₂, s₂', s₃, s₄, s₄', s₅, s₆, s₆', s₇, s₈, s₈'⟩ := he
    exact Or.inl ⟨fullChartWindingLoop_of_octagonPlacement_east T hr P s₁ s₂
      s₂' s₃ s₄ s₄' s₅ s₆ s₆' s₇ s₈ s₈'⟩
  · obtain ⟨s₁, s₂, s₂', s₃, s₄, s₄', s₅, s₆, s₆', s₇, s₈, s₈'⟩ := hw
    exact Or.inr ⟨fullChartWindingLoop_rev_of_octagonPlacement_west T hr P s₁ s₂
      s₂' s₃ s₄ s₄' s₅ s₆ s₆' s₇ s₈ s₈'⟩

end Signs

/-! ## The residual, restated -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **The octagon residual.**

Identical to `ChronologicalSaddleRebasedBandWindingSigned` except that the
conclusion is the purely local `SaddleBandOctagonReading` instead of a full
chart winding loop: eight chart placements with eight signs, no angle. -/
def ChronologicalSaddleRebasedBandOctagon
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
          (D.bandCaptureScale_lt_window t ht))))
    (e₁ e₂ : SaddleBranch),
    (∀ F : SaddleFlowBandMarking (D.bandTimeField t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex e₁
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vneg)
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex e₂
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
      (D.chronologicalEventEmbeddedShrink t ht).RebasedMergeBandProvenance
        hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
        (D.bandTimeField t ht) F →
      SaddleBandOctagonReading (D.chronologicalEventEmbeddedShrink t ht) F) ∧
    (∀ F : SaddleFlowBandMarking (D.bandTimeField t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos Vneg
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex e₁
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.shortScale_sq_lt_saddleBoundary_sq t ht
            (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
            (D.bandCaptureScale_lt_window t ht)) Vpos)
        ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex e₂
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
      (D.chronologicalEventEmbeddedShrink t ht).RebasedSplitBandProvenance
        hindex (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht
          (D.bandCaptureScale_pos t ht) (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg Vpos
        (D.bandTimeField t ht) F →
      SaddleBandOctagonReading (D.chronologicalEventEmbeddedShrink t ht) F)

end ValueSeparatedSignedMorsePackage

/-- The octagon residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleRebasedBandOctagonInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleRebasedBandOctagon t ht hindex

/-- **The octagon residual implies the committed orientation-free residual.** -/
theorem productionMorseSaddleRebasedBandWindingSignedInputs_of_octagon
    {a : ℕ} (KP : ProductionMorseSaddleRebasedBandOctagonInputs a) :
    ProductionMorseSaddleRebasedBandWindingSignedInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos e₁ e₂
  refine ⟨fun F hprov => ?_, fun F hprov => ?_⟩
  · exact windingLoop_or_rev_of_saddleBandOctagonReading
      (D.chronologicalEventEmbeddedShrink t ht)
      ((KP C D t ht hindex Vneg Vpos e₁ e₂).1 F hprov)
  · exact windingLoop_or_rev_of_saddleBandOctagonReading
      (D.chronologicalEventEmbeddedShrink t ht)
      ((KP C D t ht hindex Vneg Vpos e₁ e₂).2 F hprov)

/-- **The whole saddle side from eight local chart placements.** -/
theorem productionMorseSaddleSupplies_of_octagon
    {a : ℕ} (KP : ProductionMorseSaddleRebasedBandOctagonInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_rebasedBandCaptureSigned
    (productionMorseSaddleRebasedBandWindingSignedInputs_of_octagon KP)

end Submission

