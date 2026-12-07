import Submission.ProductionMorseSaddleReversedFrameClass

/-!
# The saddle side from an *orientation-free* pinned band winding loop

This is the sign-corrected replacement for
`ProductionMorseSaddleRebasedCapstone.ChronologicalSaddleRebasedBandWinding`.

## Why the committed residual is not satisfiable on the merge side

`FullChartWindingLoop M z` demands `chartAngle … 1 = chartAngle … 0 + 2 π` —
winding `+1`, not `±1`.  For the pinned band that sign is decided, and it comes
out *negative* in half the cases.  The computation is elementary and entirely
inside `FramedMorseEventExcision`:

* the chart-parameter plane carries `tcoord = tcoord center + x² - y²`, so with
  `α := √((ρ² + s²)/2)` and `β := saddleBoundaryParameter ρ s = √((ρ² - s²)/2)`
  (note `0 < β < α`) the four truncated local branches are the four segments
  `x = ±α, y ∈ [-β, β]` (after level) and `y = ±α, x ∈ [-β, β]` (before level),
  whose eight ends lie on the parameter circle of radius `ρ` at the angles
  `±θ₀, π/2 ∓ θ₀, π ∓ θ₀, 3π/2 ∓ θ₀` with `θ₀ = arctan (β/α) ∈ (0, π/4)`;
* `saddlePositiveSegmentParam b ρ s u
     = pairToMorseParam (saddlePositiveArc b s (saddleSegmentCoordinate ρ s u))`
  and `saddlePositiveArc b a c = (signedBranch b √(a² + c²), c)`: the **positive**
  level is parametrized by its `y` coordinate, so on the branch `b = .negative`
  (`x = -α < 0`) the parameter runs `(-α, -β) → (-α, β)`, i.e. `Q3 → Q2`, and
  the chart angle *decreases* by `2 θ₀`;
* `saddleNegativeArc b a c = (c, signedBranch b √(a² + c²))`: the **negative**
  level is parametrized by its `x` coordinate, so on `b = .negative`
  (`y = -α < 0`) the parameter runs `(-β, -α) → (β, -α)`, i.e. `Q3 → Q4`, and
  the chart angle *increases* by `2 θ₀`.

Both rebased after-parametrizations are based at the `.negative` segment's own
starting point — `saddlePositiveRebasedParam.p
= T.saddlePositiveSpatialSegment .negative ρ s … 0` in
`ProductionMorseSaddleRebasedBand`, and the exactly parallel
`saddleNegativeRebasedParam.p = T.saddleNegativeSpatialSegment .negative ρ s … 0`
in `ProductionMorseSaddleRebasedSplitBand` — and `afterCut₃ = 1`, so

```
arcBand₂ = loopWrap ambientAfterLoop 1 afterCut₀
```

is the constant path at `curve 1 = curve 0` followed by `curve` on
`[0, afterCut₀]`, which is exactly the `.negative` local segment traversed from
its `u = 0` end to its `u = 1` end.  On the merge side that is `Q3 → Q2`; on the
split side it is `Q3 → Q4`.

The remaining seven arcs cannot undo this.  The four connectors are the
critical-slab flow lines through the marked ends, and
`exists_saddleEndpointLevelParamCapture` produces for each of their points a
chart parameter `u` with `0 < signedBranch p.1 (u 0)` and
`0 < signedBranch p.2 (u 1)` — the whole connector stays inside *one open
quadrant*, so it crosses no coordinate half-axis.  The four local segments cross
one half-axis each (`(±α, 0)` and `(0, ±α)`), and the circuit
`((L₁⁻¹ ∙ c₁) ∙ (B₁ ∙ c₂⁻¹)) ∙ ((L₂⁻¹ ∙ c₃) ∙ (B₂ ∙ c₀⁻¹))` traverses all four
exactly once.  A closed curve of the punctured plane crossing each of the four
half-axes exactly once has winding `±1`, with the sign of its single crossing of
the negative `x`-axis; that crossing is `arcBand₂`, hence

```
merge side :  winding = -1      split side :  winding = +1.
```

So `ChronologicalSaddleRebasedBandWinding` is refuted on the merge side, and no
amount of work on the chart locality of the two before arcs can repair it: if
the before arcs *do* lie in the chart the winding is `-1`, and if they do not
there is no chart reading at all.

## The repair

The band ledger is `ZMod 2`-valued, and `loopClassZ2_reverse` says a loop and
its time reversal have the same class.  The residual therefore only ever needed
the winding *up to sign*, and this file states it that way:
`ChronologicalSaddleRebasedBandWindingSigned` asks for a full chart winding loop
on `F.ambientBandCurve` **or** on its reversal `revCM F.ambientBandCurve`.

* `productionMorseSaddleTopologyFrameSupplies_of_rebasedBandCaptureSigned` and
  `productionMorseSaddleSupplies_of_rebasedBandCaptureSigned` are the exact
  analogues of the committed capstones — the only change is the three-line block
  which turns the winding loop into the ledger, now
  `pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass_of_signed`.
* `chronologicalSaddleRebasedBandWindingSigned_of_rebasedBandWinding` records
  that the new residual is *strictly weaker* than the committed one, so nothing
  proved against the old statement is lost.

## What is still open against the corrected residual

Exactly the two items of the committed satisfiability check, with the sign
removed from the second:

1. **Chart locality of the two before complementary arcs.**  The closing halves
   of `TamedField.arcClosedOrbitParam` on the two transported exterior cuts must
   be shown to lie in the chart, in the `exists_chartReads_of_param_image` shape
   `∃ v, ‖v‖ ≤ r < T.radius ∧ M.param v = ·`; the content is that the
   transported exterior cut covers all of `O₁` outside the chart.
2. **The angle ledger `= ± 2 π`.**  With the octagon description above this is
   the four-quarter ledger: four local segments contributing `∓ 2 θ₀` each and
   four connectors contributing `∓ (π/2 - 2 θ₀)` each, all with the same sign.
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

/-- **The orientation-free pinned band winding residual.**

Identical to `ChronologicalSaddleRebasedBandWinding` except that the band
boundary may be read in the chart with *either* orientation.  See the module
docstring: the committed one-sided form is refuted on the merge side. -/
def ChronologicalSaddleRebasedBandWindingSigned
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
      Nonempty (FullChartWindingLoop (D.position.eventModel t ht)
          F.ambientBandCurve) ∨
        Nonempty (FullChartWindingLoop (D.position.eventModel t ht)
          (revCM F.ambientBandCurve))) ∧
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
      Nonempty (FullChartWindingLoop (D.position.eventModel t ht)
          F.ambientBandCurve) ∨
        Nonempty (FullChartWindingLoop (D.position.eventModel t ht)
          (revCM F.ambientBandCurve)))

end ValueSeparatedSignedMorsePackage

/-- The orientation-free pinned residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleRebasedBandWindingSignedInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleRebasedBandWindingSigned t ht hindex

/-- **The committed one-sided residual implies the orientation-free one.**  So
the correction only weakens what has to be supplied. -/
theorem productionMorseSaddleRebasedBandWindingSignedInputs_of_rebased
    {a : ℕ} (KW : ProductionMorseSaddleRebasedBandWindingInputs a) :
    ProductionMorseSaddleRebasedBandWindingSignedInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos e₁ e₂
  exact ⟨fun F hprov => Or.inl ((KW C D t ht hindex Vneg Vpos e₁ e₂).1 F hprov),
    fun F hprov => Or.inl ((KW C D t ht hindex Vneg Vpos e₁ e₂).2 F hprov)⟩

/-- **The orientation-free pinned band residual closes the saddle topology
frame supply.** -/
theorem productionMorseSaddleTopologyFrameSupplies_of_rebasedBandCaptureSigned
    {a : ℕ} (KW : ProductionMorseSaddleRebasedBandWindingSignedInputs a) :
    ProductionMorseSaddleTopologyFrameSupplies a := by
  have branchSum (f : SaddleBranch → ZMod 2) {e₁ e₂ : SaddleBranch}
      (hne : e₁ ≠ e₂) :
      f e₁ + f e₂ = f .negative + f .positive := by
    cases e₁ <;> cases e₂
    · exact (hne rfl).elim
    · exact add_comm _ _
    · rfl
    · exact (hne rfl).elim
  intro X Y SX SY SC D t ht hpositive hindex
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  obtain ⟨Vpos⟩ := (D.shortAfterSlice t ht hb hbw).exists_tamedField
  obtain ⟨Vneg⟩ := (D.shortBeforeSlice t ht hb hbw).exists_tamedField
  have hdim : 3 ≤ a + 2 + 1 := by omega
  have hcircle := productionMorseSaddleChartCircleFrameClassOne a
    (D.chronologicalEventEmbeddedShrink t ht) hindex
    (D.chronologicalSaddleBoundaryRadius_pos t ht)
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
  have hframePos (branch : SaddleBranch) :=
    D.orbitFrameClass_shortAfter t ht hb hbw Vpos
    ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
      hindex branch (D.chronologicalSaddleBoundaryRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.shortAfterTimeAt_regular t ht hb hbw) Vpos)
  have hframeNeg (branch : SaddleBranch) :=
    D.orbitFrameClass_shortBefore t ht hb hbw Vneg
    ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
      hindex branch (D.chronologicalSaddleBoundaryRadius t ht)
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
    have hsplice : ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
        Vpos.orbitFrameClass
            ((D.chronologicalEventEmbeddedShrink t
                ht).saddlePositiveBranchOrbitIndex hindex .negative
              (D.chronologicalSaddleBoundaryRadius t ht)
              (D.bandCaptureScale t ht)
              (D.chronologicalSaddleBoundaryRadius_pos t ht)
              (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
              (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
              (D.shortAfterTimeAt_regular t ht hb hbw) Vpos) =
          Vneg.orbitFrameClass
              ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeBranchOrbitIndex hindex e₁
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
                (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg) +
            Vneg.orbitFrameClass
              ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeBranchOrbitIndex hindex e₂
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
                (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg) + 1 := by
      obtain ⟨e₁, e₂, hlab, F, hprov⟩ :=
        (D.chronologicalEventEmbeddedShrink t ht).exists_rebasedMergeBand
          hindex (D.chronologicalSaddleBoundaryRadius_pos t ht) hb
          (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortBeforeTimeAt_regular t ht hb hbw)
          (D.shortAfterTimeAt_regular t ht hb hbw) Vneg Vpos
          (D.bandTimeField t ht)
          (D.bandCaptureScale_sq_le_safeTime t ht)
          (D.bandCaptureScale_flowDistance_lt t ht)
          (D.bandCoverRadius_cover t ht)
          (fun x hx ht' hf d hd => D.bandExterior_tcoord_flow_after t ht hb hbw
            x hx ht' hf d hd)
          (fun p hfar => D.flowedPositiveBoundaryEnd_mem_negativeBranchOrbit
            t ht hindex hb hbw Vneg p
            (D.bandCaptureScale_sq_le_safeTime t ht)
            (D.bandCaptureScale_positive_close t ht p) hfar)
          hnegNe hposEq
      have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass_of_signed
        (D.chronologicalEventFullRadiusSmooth t ht)
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) F
        ((KW SC D t ht hindex Vneg Vpos e₁ e₂).1 F hprov)
      exact ⟨e₁, e₂, hlab,
        orbitFrameClass_splice_of_flowConjugateBandLift hdim F
          (F.toMarking.conjugateCosetBandLift_of_bandClass hdim
            (hF.trans hcircle))⟩
    obtain ⟨e₁, e₂, hlab, hsp⟩ := hsplice
    refine ⟨?_⟩
    have hsum := branchSum
      (fun branch => (D.chronologicalBeforeField t ht).orbitFrameClass
        (D.chronologicalSaddleNegativeOrbit t ht hindex branch)) hlab
    have hsp' := hsp
    rw [hframePos .negative, hframeNeg e₁, hframeNeg e₂,
      D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos
        SaddleBranch.negative,
      D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg e₁,
      D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg e₂] at hsp'
    rw [hsp', hsum]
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
    have hsplice : ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
        Vneg.orbitFrameClass
            ((D.chronologicalEventEmbeddedShrink t
                ht).saddleNegativeBranchOrbitIndex hindex .negative
              (D.chronologicalSaddleBoundaryRadius t ht)
              (D.bandCaptureScale t ht)
              (D.chronologicalSaddleBoundaryRadius_pos t ht)
              (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
              (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
              (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg) =
          Vpos.orbitFrameClass
              ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveBranchOrbitIndex hindex e₁
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
                (D.shortAfterTimeAt_regular t ht hb hbw) Vpos) +
            Vpos.orbitFrameClass
              ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveBranchOrbitIndex hindex e₂
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
                (D.shortAfterTimeAt_regular t ht hb hbw) Vpos) + 1 := by
      obtain ⟨e₁, e₂, hlab, F, hprov⟩ :=
        (D.chronologicalEventEmbeddedShrink t ht).exists_rebasedSplitBand
          hindex (D.chronologicalSaddleBoundaryRadius_pos t ht) hb
          (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
          (D.shortAfterTimeAt_regular t ht hb hbw)
          (D.shortBeforeTimeAt_regular t ht hb hbw) Vpos Vneg
          (D.bandTimeField t ht)
          (D.bandCaptureScale_sq_le_safeTime t ht)
          (D.bandCaptureScale_flowDistance_lt t ht)
          (D.bandCoverRadius_cover t ht)
          (fun x hx ht' hf d hd => D.bandExterior_tcoord_flow_before t ht hb
            hbw x hx ht' hf d hd)
          (fun p hfar => D.flowedNegativeBoundaryEnd_mem_positiveBranchOrbit
            t ht hindex hb hbw Vpos p
            (D.bandCaptureScale_sq_le_safeTime t ht)
            (D.bandCaptureScale_negative_close t ht p) hfar)
          hposNe hnegEq
      have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass_of_signed
        (D.chronologicalEventFullRadiusSmooth t ht)
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) F
        ((KW SC D t ht hindex Vneg Vpos e₁ e₂).2 F hprov)
      exact ⟨e₁, e₂, hlab,
        orbitFrameClass_splice_of_flowConjugateBandLift hdim F
          (F.toMarking.conjugateCosetBandLift_of_bandClass hdim
            (hF.trans hcircle))⟩
    obtain ⟨e₁, e₂, hlab, hsp⟩ := hsplice
    refine ⟨?_⟩
    have hsum := branchSum
      (fun branch => (D.chronologicalAfterField t ht).orbitFrameClass
        (D.chronologicalSaddlePositiveOrbit t ht hindex branch)) hlab
    have hsp' := hsp
    rw [hframeNeg .negative, hframePos e₁, hframePos e₂,
      D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg
        SaddleBranch.negative,
      D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos e₁,
      D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos e₂] at hsp'
    rw [hsp', hsum]

/-- **The whole saddle side from the orientation-free pinned band winding
loop.** -/
theorem productionMorseSaddleSupplies_of_rebasedBandCaptureSigned
    {a : ℕ} (KW : ProductionMorseSaddleRebasedBandWindingSignedInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily
    (productionMorseSaddlePairingFamily a)
    (productionMorseSaddleTopologyFrameSupplies_of_rebasedBandCaptureSigned KW)

end Submission
