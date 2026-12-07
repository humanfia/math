import Submission.ProductionMorseSaddleRebasedProvenance

/-!
# The saddle side from the pinned band winding loop

This is the repaired analogue of
`ProductionMorseSaddleBandCaptureFinal.productionMorseSaddleTopologyFrameSupplies_of_bandCapture`.

The band handed to the residual is now the *pinned* one of
`ProductionMorseSaddleRebasedBand`: its two marked subarcs are exactly the two
chart-exterior cyclic cuts of the rebased four-mark marking, its two
complementary after arcs are exactly the two local branch segments, and its
four connector base points are backward slab flows of marked chart-boundary
ends.  All of that is recorded in `RebasedMergeBandProvenance` /
`RebasedSplitBandProvenance`, and all of it is available to the residual.

Compared with `ProductionMorseSaddleBandCaptureWindingInputs` this fixes the
two defects which made that residual unsatisfiable in half the cases:

* the four cut parameters are pinned to the four sorted marks of the rebased
  parametrization, so no exterior remnant survives in a complementary arc;
* the two `hit` fields are allowed to land on the two before components in
  *either* order — the labels `e₁ ≠ e₂` are existentially quantified — so no
  hidden orientation assumption on the parametrization is made.  The splice
  equation is symmetric in the two before components, so this costs nothing.

## Satisfiability check of `ChronologicalSaddleRebasedBandWinding`

`BandChartPolar` (`ProductionMorseSaddleBandChartAssembly`) reduces
`FullChartWindingLoop M F.ambientBandCurve` to eight independent `ChartReads`
with matching polar marks, plus the closing radius and the single turn.  For a
band carrying `RebasedMergeBandProvenance` the eight arcs stand as follows;
the clause numbers refer to the conjuncts of the provenance, in order.

* `arcBand₁ = F.ambientAfterLoop.subpath F.afterCut₁ F.afterCut₂`.  Clause 4
  says every point of it lies on
  `Set.range (T.saddlePositiveSpatialSegment .positive ρ s ⋯)`, a literal
  `M.param` image of parameter norm `≤ ρ < T.radius`, and
  `exists_chartReads_of_saddlePositiveSpatialSegment` turns that into a
  reading.  **Available.**
* `arcBand₂ = loopWrap F.ambientAfterLoop F.afterCut₃ F.afterCut₀`.  Because
  `F.afterCut₃ = 1` (clause 3) its first half is the constant path at
  `F.afterParam.curve 1`, covered by clause 6, and its second half is
  `subpath 0 F.afterCut₀`, covered by clause 5 — both on the *first* local
  branch segment.  **Available.**  (This is precisely where the committed
  residual failed: with the intrinsic parametrization the wrap arc could
  contain a chart-exterior remnant `[0, m₀]`.)
* the four connectors are the slab flow lines issuing from
  `F.coreArc₁ 0`, `F.coreArc₁ 1`, `F.coreArc₂ 0`, `F.coreArc₂ 1`; clauses 7–10
  identify each of those base points as `R.base.flow E (-(s ^ 2))` for a marked
  chart-boundary end `E`, which is exactly the input of
  `ValueSeparatedSignedMorsePackage.exists_chartMap_flowLine` at the capture
  scale, through `ChronologicalSaddleEndpointLocalFiberCover`.  **Available.**
* the two *before* complementary arcs
  `loopWrap F.ambientBefore₁Loop F.before₁Cut₁ F.before₁Cut₀` and its `₂`
  analogue are the closing halves of `TamedField.arcClosedOrbitParam` applied to
  the two transported exterior cuts.  Their set-level chart locality — that the
  slab flow carries the marked after exterior arcs *onto* the before exterior
  arcs — is **open**; it is the one genuinely Morse-theoretic statement left on
  the saddle side.  The prepared pieces are
  `chronologicalSaddleBefore/AfterCovered_subset_union_orbits`,
  `saddle*Branch_localSegment_range_eq_cut`, `short*ToWindowOrbitEquiv_branch`
  and `orbitIndex_eq_of_slabFlowFamily`.
* the angle ledger `p₈.2 = p₀.2 + 2 π` is **open**; the four-quarter ledger
  `standardModelSaddleBandRealization_quarter_ledger` with `bandMark₁ … ₇` is
  the prepared tool.

So the residual is *not* refuted by its own hypotheses: six of the eight arcs
are already supplied by the provenance, and the two remaining obligations are
statements about the slab flow and the chart angle, neither of which is
contradicted by anything the record asserts.  In particular the two failure
modes (O1) and (O2) diagnosed against
`ProductionMorseSaddleBandCaptureWindingInputs` — an exterior remnant left in a
complementary arc by a shrunken marked subarc, and a complementary arc
traversing *both* exterior cuts when the parametrization's orientation puts the
marked cuts in the reversed order — are both structurally impossible here: the
four cuts are `m₁ < m₂ < m₃ < 1` in the parametrization's own increasing order,
with `m₀ = 0`.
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

/-- **The pinned band winding residual.**

For each of the two topology cases, for every pinned band at the capture scale
with its full provenance, the band boundary carries a full chart winding
loop. -/
def ChronologicalSaddleRebasedBandWinding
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
        F.ambientBandCurve)) ∧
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
        F.ambientBandCurve))

end ValueSeparatedSignedMorsePackage

/-- The pinned residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleRebasedBandWindingInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleRebasedBandWinding t ht hindex

/-- **The pinned band residual closes the saddle topology frame supply.** -/
theorem productionMorseSaddleTopologyFrameSupplies_of_rebasedBandCapture
    {a : ℕ} (KW : ProductionMorseSaddleRebasedBandWindingInputs a) :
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
      obtain ⟨W⟩ := (KW SC D t ht hindex Vneg Vpos e₁ e₂).1 F hprov
      obtain ⟨H, hregH, hHclosed⟩ :=
        exists_regularHomotopy_of_fullChartWindingLoop
          (D.chronologicalEventFullRadiusSmooth t ht)
          (D.chronologicalEventEmbeddedShrink t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) W
      have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) F H
        hregH hHclosed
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
      obtain ⟨W⟩ := (KW SC D t ht hindex Vneg Vpos e₁ e₂).2 F hprov
      obtain ⟨H, hregH, hHclosed⟩ :=
        exists_regularHomotopy_of_fullChartWindingLoop
          (D.chronologicalEventFullRadiusSmooth t ht)
          (D.chronologicalEventEmbeddedShrink t ht)
          (D.chronologicalSaddleBoundaryRadius_pos t ht)
          (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) W
      have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) F H
        hregH hHclosed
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

/-- **The whole saddle side from the pinned band winding loop alone.** -/
theorem productionMorseSaddleSupplies_of_rebasedBandCapture
    {a : ℕ} (KW : ProductionMorseSaddleRebasedBandWindingInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily
    (productionMorseSaddlePairingFamily a)
    (productionMorseSaddleTopologyFrameSupplies_of_rebasedBandCapture KW)

end Submission
