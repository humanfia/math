import Submission.ProductionMorseSaddleBeforeArcChart

/-!
# The saddle side, and the whole project, from the before-arc residual

`productionMorseSaddleSupplies_of_beforeArcBand` is the exact analogue of
`productionMorseSaddleSupplies_of_rebasedBandCaptureSigned`, with the winding
input replaced by `ProductionMorseSaddleBeforeArcBandInputs`: on each side the
band supplied by the residual is fed to `saddleBandOctagonReading_merge` /
`…_split`, which supply the six other arcs and *all twelve signs* on their own.

## What the residual asks for, and why it is satisfiable

`ChronologicalSaddleBeforeArcBand` asks, on the side the branch topology
selects, for **one** pinned saddle band — a `SaddleFlowBandMarking` with the
provenance of `ProductionMorseSaddleRebasedProvenance` and with distinct
transverse labels — whose two before complementary arcs `bandArc₁`, `bandArc₅`
are chart local at the chart-boundary radius `ρ`.

*The band itself is already constructed.*
`StandardMorseEventAt.EmbeddedShrink.exists_rebasedMergeBand` and
`exists_rebasedSplitBand` produce exactly such a band together with `e₁ ≠ e₂`
and the provenance, from hypotheses every one of which is an unconditional fact
of the chronological package at the band capture scale — precisely the list
used in `productionMorseSaddleTopologyFrameSupplies_of_rebasedBandCaptureSigned`:
`bandCaptureScale_sq_le_safeTime`, `bandCaptureScale_flowDistance_lt`,
`bandCoverRadius_cover`, `bandExterior_tcoord_flow_after` /
`…_before`, `flowedPositiveBoundaryEnd_mem_negativeBranchOrbit` /
`flowedNegativeBoundaryEnd_mem_positiveBranchOrbit` with
`bandCaptureScale_positive_close` / `…_negative_close`.  So the *only* new
content is the last conjunct.

*What the last conjunct says about that band.*  The band those theorems build
is `SaddleFlowBandMarking.ofAfterArcsFreeBefore`: its two before
parametrizations are `TamedField.arcClosedOrbitParam` applied to the two
transported exterior cuts `transportedSubarc R P …`, with cut parameters
`before₁Cut₀ = before₂Cut₀ = 0` and `before₁Cut₁ = before₂Cut₁ = 1/2`.  Hence
`bandArc₁` and `bandArc₅` are the two **closing halves** of those
parametrizations, i.e. `V.flow (psi 0) τ` for `τ` between `V.arcLift psi 1` and
`± V.fundamentalPeriod`, and the conjunct is the set-level statement

> the transported exterior cut covers all of its before component outside the
> chart:  `O₁ ∖ Set.range (saddleNegativeSpatialSegment e₁ ρ s) ⊆ Set.range psi₁`

together with the chart reading of the two endpoints `psi₁ 0`, `psi₁ 1`, which
are slab-flow images of marked chart-boundary ends and are therefore chart
points of parameter norm below `chronologicalSaddleEndpointParamRadius` by
`exists_saddleEndpointLevelParamCapture`.  (`ρ` may be replaced by any radius
below `T.radius`; the octagon takes the maximum of the two radii it is given.)

*Why the chart part of `O₁` is exactly the local segment.*
`spacePart_param_mem_own_saddleNegativeSpatialSegment`, using the side
hypothesis `hne`, says that every chart point of the before level lying on
`O₁ = saddleNegativeBranchOrbitIndex e₁` is on
`saddleNegativeSpatialSegment e₁`; and
`saddleNegativeSpatialSegment_mem_branchOrbit` gives the converse inclusion.
So `O₁` minus its chart part is a single closed arc — the complementary cyclic
cut of the two-mark marking `saddleNegativeBranchCyclicMarking`
(`saddleNegativeBranch_localSegment_range_eq_cut`) — and the conjunct is that
the transported exterior cut contains it.

*Why no `∀ F` form is used.*  The provenance alone does not pin the two before
cut parameters, so for a *general* `F` with that provenance the complementary
arc need not be the closing half at all and the statement would be false.  The
residual is therefore existential in `F`, which is both what the construction
supplies and strictly weaker than any universal form.

*What is deliberately avoided.*  The statement is set-theoretic: it mentions no
distance, so it does not depend on the opaque `bandCoverRadius`
(`ProductionMorseSaddleBandScale`), and it mentions no angle, winding number or
orientation — the five-fold sign disjunction of `SaddleBandOctagonReading` is
discharged here, in `saddleBandOctagonReading_merge` / `…_split`, from the level
identity `x ^ 2 - y ^ 2 = ∓ s ^ 2` and the junction identities alone.  Those
were the two shapes in which earlier residuals were refuted.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

theorem productionMorseSaddleTopologyFrameSupplies_of_beforeArcBand
    {a : ℕ} (KB : ProductionMorseSaddleBeforeArcBandInputs a) :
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
      obtain ⟨e₁, e₂, hlab, F, hprov, harcs⟩ :=
        (KB SC D t ht hindex Vneg Vpos).1 hnegNe hposEq
      have hread := saddleBandOctagonReading_merge
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalEventFullRadiusSmooth t ht) hindex
        (D.chronologicalSaddleBoundaryRadius_pos t ht) hb
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht hb hbw)
        (D.shortAfterTimeAt_regular t ht hb hbw) Vneg Vpos
        (D.bandTimeField t ht) hlab hnegNe F hprov
        (fun p x₀ dt hx₀ hx₀eq hdt =>
          D.exists_chartMap_connector_positive t ht hindex p x₀ dt hx₀ hx₀eq
            hdt)
        harcs.1 harcs.2
      have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass_of_signed
        (D.chronologicalEventFullRadiusSmooth t ht)
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) F
        (windingLoop_or_rev_of_saddleBandOctagonReading
          (D.chronologicalEventEmbeddedShrink t ht) hread)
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
      obtain ⟨e₁, e₂, hlab, F, hprov, harcs⟩ :=
        (KB SC D t ht hindex Vneg Vpos).2 hposNe hnegEq
      have hread := saddleBandOctagonReading_split
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalEventFullRadiusSmooth t ht) hindex
        (D.chronologicalSaddleBoundaryRadius_pos t ht) hb
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht hb hbw)
        (D.shortAfterTimeAt_regular t ht hb hbw) Vneg Vpos
        (D.bandTimeField t ht) hlab hposNe F hprov
        (fun p x₀ dt hx₀ hx₀eq hdt =>
          D.exists_chartMap_connector_negative t ht hindex p x₀ dt hx₀ hx₀eq
            hdt)
        harcs.1 harcs.2
      have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass_of_signed
        (D.chronologicalEventFullRadiusSmooth t ht)
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) F
        (windingLoop_or_rev_of_saddleBandOctagonReading
          (D.chronologicalEventEmbeddedShrink t ht) hread)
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

/-- **The whole saddle side from chart locality of the two before arcs.** -/
theorem productionMorseSaddleSupplies_of_beforeArcBand
    {a : ℕ} (KB : ProductionMorseSaddleBeforeArcBandInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily
    (productionMorseSaddlePairingFamily a)
    (productionMorseSaddleTopologyFrameSupplies_of_beforeArcBand KB)

end Submission
