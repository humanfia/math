import Submission.ProductionMorseSaddleOctagonTwoRadius

/-!
# The before-arc band residual with the arcs read at a larger chart radius

`ProductionMorseSaddleBeforeArcChart` asks for the chart locality of the two
before complementary arcs at the marking radius
`chronologicalSaddleBoundaryRadius`.  That is strictly more than the
construction can deliver: the two arcs end at the backward slab flow images of
the four chart-boundary ends of parameter norm exactly
`chronologicalSaddleBoundaryRadius`, and the only bound available for the
parameter norm of such an image is
`exists_saddleEndpointLevelParamCapture`, i.e. **strictly below
`chronologicalSaddleEndpointParamRadius`, which is strictly above the marking
radius**.  A flow which displaces a chart-boundary end outwards therefore
refutes the boundary-radius form of the residual while leaving every other
conjunct intact.

This file restates the residual with the two before arcs read at
`chronologicalSaddleEndpointParamRadius` and reproves the capstone, using the
two-radius octagon of `ProductionMorseSaddleOctagonTwoRadius`.  Nothing else
changes: the marking, the orbit indices, the provenance and the four connectors
all stay at `chronologicalSaddleBoundaryRadius`.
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

def ChronologicalSaddleBeforeArcBandTwoRadius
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
              (D.chronologicalSaddleEndpointParamRadius t ht) F) ∧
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
              (D.chronologicalSaddleEndpointParamRadius t ht) F)

end ValueSeparatedSignedMorsePackage

/-- The two-radius before-arc band residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleBeforeArcBandTwoRadiusInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleBeforeArcBandTwoRadius t ht hindex

theorem productionMorseSaddleTopologyFrameSupplies_of_beforeArcBandTwoRadius
    {a : ℕ} (KB : ProductionMorseSaddleBeforeArcBandTwoRadiusInputs a) :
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
      have hread := saddleBandOctagonReading_merge_twoRadius
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalEventFullRadiusSmooth t ht) hindex
        (D.chronologicalSaddleBoundaryRadius_pos t ht) hb
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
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
      have hread := saddleBandOctagonReading_split_twoRadius
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalEventFullRadiusSmooth t ht) hindex
        (D.chronologicalSaddleBoundaryRadius_pos t ht) hb
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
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
theorem productionMorseSaddleSupplies_of_beforeArcBandTwoRadius
    {a : ℕ} (KB : ProductionMorseSaddleBeforeArcBandTwoRadiusInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily
    (productionMorseSaddlePairingFamily a)
    (productionMorseSaddleTopologyFrameSupplies_of_beforeArcBandTwoRadius KB)

end Submission
