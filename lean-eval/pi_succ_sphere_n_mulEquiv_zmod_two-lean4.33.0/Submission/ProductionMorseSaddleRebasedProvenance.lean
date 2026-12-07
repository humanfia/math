import Submission.ProductionMorseSaddleRebasedBand
import Submission.ProductionMorseSaddleRebasedSplitBand

/-!
# The provenance of a pinned saddle band

The two theorems of `ProductionMorseSaddleRebasedBand` and
`ProductionMorseSaddleRebasedSplitBand` produce a `SaddleFlowBandMarking`
together with a long conjunction recording

* the two slab flow times,
* that the fourth cut is the identified endpoint `1`,
* that the two *complementary* after arcs of the band lie on the two local
  branch segments — the hypothesis
  `exists_chartReads_of_saddle*SpatialSegment` consumes verbatim,
* that the four connector base points are backward slab flows of marked
  chart-boundary ends — the hypothesis `exists_chartMap_flowLine` consumes.

This file names that conjunction, so that the remaining winding residual can be
stated in one line.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **Provenance of a pinned merge-side band.** -/
def RebasedMergeBandProvenance
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    {e₁ e₂ : SaddleBranch}
    (F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
      (T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregneg Vneg)
      (T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregneg Vneg)
      (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos)) : Prop :=
  F.dbefore = -(s ^ 2) ∧ F.dafter = s ^ 2 ∧ F.afterCut₃ = 1 ∧
    (∀ q : I, F.afterParam.curve
        (Set.Icc.convexComb F.afterCut₁ F.afterCut₂ q) ∈
      Set.range (T.saddlePositiveSpatialSegment .positive ρ s hρ hs hρrad)) ∧
    (∀ q : I, F.afterParam.curve
        (Set.Icc.convexComb (0 : I) F.afterCut₀ q) ∈
      Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad)) ∧
    F.afterParam.curve 1 ∈
      Set.range (T.saddlePositiveSpatialSegment .negative ρ s hρ hs hρrad) ∧
    (∃ p : SaddleBranch × SaddleBranch, F.coreArc₁ 0 =
      R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s) (-(s ^ 2))) ∧
    (∃ p : SaddleBranch × SaddleBranch, F.coreArc₁ 1 =
      R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s) (-(s ^ 2))) ∧
    (∃ p : SaddleBranch × SaddleBranch, F.coreArc₂ 0 =
      R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s) (-(s ^ 2))) ∧
    (∃ p : SaddleBranch × SaddleBranch, F.coreArc₂ 1 =
      R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s) (-(s ^ 2)))

/-- **Provenance of a pinned split-side band.** -/
def RebasedSplitBandProvenance
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    {e₁ e₂ : SaddleBranch}
    (F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
      (T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad hregpos Vpos)
      (T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad hregpos Vpos)
      (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg)) : Prop :=
  F.dbefore = s ^ 2 ∧ F.dafter = -(s ^ 2) ∧ F.afterCut₃ = 1 ∧
    (∀ q : I, F.afterParam.curve
        (Set.Icc.convexComb F.afterCut₁ F.afterCut₂ q) ∈
      Set.range (T.saddleNegativeSpatialSegment .positive ρ s hρ hs hρrad)) ∧
    (∀ q : I, F.afterParam.curve
        (Set.Icc.convexComb (0 : I) F.afterCut₀ q) ∈
      Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad)) ∧
    F.afterParam.curve 1 ∈
      Set.range (T.saddleNegativeSpatialSegment .negative ρ s hρ hs hρrad) ∧
    (∃ p : SaddleBranch × SaddleBranch, F.coreArc₁ 0 =
      R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s) (-(-(s ^ 2)))) ∧
    (∃ p : SaddleBranch × SaddleBranch, F.coreArc₁ 1 =
      R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s) (-(-(s ^ 2)))) ∧
    (∃ p : SaddleBranch × SaddleBranch, F.coreArc₂ 0 =
      R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s) (-(-(s ^ 2)))) ∧
    (∃ p : SaddleBranch × SaddleBranch, F.coreArc₂ 1 =
      R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s) (-(-(s ^ 2))))

/-- Repackaging of `exists_rebasedMergeBandMarking`. -/
theorem exists_rebasedMergeBand
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hb : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    (hsafe : s ^ 2 ≤ R.safeTime)
    (hflowlt : ((R.base.bound : ℝ)) * s ^ 2 < eps / 2)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    (hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
      tcoord x = tcoord center + s ^ 2 → eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d)
    (hcap : ∀ p : SaddleBranch × SaddleBranch,
      eps / 2 + ((R.base.bound : ℝ)) * s ^ 2 ≤
        dist (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s) center →
      spacePart (R.base.flow (M.saddlePositiveBoundaryEnd p.1 p.2 ρ s)
          (-(s ^ 2) - s ^ 2)) ∈
        ((T.saddleNegativeBranchOrbitIndex hindex p.2 ρ s hρ hs hρrad
          hregneg Vneg : Vneg.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hne : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg ≠
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg)
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos) :
    ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
      ∃ F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
          (T.saddleNegativeBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddleNegativeBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad
            hregneg Vneg)
          (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregpos Vpos),
        T.RebasedMergeBandProvenance hindex hρ hs hρrad hregneg hregpos
          Vneg Vpos R F := by
  obtain ⟨e₁, e₂, hlab, F, h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11⟩ :=
    T.exists_rebasedMergeBandMarking hindex hρ hb hs hρrad hregneg hregpos
      Vneg Vpos R hsafe hflowlt hcover hunit hcap hne heq
  exact ⟨e₁, e₂, hlab, F, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11⟩

/-- Repackaging of `exists_rebasedSplitBandMarking`. -/
theorem exists_rebasedSplitBand
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hb : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    (hsafe : s ^ 2 ≤ R.safeTime)
    (hflowlt : ((R.base.bound : ℝ)) * s ^ 2 < eps / 2)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    (hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
      tcoord x = tcoord center - s ^ 2 → eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d)
    (hcap : ∀ p : SaddleBranch × SaddleBranch,
      eps / 2 + ((R.base.bound : ℝ)) * s ^ 2 ≤
        dist (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s) center →
      spacePart (R.base.flow (M.saddleNegativeBoundaryEnd p.2 p.1 ρ s)
          (s ^ 2 - -(s ^ 2))) ∈
        ((T.saddlePositiveBranchOrbitIndex hindex p.1 ρ s hρ hs hρrad
          hregpos Vpos : Vpos.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hne : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos ≠
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos)
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg) :
    ∃ e₁ e₂ : SaddleBranch, e₁ ≠ e₂ ∧
      ∃ F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
          (T.saddlePositiveBranchOrbitIndex hindex e₁ ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddlePositiveBranchOrbitIndex hindex e₂ ρ s hρ hs hρrad
            hregpos Vpos)
          (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
            hregneg Vneg),
        T.RebasedSplitBandProvenance hindex hρ hs hρrad hregneg hregpos
          Vneg Vpos R F := by
  obtain ⟨e₁, e₂, hlab, F, h1, h2, h3, -, h5, h6, h7, h8, h9, h10, h11⟩ :=
    T.exists_rebasedSplitBandMarking hindex hρ hb hs hρrad hregpos hregneg
      Vpos Vneg R hsafe hflowlt hcover hunit hcap hne heq
  exact ⟨e₁, e₂, hlab, F, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11⟩

end StandardMorseEventAt.EmbeddedShrink

end Submission
