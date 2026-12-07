import Submission.ProductionMorseSaddleBeforeArcCapstone

/-!
# The before-arc residual, stripped of all continuity

`ProductionMorseSaddleBeforeArcChart.SaddleBandBeforeArcsChartLocal` asks for a
*continuous family of chart parameters* reading the two before complementary
arcs of a pinned band.  That continuity is never a real obligation: the two
arcs run inside the two local branch segments, which are embedded arcs of the
event chart, and
`exists_chartMap_sign_of_saddleNegativeSpatialSegment` /
`…Positive…` already turn a *set-level* membership statement into a continuous
chart family (they invert the segment parametrization by
`exists_continuous_preimage_of_injective_range`).

So this file replaces the chart-locality residual by the purely set-theoretic

> **`SaddleBandBeforeArcsInRange`** — the two halves of each before wrap arc
> take values in the local branch segment of their own transverse label.

Nothing about angles, winding numbers, orientations, signs or distances
survives; `ChronologicalSaddleBeforeArcSegmentBand` is a statement about four
subsets of two circles.

## What the two halves are

For a band `F` the first before complementary arc is
`bandArc₁ F = (loopWrap F.ambientBefore₁Loop F.before₁Cut₁ F.before₁Cut₀).symm`,
whose points are, by `Path.trans_apply`, exactly the points

* `F.before₁Param.curve (Set.Icc.convexComb F.before₁Cut₁ 1 q)`, and
* `F.before₁Param.curve (Set.Icc.convexComb 0 F.before₁Cut₀ q)`,

and dually for `bandArc₅ F` with the `₂` data.  Those four families are what
`SaddleBandBeforeArcsInRange` constrains — it is the exact analogue, on the
before side, of the two after clauses of `RebasedMergeBandProvenance`.

## Satisfiability

For the band built by `exists_rebasedMergeBand` the two before parametrizations
are `TamedField.arcClosedOrbitParam` applied to the two transported exterior
cuts, with `before₁Cut₀ = before₂Cut₀ = 0` and `before₁Cut₁ = before₂Cut₁ =
halfI` (this is `SaddleFlowBandMarking.ofAfterArcsFreeBefore`, and the four cut
identities hold by `rfl` — see
`ProductionMorseSaddleBeforeArcPinnedCuts`).  So the second family degenerates
to the single point `F.before₁Param.curve 0 = psi₁ 0`, and the first is the
*closing half* `Set.Icc.convexComb halfI 1`, i.e. the complement in the orbit of
the transported exterior cut itself.  The residual is therefore equivalent to
the covering statement
`O₁ \ Set.range (saddleNegativeSpatialSegment e₁ ρ s) ⊆ Set.range psi₁`
together with closedness of the segment range; it is *not* refuted by the
construction, because for that band the four cut parameters are pinned and both
families are genuinely arcs of the transported orbit.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## The two halves of a before wrap arc -/

section Halves

variable {n : ℕ} {C : LevelCobordismData n}
variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **The set-level before-arc residual.**  The two halves of each before wrap
arc take values in a prescribed set. -/
def SaddleBandBeforeArcsInRange
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  (∀ q : I, F.before₁Param.curve
      (Set.Icc.convexComb F.before₁Cut₁ (1 : I) q) ∈ S₁) ∧
  (∀ q : I, F.before₁Param.curve
      (Set.Icc.convexComb (0 : I) F.before₁Cut₀ q) ∈ S₁) ∧
  (∀ q : I, F.before₂Param.curve
      (Set.Icc.convexComb F.before₂Cut₁ (1 : I) q) ∈ S₂) ∧
  (∀ q : I, F.before₂Param.curve
      (Set.Icc.convexComb (0 : I) F.before₂Cut₀ q) ∈ S₂)

end Halves

section ArcPoints

variable {n : ℕ} {C : FramedLevelCobordism n}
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

/-- Every point of the first before complementary arc lies on one of the two
halves of the first before wrap. -/
theorem bandArc₁_apply_cases
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (u : I) :
    ∃ c : I, ambientOfRegularPath (bandArc₁ F) u =
        cobSpaceTime (F.before₁Param.curve c) tbefore ∧
      ((∃ w : I, c = Set.Icc.convexComb F.before₁Cut₁ (1 : I) w) ∨
        (∃ w : I, c = Set.Icc.convexComb (0 : I) F.before₁Cut₀ w)) := by
  show ∃ c : I,
    (((Submission.loopWrap F.ambientBefore₁Loop F.before₁Cut₁ F.before₁Cut₀
        (unitInterval.symm u) :
      ↥C.toLevelCobordismData.regularPoints) :
      EuclideanSpace ℝ (Fin (n + 2)))) = _ ∧ _
  rw [Submission.loopWrap, Path.trans_apply]
  split_ifs
  · exact ⟨_, rfl, Or.inl ⟨_, rfl⟩⟩
  · exact ⟨_, rfl, Or.inr ⟨_, rfl⟩⟩

/-- Every point of the second before complementary arc lies on one of the two
halves of the second before wrap. -/
theorem bandArc₅_apply_cases
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (u : I) :
    ∃ c : I, ambientOfRegularPath (bandArc₅ F) u =
        cobSpaceTime (F.before₂Param.curve c) tbefore ∧
      ((∃ w : I, c = Set.Icc.convexComb F.before₂Cut₁ (1 : I) w) ∨
        (∃ w : I, c = Set.Icc.convexComb (0 : I) F.before₂Cut₀ w)) := by
  show ∃ c : I,
    (((Submission.loopWrap F.ambientBefore₂Loop F.before₂Cut₁ F.before₂Cut₀
        (unitInterval.symm u) :
      ↥C.toLevelCobordismData.regularPoints) :
      EuclideanSpace ℝ (Fin (n + 2)))) = _ ∧ _
  rw [Submission.loopWrap, Path.trans_apply]
  split_ifs
  · exact ⟨_, rfl, Or.inl ⟨_, rfl⟩⟩
  · exact ⟨_, rfl, Or.inr ⟨_, rfl⟩⟩

end ArcPoints

/-! ## The two chart readings -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **Merge side: chart locality of the two before arcs from the set-level
residual.** -/
theorem saddleBandBeforeArcsChartLocal_of_negativeSegments
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {e₁ e₂ : SaddleBranch} {ρ s : ℝ} (hρ : 0 < ρ) (hs0 : s ≠ 0)
    (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    {hregneg : sliceRegular C.G (tcoord center - s ^ 2)}
    {hregpos : sliceRegular C.G (tcoord center + s ^ 2)}
    {Vneg : TamedField (T.saddleNegativeSlice s hregneg)}
    {Vpos : TamedField (T.saddlePositiveSlice s hregpos)}
    {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    {R : CompactTimeTamedField C.toLevelCobordismData K}
    {O₁ O₂ : Vneg.OrbitIndex} {Ohat : Vpos.OrbitIndex}
    (F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos O₁ O₂ Ohat)
    (hseg : SaddleBandBeforeArcsInRange F
      (Set.range (T.saddleNegativeSpatialSegment e₁ ρ s hρ hs hρrad))
      (Set.range (T.saddleNegativeSpatialSegment e₂ ρ s hρ hs hρrad))) :
    SaddleBandBeforeArcsChartLocal M ρ F := by
  obtain ⟨h1a, h1b, h2a, h2b⟩ := hseg
  have hmem₁ : ∀ u : I, spacePart (ambientOfRegularPath (bandArc₁ F) u) ∈
      Set.range (T.saddleNegativeSpatialSegment e₁ ρ s hρ hs hρrad) := by
    intro u
    obtain ⟨c, hc, hcase⟩ := bandArc₁_apply_cases F u
    rw [hc, spacePart_spaceTime]
    rcases hcase with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact h1a w
    · exact h1b w
  have htime₁ : ∀ u : I,
      tcoord (ambientOfRegularPath (bandArc₁ F) u) = tcoord center - s ^ 2 := by
    intro u
    obtain ⟨c, hc, -⟩ := bandArc₁_apply_cases F u
    rw [hc, tcoord_spaceTime]
  have hmem₅ : ∀ u : I, spacePart (ambientOfRegularPath (bandArc₅ F) u) ∈
      Set.range (T.saddleNegativeSpatialSegment e₂ ρ s hρ hs hρrad) := by
    intro u
    obtain ⟨c, hc, hcase⟩ := bandArc₅_apply_cases F u
    rw [hc, spacePart_spaceTime]
    rcases hcase with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact h2a w
    · exact h2b w
  have htime₅ : ∀ u : I,
      tcoord (ambientOfRegularPath (bandArc₅ F) u) = tcoord center - s ^ 2 := by
    intro u
    obtain ⟨c, hc, -⟩ := bandArc₅_apply_cases F u
    rw [hc, tcoord_spaceTime]
  obtain ⟨eta₁, hn₁, -, hc₁⟩ :=
    T.exists_chartMap_sign_of_saddleNegativeSpatialSegment hindex e₁ hρ hs0 hs
      hρrad (ambientOfRegularPath (bandArc₁ F)) hmem₁ htime₁
  obtain ⟨eta₅, hn₅, -, hc₅⟩ :=
    T.exists_chartMap_sign_of_saddleNegativeSpatialSegment hindex e₂ hρ hs0 hs
      hρrad (ambientOfRegularPath (bandArc₅ F)) hmem₅ htime₅
  exact ⟨⟨eta₁, hn₁, hc₁⟩, ⟨eta₅, hn₅, hc₅⟩⟩

/-- **Split side: chart locality of the two before arcs from the set-level
residual.** -/
theorem saddleBandBeforeArcsChartLocal_of_positiveSegments
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    {e₁ e₂ : SaddleBranch} {ρ s : ℝ} (hρ : 0 < ρ) (hs0 : s ≠ 0)
    (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    {hregneg : sliceRegular C.G (tcoord center - s ^ 2)}
    {hregpos : sliceRegular C.G (tcoord center + s ^ 2)}
    {Vneg : TamedField (T.saddleNegativeSlice s hregneg)}
    {Vpos : TamedField (T.saddlePositiveSlice s hregpos)}
    {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    {R : CompactTimeTamedField C.toLevelCobordismData K}
    {O₁ O₂ : Vpos.OrbitIndex} {Ohat : Vneg.OrbitIndex}
    (F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg O₁ O₂ Ohat)
    (hseg : SaddleBandBeforeArcsInRange F
      (Set.range (T.saddlePositiveSpatialSegment e₁ ρ s hρ hs hρrad))
      (Set.range (T.saddlePositiveSpatialSegment e₂ ρ s hρ hs hρrad))) :
    SaddleBandBeforeArcsChartLocal M ρ F := by
  obtain ⟨h1a, h1b, h2a, h2b⟩ := hseg
  have hmem₁ : ∀ u : I, spacePart (ambientOfRegularPath (bandArc₁ F) u) ∈
      Set.range (T.saddlePositiveSpatialSegment e₁ ρ s hρ hs hρrad) := by
    intro u
    obtain ⟨c, hc, hcase⟩ := bandArc₁_apply_cases F u
    rw [hc, spacePart_spaceTime]
    rcases hcase with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact h1a w
    · exact h1b w
  have htime₁ : ∀ u : I,
      tcoord (ambientOfRegularPath (bandArc₁ F) u) = tcoord center + s ^ 2 := by
    intro u
    obtain ⟨c, hc, -⟩ := bandArc₁_apply_cases F u
    rw [hc, tcoord_spaceTime]
  have hmem₅ : ∀ u : I, spacePart (ambientOfRegularPath (bandArc₅ F) u) ∈
      Set.range (T.saddlePositiveSpatialSegment e₂ ρ s hρ hs hρrad) := by
    intro u
    obtain ⟨c, hc, hcase⟩ := bandArc₅_apply_cases F u
    rw [hc, spacePart_spaceTime]
    rcases hcase with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact h2a w
    · exact h2b w
  have htime₅ : ∀ u : I,
      tcoord (ambientOfRegularPath (bandArc₅ F) u) = tcoord center + s ^ 2 := by
    intro u
    obtain ⟨c, hc, -⟩ := bandArc₅_apply_cases F u
    rw [hc, tcoord_spaceTime]
  obtain ⟨eta₁, hn₁, -, hc₁⟩ :=
    T.exists_chartMap_sign_of_saddlePositiveSpatialSegment hindex e₁ hρ hs0 hs
      hρrad (ambientOfRegularPath (bandArc₁ F)) hmem₁ htime₁
  obtain ⟨eta₅, hn₅, -, hc₅⟩ :=
    T.exists_chartMap_sign_of_saddlePositiveSpatialSegment hindex e₂ hρ hs0 hs
      hρrad (ambientOfRegularPath (bandArc₅ F)) hmem₅ htime₅
  exact ⟨⟨eta₁, hn₁, hc₁⟩, ⟨eta₅, hn₅, hc₅⟩⟩

end StandardMorseEventAt.EmbeddedShrink

/-! ## The set-level residual -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **The set-level before-arc band residual.**

Identical to `ChronologicalSaddleBeforeArcBand` except that the last conjunct
is the purely set-theoretic `SaddleBandBeforeArcsInRange`: no chart parameters,
no continuity, no signs. -/
def ChronologicalSaddleBeforeArcSegmentBand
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
            SaddleBandBeforeArcsInRange F
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeSpatialSegment e₁
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)))
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddleNegativeSpatialSegment e₂
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)))) ∧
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
            SaddleBandBeforeArcsInRange F
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveSpatialSegment e₁
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)))
              (Set.range ((D.chronologicalEventEmbeddedShrink t
                  ht).saddlePositiveSpatialSegment e₂
                (D.chronologicalSaddleBoundaryRadius t ht)
                (D.bandCaptureScale t ht)
                (D.chronologicalSaddleBoundaryRadius_pos t ht)
                (D.shortScale_sq_lt_saddleBoundary_sq t ht
                  (D.bandCaptureScale_pos t ht)
                  (D.bandCaptureScale_lt_window t ht))
                (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht))))

end ValueSeparatedSignedMorsePackage

/-- The set-level before-arc residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleBeforeArcSegmentInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleBeforeArcSegmentBand t ht hindex

/-- **The set-level residual implies the chart-locality residual.** -/
theorem productionMorseSaddleBeforeArcBandInputs_of_segments {a : ℕ}
    (KS : ProductionMorseSaddleBeforeArcSegmentInputs a) :
    ProductionMorseSaddleBeforeArcBandInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hs0 : D.bandCaptureScale t ht ≠ 0 := ne_of_gt hb
  constructor
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hseg⟩ := (KS C D t ht hindex Vneg Vpos).1 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov,
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleBandBeforeArcsChartLocal_of_negativeSegments hindex
        (D.chronologicalSaddleBoundaryRadius_pos t ht) hs0
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) F hseg⟩
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hseg⟩ := (KS C D t ht hindex Vneg Vpos).2 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov,
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleBandBeforeArcsChartLocal_of_positiveSegments hindex
        (D.chronologicalSaddleBoundaryRadius_pos t ht) hs0
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) F hseg⟩

/-- **The whole saddle side from the set-level before-arc residual.** -/
theorem productionMorseSaddleSupplies_of_beforeArcSegments {a : ℕ}
    (KS : ProductionMorseSaddleBeforeArcSegmentInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_beforeArcBand
    (productionMorseSaddleBeforeArcBandInputs_of_segments KS)

end Submission
