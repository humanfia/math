import Submission.ProductionMorseSaddleOuterEndpointTransport
import Submission.ProductionMorseSaddleBeforeArcSeedMarkResidual
import Submission.ProductionMorseSaddleBeforeArcSatisfiability

/-!
# Closing the saddle side: the before-arc seed marks

`ProductionMorseSaddleBandCaptureScale` now chooses the band scale small enough
for the **outer** margins of `ProductionMorseSaddleOuterEndpointCover` as well,
so `ChronologicalSaddleOuterEndpointSmallness` is a theorem and the two slab
transports of `ProductionMorseSaddleOuterEndpointTransport` are unconditional:

> the slab transport of a marked chart-boundary end at the outer radius
> `chronologicalSaddleEndpointParamRadius` lies on a branch component of the
> opposite regular slice and on **neither** of that slice's two local branch
> segments.

This file turns that into the seed marks.

The remaining point is a *cover*: the after component of a rebased band is
traversed by `F.afterParam` and cut by the four parameters
`0 ≤ F.afterCut₀, F.afterCut₁, F.afterCut₂, F.afterCut₃ = 1`, so **every**
parameter of the interval lies on one of the four segments

```
[0, afterCut₀], [afterCut₀, afterCut₁], [afterCut₁, afterCut₂], [afterCut₂, 1]
```

— and this holds for *any* four parameters, in any order
(`exists_convexComb_eq_four`).  `Rebased*BandProvenance` says the first and the
third of the four arcs lie inside the two local branch segments, and the
`coreArc*_after` fields of the band say the second and the fourth are the two
transported exterior cuts.  Since the transport misses both local segments, it
is on one of the two transported cuts; flowing back by `dbefore - dafter`
identifies it with a point of `halfArc F.before₁Param` or of
`halfArc F.before₂Param`, i.e. with a point of the before component `O₁` or of
`O₂`.  The label of the end decides which, because `O₁ ≠ O₂`.

That is `ChronologicalSaddleBeforeArcSeedMarkBandTwoRadius`, hence
`ProductionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs`, hence — by
`productionMorseSaddleSupplies_of_beforeArcSeedMarks` —
`ProductionMorseSaddleSupplies` with no hypotheses at all.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## Four consecutive segments always cover the unit interval -/

/-- A point between the two ends of a segment is a convex combination of
them, in either order. -/
theorem exists_convexComb_eq_of_between {x y u : I}
    (h : (x ≤ u ∧ u ≤ y) ∨ (y ≤ u ∧ u ≤ x)) :
    ∃ q : I, Set.Icc.convexComb x y q = u := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, (Set.Icc.eq_convexComb h1 h2).symm⟩
  · obtain ⟨q, hq⟩ : ∃ q : I, Set.Icc.convexComb y x q = u :=
      ⟨_, (Set.Icc.eq_convexComb h1 h2).symm⟩
    exact ⟨unitInterval.symm q, by rw [Set.Icc.convexComb_symm]; exact hq⟩

/-- **The four segments cut out by three arbitrary interior parameters cover
the whole interval.**  No ordering of `a`, `b`, `c` is needed. -/
theorem exists_convexComb_eq_four (a b c u : I) :
    (∃ q : I, Set.Icc.convexComb (0 : I) a q = u) ∨
      (∃ q : I, Set.Icc.convexComb a b q = u) ∨
      (∃ q : I, Set.Icc.convexComb b c q = u) ∨
      (∃ q : I, Set.Icc.convexComb c (1 : I) q = u) := by
  rcases le_total u a with hua | hau
  · exact Or.inl (exists_convexComb_eq_of_between
      (Or.inl ⟨unitInterval.nonneg', hua⟩))
  rcases le_total c u with hcu | huc
  · exact Or.inr (Or.inr (Or.inr (exists_convexComb_eq_of_between
      (Or.inl ⟨hcu, unitInterval.le_one'⟩))))
  rcases le_total u b with hub | hbu
  · exact Or.inr (Or.inl (exists_convexComb_eq_of_between (Or.inl ⟨hau, hub⟩)))
  · exact Or.inr (Or.inr (Or.inl (exists_convexComb_eq_of_between
      (Or.inl ⟨hbu, huc⟩))))

/-! ## Flowing an after-arc point of a band back to its before arc -/

namespace SaddleFlowBandMarking

variable {n : ℕ} {C : LevelCobordismData n}
variable {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- Flowing across the slab and back is the identity. -/
theorem flow_back
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (x : EuclideanSpace ℝ (Fin (n + 2))) :
    R.base.flow (R.base.flow x (F.dafter - F.dbefore))
        (F.dbefore - F.dafter) = x := by
  rw [congrFun (R.base.flow_shift x (F.dafter - F.dbefore))
    (F.dbefore - F.dafter)]
  have hz : F.dafter - F.dbefore + (F.dbefore - F.dafter) = 0 := by ring
  rw [hz, R.base.flow_zero]

/-- **A point whose slab transport is on the first after exterior cut sits on
the first before arc.** -/
theorem spacePart_eq_halfArc_before₁
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (hp0 : F.before₁Cut₀ = 0) (hp1 : F.before₁Cut₁ = halfI)
    {x : EuclideanSpace ℝ (Fin (n + 2))} {q : I}
    (htc : tcoord (R.base.flow x (F.dafter - F.dbefore)) = tafter)
    (hsp : spacePart (R.base.flow x (F.dafter - F.dbefore)) =
      F.afterParam.curve (Set.Icc.convexComb F.afterCut₀ F.afterCut₁ q)) :
    spacePart x = halfArc F.before₁Param q := by
  have h2 : R.base.flow x (F.dafter - F.dbefore) =
      cobSpaceTime (spacePart (R.base.flow x (F.dafter - F.dbefore)))
        (tcoord (R.base.flow x (F.dafter - F.dbefore))) :=
    (spaceTime_spacePart _).symm
  rw [hsp, htc] at h2
  have hy : R.base.flow x (F.dafter - F.dbefore) =
      R.base.flow (F.coreArc₁ q) F.dafter := by
    rw [h2, F.coreArc₁_after q]
  have hx : x = R.base.flow (F.coreArc₁ q) F.dbefore := by
    rw [← F.flow_back x, hy,
      congrFun (R.base.flow_shift (F.coreArc₁ q) F.dafter)
        (F.dbefore - F.dafter)]
    congr 1
    ring
  rw [hx, F.coreArc₁_before q, spacePart_spaceTime, hp0, hp1]
  rfl

/-- **A point whose slab transport is on the second after exterior cut sits on
the second before arc.** -/
theorem spacePart_eq_halfArc_before₂
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (hp0 : F.before₂Cut₀ = 0) (hp1 : F.before₂Cut₁ = halfI)
    {x : EuclideanSpace ℝ (Fin (n + 2))} {q : I}
    (htc : tcoord (R.base.flow x (F.dafter - F.dbefore)) = tafter)
    (hsp : spacePart (R.base.flow x (F.dafter - F.dbefore)) =
      F.afterParam.curve (Set.Icc.convexComb F.afterCut₂ F.afterCut₃ q)) :
    spacePart x = halfArc F.before₂Param q := by
  have h2 : R.base.flow x (F.dafter - F.dbefore) =
      cobSpaceTime (spacePart (R.base.flow x (F.dafter - F.dbefore)))
        (tcoord (R.base.flow x (F.dafter - F.dbefore))) :=
    (spaceTime_spacePart _).symm
  rw [hsp, htc] at h2
  have hy : R.base.flow x (F.dafter - F.dbefore) =
      R.base.flow (F.coreArc₂ q) F.dafter := by
    rw [h2, F.coreArc₂_after q]
  have hx : x = R.base.flow (F.coreArc₂ q) F.dbefore := by
    rw [← F.flow_back x, hy,
      congrFun (R.base.flow_shift (F.coreArc₂ q) F.dafter)
        (F.dbefore - F.dafter)]
    congr 1
    ring
  rw [hx, F.coreArc₂_before q, spacePart_spaceTime, hp0, hp1]
  rfl

end SaddleFlowBandMarking

/-! ## The transported outer end is on one of the two before arcs -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **The merge-side dichotomy.**  A point of the before slice whose slab
transport lands on the common after component and off both local branch
segments there is on one of the two before arcs of the band. -/
theorem mem_beforeArcs_of_transport_merge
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
        hregpos Vpos))
    (hprov : T.RebasedMergeBandProvenance hindex hρ hs hρrad hregneg hregpos
      Vneg Vpos R F)
    (hpin : SaddleBandBeforeCutsPinned F)
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos =
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregpos Vpos)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (htc : tcoord (R.base.flow x (s ^ 2 - -(s ^ 2))) = tcoord center + s ^ 2)
    (hmem : ∃ b' : SaddleBranch,
      spacePart (R.base.flow x (s ^ 2 - -(s ^ 2))) ∈
        ((T.saddlePositiveBranchOrbitIndex hindex b' ρ s hρ hs hρrad hregpos
          Vpos : Vpos.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hnotseg : ∀ b'' : SaddleBranch,
      spacePart (R.base.flow x (s ^ 2 - -(s ^ 2))) ∉
        Set.range (T.saddlePositiveSpatialSegment b'' ρ s hρ hs hρrad)) :
    (∃ q : I, spacePart x = halfArc F.before₁Param q) ∨
      (∃ q : I, spacePart x = halfArc F.before₂Param q) := by
  obtain ⟨hdb, hda, hcut3, hseg2, hseg0, -, -, -, -, -⟩ := hprov
  have hdd : F.dafter - F.dbefore = s ^ 2 - -(s ^ 2) := by rw [hdb, hda]
  obtain ⟨b', hb'⟩ := hmem
  have hOhat : spacePart (R.base.flow x (s ^ 2 - -(s ^ 2))) ∈
      ((T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    cases b' with
    | positive => rw [heq]; exact hb'
    | negative => exact hb'
  have h1 : ((T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregpos Vpos : Vpos.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      Vpos.orbit (Vpos.orbitPoint
        (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos)) :=
    Vpos.orbitPoint_orbit _
  have h2 : Vpos.orbit (Vpos.orbitPoint
        (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos)) =
      Vpos.orbit F.afterParam.p :=
    Vpos.orbit_eq_of_mem F.afterParam_orbit
  rw [h1, h2] at hOhat
  obtain ⟨u, hu⟩ := F.afterParam.exists_curve_eq_of_mem_orbit hOhat
  rcases exists_convexComb_eq_four F.afterCut₀ F.afterCut₁ F.afterCut₂ u with
    ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
  · refine absurd ?_ (hnotseg .negative)
    rw [← hu, ← hq]
    exact hseg0 q
  · refine Or.inl ⟨q, F.spacePart_eq_halfArc_before₁ hpin.1 hpin.2.1 ?_ ?_⟩
    · rw [hdd]; exact htc
    · rw [hdd, hq]; exact hu.symm
  · refine absurd ?_ (hnotseg .positive)
    rw [← hu, ← hq]
    exact hseg2 q
  · refine Or.inr ⟨q, F.spacePart_eq_halfArc_before₂ hpin.2.2.1 hpin.2.2.2 ?_ ?_⟩
    · rw [hdd]; exact htc
    · rw [hdd, hcut3, hq]; exact hu.symm

/-- **The split-side dichotomy.** -/
theorem mem_beforeArcs_of_transport_split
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
        hregneg Vneg))
    (hprov : T.RebasedSplitBandProvenance hindex hρ hs hρrad hregneg hregpos
      Vneg Vpos R F)
    (hpin : SaddleBandBeforeCutsPinned F)
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg =
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hregneg Vneg)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (htc : tcoord (R.base.flow x (-(s ^ 2) - s ^ 2)) = tcoord center - s ^ 2)
    (hmem : ∃ b' : SaddleBranch,
      spacePart (R.base.flow x (-(s ^ 2) - s ^ 2)) ∈
        ((T.saddleNegativeBranchOrbitIndex hindex b' ρ s hρ hs hρrad hregneg
          Vneg : Vneg.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hnotseg : ∀ b'' : SaddleBranch,
      spacePart (R.base.flow x (-(s ^ 2) - s ^ 2)) ∉
        Set.range (T.saddleNegativeSpatialSegment b'' ρ s hρ hs hρrad)) :
    (∃ q : I, spacePart x = halfArc F.before₁Param q) ∨
      (∃ q : I, spacePart x = halfArc F.before₂Param q) := by
  obtain ⟨hdb, hda, hcut3, hseg2, hseg0, -, -, -, -, -⟩ := hprov
  have hdd : F.dafter - F.dbefore = -(s ^ 2) - s ^ 2 := by rw [hdb, hda]
  obtain ⟨b', hb'⟩ := hmem
  have hOhat : spacePart (R.base.flow x (-(s ^ 2) - s ^ 2)) ∈
      ((T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    cases b' with
    | positive => rw [heq]; exact hb'
    | negative => exact hb'
  have h1 : ((T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hregneg Vneg : Vneg.OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      Vneg.orbit (Vneg.orbitPoint
        (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg)) :=
    Vneg.orbitPoint_orbit _
  have h2 : Vneg.orbit (Vneg.orbitPoint
        (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg)) =
      Vneg.orbit F.afterParam.p :=
    Vneg.orbit_eq_of_mem F.afterParam_orbit
  rw [h1, h2] at hOhat
  obtain ⟨u, hu⟩ := F.afterParam.exists_curve_eq_of_mem_orbit hOhat
  rcases exists_convexComb_eq_four F.afterCut₀ F.afterCut₁ F.afterCut₂ u with
    ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
  · refine absurd ?_ (hnotseg .negative)
    rw [← hu, ← hq]
    exact hseg0 q
  · refine Or.inl ⟨q, F.spacePart_eq_halfArc_before₁ hpin.1 hpin.2.1 ?_ ?_⟩
    · rw [hdd]; exact htc
    · rw [hdd, hq]; exact hu.symm
  · refine absurd ?_ (hnotseg .positive)
    rw [← hu, ← hq]
    exact hseg2 q
  · refine Or.inr ⟨q, F.spacePart_eq_halfArc_before₂ hpin.2.2.1 hpin.2.2.2 ?_ ?_⟩
    · rw [hdd]; exact htc
    · rw [hdd, hcut3, hq]; exact hu.symm

end StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **The outer endpoint smallness residual, discharged.**  The two extra
conjuncts of `exists_bandCaptureScale` say exactly this. -/
theorem chronologicalSaddleOuterEndpointSmallness
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.ChronologicalSaddleOuterEndpointSmallness t ht :=
  fun p => ⟨D.bandCaptureScale_outerPositive_close t ht p,
    D.bandCaptureScale_outerNegative_close t ht p⟩

/-- The ambient time of the slab transport of a lower outer boundary end. -/
theorem tcoord_flowedOuterNegativeBoundaryEnd
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (b e : SaddleBranch) :
    tcoord ((D.bandTimeField t ht).base.flow
        ((D.position.eventModel t ht).saddleNegativeBoundaryEnd b e
          (D.chronologicalSaddleEndpointParamRadius t ht)
          (D.bandCaptureScale t ht))
        (D.bandCaptureScale t ht ^ 2 - -(D.bandCaptureScale t ht ^ 2))) =
      tcoord (D.position.eventCenter t ht) + D.bandCaptureScale t ht ^ 2 := by
  obtain ⟨u, hu, -, hup, hquad⟩ :=
    D.exists_flowedOuterNegativeBoundaryEnd_chartParam t ht hindex
      (D.chronologicalSaddleOuterEndpointSmallness t ht) b e
  have huM : ‖u‖ < (D.position.eventModel t ht).radius :=
    (hu.trans (D.chronologicalSaddleOuterParamRadius_lt_embedded t ht)).trans_le
      (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hq := (D.position.eventModel t ht).time_model u huM
  rw [hindex, hquad] at hq
  rw [← hup]
  exact hq

/-- The ambient time of the slab transport of an upper outer boundary end. -/
theorem tcoord_flowedOuterPositiveBoundaryEnd
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (b e : SaddleBranch) :
    tcoord ((D.bandTimeField t ht).base.flow
        ((D.position.eventModel t ht).saddlePositiveBoundaryEnd b e
          (D.chronologicalSaddleEndpointParamRadius t ht)
          (D.bandCaptureScale t ht))
        (-(D.bandCaptureScale t ht ^ 2) - D.bandCaptureScale t ht ^ 2)) =
      tcoord (D.position.eventCenter t ht) - D.bandCaptureScale t ht ^ 2 := by
  obtain ⟨u, hu, -, hup, hquad⟩ :=
    D.exists_flowedOuterPositiveBoundaryEnd_chartParam t ht hindex
      (D.chronologicalSaddleOuterEndpointSmallness t ht) b e
  have huM : ‖u‖ < (D.position.eventModel t ht).radius :=
    (hu.trans (D.chronologicalSaddleOuterParamRadius_lt_embedded t ht)).trans_le
      (D.chronologicalEventEmbeddedShrink t ht).radius_le
  have hq := (D.position.eventModel t ht).time_model u huM
  rw [hindex, hquad] at hq
  rw [← hup]
  linarith [hq]

/-! ## The seed marks -/

/-- **The seed-mark residual, discharged.** -/
theorem chronologicalSaddleBeforeArcSeedMarkBandTwoRadius
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :
    D.ChronologicalSaddleBeforeArcSeedMarkBandTwoRadius t ht hindex := by
  intro Vneg Vpos
  have hb : 0 < D.bandCaptureScale t ht := D.bandCaptureScale_pos t ht
  have hbw : D.bandCaptureScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandCaptureScale_lt_window t ht
  have hs0 : D.bandCaptureScale t ht ≠ 0 := ne_of_gt hb
  have hρ : 0 < D.chronologicalSaddleBoundaryRadius t ht :=
    D.chronologicalSaddleBoundaryRadius_pos t ht
  have hs : D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleBoundaryRadius t ht ^ 2 :=
    D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw
  have hρrad : D.chronologicalSaddleBoundaryRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius :=
    D.chronologicalSaddleBoundaryRadius_lt_embedded t ht
  have hρ' : 0 < D.chronologicalSaddleEndpointParamRadius t ht :=
    D.chronologicalSaddleEndpointParamRadius_pos t ht
  have hs' : D.bandCaptureScale t ht ^ 2 <
      D.chronologicalSaddleEndpointParamRadius t ht ^ 2 :=
    D.shortScale_sq_lt_endpointParam_sq t ht hb hbw
  have hρ'rad : D.chronologicalSaddleEndpointParamRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius :=
    D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht
  have hle : D.chronologicalSaddleBoundaryRadius t ht ≤
      D.chronologicalSaddleEndpointParamRadius t ht :=
    (D.chronologicalSaddleBoundaryRadius_lt_endpointParamRadius t ht).le
  have hsmall := D.chronologicalSaddleOuterEndpointSmallness t ht
  constructor
  · intro hnegNe hposEq
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin⟩ :=
      (D.chronologicalSaddleBeforeArcBandPart t ht hindex Vneg Vpos).1
        hnegNe hposEq
    -- the two before components are distinct
    have hne12 : (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex e₁
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          hρ hs hρrad (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg ≠
        (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex e₂
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          hρ hs hρrad (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg := by
      cases e₁ <;> cases e₂
      · exact absurd rfl hlab
      · exact Ne.symm hnegNe
      · exact hnegNe
      · exact absurd rfl hlab
    -- each outer end sits on one of the two before arcs
    have key : ∀ b : SaddleBranch,
        (∃ q : I, spacePart ((D.position.eventModel t ht).saddleNegativeBoundaryEnd
            b .negative (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht)) = halfArc F.before₁Param q) ∨
        (∃ q : I, spacePart ((D.position.eventModel t ht).saddleNegativeBoundaryEnd
            b .negative (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht)) = halfArc F.before₂Param q) := by
      intro b
      obtain ⟨hmem, hnotseg⟩ :=
        D.flowedOuterNegativeBoundaryEnd_transport t ht hindex hsmall b
          .negative Vpos
      exact (D.chronologicalEventEmbeddedShrink t
          ht).mem_beforeArcs_of_transport_merge hindex hρ hs hρrad
        (D.shortBeforeTimeAt_regular t ht hb hbw)
        (D.shortAfterTimeAt_regular t ht hb hbw) Vneg Vpos
        (D.bandTimeField t ht) F hprov hpin hposEq
        (D.tcoord_flowedOuterNegativeBoundaryEnd t ht hindex b .negative)
        hmem hnotseg
    -- each outer end sits on its own before component
    have hOb : ∀ b : SaddleBranch,
        spacePart ((D.position.eventModel t ht).saddleNegativeBoundaryEnd
            b .negative (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht)) ∈
          (((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex b
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg : Vneg.OrbitIndex) :
            Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      intro b
      have hidx := (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex_radius_le hindex b hs0 hρ hs hρrad
        hρ' hs' hρ'rad hle (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
      rw [hidx]
      exact Vneg.mem_orbit_self _
    -- the before arcs sit on their components
    have harc : ∀ (b : SaddleBranch)
        (P : SimpleClosedOrbitParam
          ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
            (D.bandCaptureScale t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw)) Vneg),
        Vneg.orbitPoint ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex b
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg) ∈
          Vneg.orbit P.p →
        ∀ q : I, halfArc P q ∈
          (((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex b
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg : Vneg.OrbitIndex) :
            Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      intro b P hP q
      rw [Vneg.orbitPoint_orbit _, Vneg.orbit_eq_of_mem hP]
      exact P.curve_mem_orbit _
    have hcontra : ∀ (b₁ b₂ : SaddleBranch)
        (P : SimpleClosedOrbitParam
          ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
            (D.bandCaptureScale t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw)) Vneg) (q : I),
        spacePart ((D.position.eventModel t ht).saddleNegativeBoundaryEnd
            b₁ .negative (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht)) = halfArc P q →
        Vneg.orbitPoint ((D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex b₂
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg) ∈
          Vneg.orbit P.p →
        (D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex b₁
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg =
          (D.chronologicalEventEmbeddedShrink t
            ht).saddleNegativeBranchOrbitIndex hindex b₂
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg := by
      intro b₁ b₂ P q hq hP
      have hm1 := hOb b₁
      have hm2 := harc b₂ P hP q
      rw [← hq] at hm2
      refine Subtype.ext ?_
      rw [Vneg.orbitPoint_orbit _, Vneg.orbitPoint_orbit _] at *
      rw [← Vneg.orbit_eq_of_mem hm1, ← Vneg.orbit_eq_of_mem hm2]
    refine ⟨e₁, e₂, hlab, F, hprov, hpin, ?_, ?_⟩
    · rcases key e₁ with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q, hq.symm⟩
      · exact absurd (hcontra e₁ e₂ F.before₂Param q hq F.before₂Param_orbit)
          hne12
    · rcases key e₂ with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact absurd
          (hcontra e₂ e₁ F.before₁Param q hq F.before₁Param_orbit).symm hne12
      · exact ⟨q, hq.symm⟩
  · intro hposNe hnegEq
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin⟩ :=
      (D.chronologicalSaddleBeforeArcBandPart t ht hindex Vneg Vpos).2
        hposNe hnegEq
    have hne12 : (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex e₁
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          hρ hs hρrad (D.shortAfterTimeAt_regular t ht hb hbw) Vpos ≠
        (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex e₂
          (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht)
          hρ hs hρrad (D.shortAfterTimeAt_regular t ht hb hbw) Vpos := by
      cases e₁ <;> cases e₂
      · exact absurd rfl hlab
      · exact Ne.symm hposNe
      · exact hposNe
      · exact absurd rfl hlab
    have key : ∀ b : SaddleBranch,
        (∃ q : I, spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd
            b .negative (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht)) = halfArc F.before₁Param q) ∨
        (∃ q : I, spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd
            b .negative (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht)) = halfArc F.before₂Param q) := by
      intro b
      obtain ⟨hmem, hnotseg⟩ :=
        D.flowedOuterPositiveBoundaryEnd_transport t ht hindex hsmall b
          .negative Vneg
      exact (D.chronologicalEventEmbeddedShrink t
          ht).mem_beforeArcs_of_transport_split hindex hρ hs hρrad
        (D.shortBeforeTimeAt_regular t ht hb hbw)
        (D.shortAfterTimeAt_regular t ht hb hbw) Vneg Vpos
        (D.bandTimeField t ht) F hprov hpin hnegEq
        (D.tcoord_flowedOuterPositiveBoundaryEnd t ht hindex b .negative)
        hmem hnotseg
    have hOb : ∀ b : SaddleBranch,
        spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd
            b .negative (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht)) ∈
          (((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex b
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos : Vpos.OrbitIndex) :
            Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      intro b
      have hidx := (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex_radius_le hindex b hs0 hρ hs hρrad
        hρ' hs' hρ'rad hle (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
      rw [hidx]
      exact Vpos.mem_orbit_self _
    have harc : ∀ (b : SaddleBranch)
        (P : SimpleClosedOrbitParam
          ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
            (D.bandCaptureScale t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw)) Vpos),
        Vpos.orbitPoint ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex b
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos) ∈
          Vpos.orbit P.p →
        ∀ q : I, halfArc P q ∈
          (((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex b
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos : Vpos.OrbitIndex) :
            Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      intro b P hP q
      rw [Vpos.orbitPoint_orbit _, Vpos.orbit_eq_of_mem hP]
      exact P.curve_mem_orbit _
    have hcontra : ∀ (b₁ b₂ : SaddleBranch)
        (P : SimpleClosedOrbitParam
          ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
            (D.bandCaptureScale t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw)) Vpos) (q : I),
        spacePart ((D.position.eventModel t ht).saddlePositiveBoundaryEnd
            b₁ .negative (D.chronologicalSaddleEndpointParamRadius t ht)
            (D.bandCaptureScale t ht)) = halfArc P q →
        Vpos.orbitPoint ((D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex b₂
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos) ∈
          Vpos.orbit P.p →
        (D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex b₁
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos =
          (D.chronologicalEventEmbeddedShrink t
            ht).saddlePositiveBranchOrbitIndex hindex b₂
            (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandCaptureScale t ht) hρ hs hρrad
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos := by
      intro b₁ b₂ P q hq hP
      have hm1 := hOb b₁
      have hm2 := harc b₂ P hP q
      rw [← hq] at hm2
      refine Subtype.ext ?_
      rw [Vpos.orbitPoint_orbit _, Vpos.orbitPoint_orbit _] at *
      rw [← Vpos.orbit_eq_of_mem hm1, ← Vpos.orbit_eq_of_mem hm2]
    refine ⟨e₁, e₂, hlab, F, hprov, hpin, ?_, ?_⟩
    · rcases key e₁ with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q, hq.symm⟩
      · exact absurd (hcontra e₁ e₂ F.before₂Param q hq F.before₂Param_orbit)
          hne12
    · rcases key e₂ with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact absurd
          (hcontra e₂ e₁ F.before₁Param q hq F.before₁Param_orbit).symm hne12
      · exact ⟨q, hq.symm⟩

end ValueSeparatedSignedMorsePackage

/-! ## The saddle side, unconditionally -/

/-- **The seed-mark residual family, discharged.** -/
theorem productionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs (a : ℕ) :
    ProductionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs a :=
  fun _ D t ht hindex =>
    D.chronologicalSaddleBeforeArcSeedMarkBandTwoRadius t ht hindex

/-- **The saddle supplies, with no hypotheses.** -/
theorem productionMorseSaddleSuppliesUnconditional (a : ℕ) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_beforeArcSeedMarks
    (productionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs a)

end Submission
