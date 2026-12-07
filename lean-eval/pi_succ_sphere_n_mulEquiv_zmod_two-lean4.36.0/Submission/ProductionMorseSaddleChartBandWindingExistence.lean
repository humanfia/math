import Submission.ProductionMorseSaddleChartBandAmbientExistence

/-!
# The saddle band residual: what is actually dischargeable

This file does two things.

## 1.  The committed plane-winding residual cannot be discharged

`ProductionMorseSaddleChartBandPlaneWindingInputs a` (and already its
ancestors `ProductionMorseSaddleChartBandPolarInputs a`,
`ProductionMorseSaddleChartBandAmbientInputs a`,
`ProductionMorseSaddleChartBandCircleInputs a` and
`ProductionMorseSaddleChartSafeFlowConjugateBandInputs a`) quantifies over
*every* positive cutting radius `r` and *every* compact time-tamed field on the
critical-slice exterior core

`criticalSliceExteriorCore C center (tcoord center) r`.

That core is a subset of the compact slab fiber, so for large `r` it is
**empty**, while a `SaddleFlowBandMarking` always carries two core arcs
`coreArc₁, coreArc₂ : C(I, E')` with all their values in the core.  The safe
scale hypothesis `s ^ 2 ≤ R.safeTime` puts no restriction on `r`: on an empty
core every collar radius is admissible (`CompactTimeTamedField.ofEmptyCore`),
so `R.safeTime` can be made arbitrarily large.

`not_chartBandPlaneWindingInputs_merge` and
`not_chartBandPlaneWindingInputs_split` turn this into an outright refutation:
from the residual together with *any* embedded saddle chart whose branch
topology is on one of the two sides one derives `False`.

Where the residual chain is really consumed
(`productionMorseSaddleTopologyFrameSupplies_of_chartSafeFlowConjugateBandInputs`)
the radius is not arbitrary at all: it is
`(D.position.eventModel t ht).fiberCoverRadius / 2`, and the chart, the level
scale and the flow bound are tied to it by three quantitative chronological
facts.

## 2.  The residual with those three facts restored

`ProductionMorseSaddleChartBandCoverAmbientInputs a` is
`ProductionMorseSaddleChartBandAmbientInputs a` together with exactly the extra
data the point of use supplies:

* `hcover` — the chart covers the whole fiber inside the ball of radius `2 * r`
  about the center (at the point of use `2 * r` is the complete-cover radius);
* `hchart` — the chart's own parameter ball lands inside the ball of radius `r`
  about the center;
* `hflow` — one crossing of the critical slab moves the compact-core flow by
  less than `r`;
* `hs0` — the level scale is positive.

`productionMorseSaddleTopologyFrameSupplies_of_chartBandCoverAmbient` and
`productionMorseSaddleSupplies_of_chartBandCoverAmbient` close the whole saddle
side from it: the pairing family is `productionMorseSaddlePairingFamily`, the
chart-circle `SO(2)` ledger is `productionMorseSaddleChartCircleFrameClassOne`,
and the plane topology of the punctured chart disc is already available in
`ProductionMorseSaddleChartBandAmbientExistence`.

## 3.  Why the *winding* form is unsalvageable, not merely over-general

`chartWindingLoop_forces_core_chart_point` shows that a
`ChartWindingLoop T F.ambientBandCurve` forces some point of the compact core
to be a chart point of parameter norm `< T.radius`: the band boundary contains
the whole critical-slab flow line through `F.coreArc₁ 0`, and at flow time `0`
that line is the core point itself.  At the point of use the chart parameter
ball lies inside the ball of radius `r` about the center while the core lies
outside it, so no `ChartWindingLoop` can exist there
(`not_chartWindingLoop_of_chart_inside_ball`).  Hence the ambient form — free homotopy to
the chart circle through spatially regular points, with no containment demand —
is the sharpest correct chart-level shape, which is why part 2 stops there.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

variable {n : ℕ}

/-! ## Compact time fields on an empty core -/

namespace CompactTimeTamedField

variable {C : LevelCobordismData n} {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}

/-- **On an empty core every collar radius is admissible.**  Both conditions of
`CompactTimeTamedField` only speak about the closed thickening of the core, so
when the core is empty they hold vacuously for any positive `delta`. -/
def ofEmptyCore (R : CompactTimeTamedField C K) (hK : K = ∅)
    {d : ℝ} (hd : 0 < d) : CompactTimeTamedField C K where
  base := R.base
  delta := d
  delta_pos := hd
  eq_time := by
    intro x hx
    rw [hK, Metric.cthickening_empty] at hx
    exact hx.elim
  subset_regular := by
    intro x hx
    rw [hK, Metric.cthickening_empty] at hx
    exact hx.elim

@[simp] theorem ofEmptyCore_base (R : CompactTimeTamedField C K) (hK : K = ∅)
    {d : ℝ} (hd : 0 < d) : (R.ofEmptyCore hK hd).base = R.base := rfl

theorem ofEmptyCore_safeTime (R : CompactTimeTamedField C K) (hK : K = ∅)
    {d : ℝ} (hd : 0 < d) :
    (R.ofEmptyCore hK hd).safeTime =
      d / (2 * ((R.base.bound : ℝ) + 1)) := rfl

/-- An empty core carries compact time fields of arbitrarily large safe
time. -/
theorem exists_large_safeTime_of_empty (R : CompactTimeTamedField C K)
    (hK : K = ∅) (b : ℝ) :
    ∃ R' : CompactTimeTamedField C K, b ≤ R'.safeTime := by
  have hbnn : (0 : ℝ) ≤ (R.base.bound : ℝ) := R.base.bound.coe_nonneg
  have hden : (0 : ℝ) < 2 * ((R.base.bound : ℝ) + 1) := by linarith
  refine ⟨R.ofEmptyCore hK (d := 2 * ((R.base.bound : ℝ) + 1) * (|b| + 1))
    (by positivity), ?_⟩
  rw [ofEmptyCore_safeTime]
  have hval : 2 * ((R.base.bound : ℝ) + 1) * (|b| + 1) /
      (2 * ((R.base.bound : ℝ) + 1)) = |b| + 1 := by
    field_simp
  rw [hval]
  have := le_abs_self b
  linarith

end CompactTimeTamedField

/-! ## The critical-slice exterior core is empty for large radius -/

/-- The critical-slice exterior core sits inside the compact slab fiber, so it
is empty as soon as the cutting radius exceeds the diameter of that fiber. -/
theorem exists_empty_criticalSliceExteriorCore (C : LevelCobordismData n)
    (center : EuclideanSpace ℝ (Fin (n + 2))) (t : ℝ) :
    ∃ r : ℝ, 0 < r ∧ criticalSliceExteriorCore C center t r = ∅ := by
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_slabFiber C t t).isBounded.subset_closedBall center
  have hmax : (0 : ℝ) ≤ max R₀ 0 := le_max_right R₀ 0
  refine ⟨max R₀ 0 + 1, by linarith, ?_⟩
  ext v
  constructor
  · intro hv
    rw [mem_criticalSliceExteriorCore] at hv
    exfalso
    have hmem : v ∈ slabFiber C t t := by
      refine ⟨hv.1, ?_⟩
      simp [hv.2.1]
    have hd := hR₀ hmem
    rw [Metric.mem_closedBall] at hd
    have hle : R₀ ≤ max R₀ 0 := le_max_left R₀ 0
    have := hv.2.2
    linarith
  · intro hv
    exact hv.elim

/-! ## The committed plane-winding residual is refutable -/

/-- **The committed residual fails on the merge side.**  Any embedded saddle
chart whose branch topology is the merge one, together with
`ProductionMorseSaddleChartBandPlaneWindingInputs a`, yields a flow band
marking whose core arcs live in an empty core. -/
theorem not_chartBandPlaneWindingInputs_merge
    {a : ℕ} (KB : ProductionMorseSaddleChartBandPlaneWindingInputs a)
    {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (hne : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg)
    (heq : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos) :
    False := by
  obtain ⟨r, hr, hempty⟩ := exists_empty_criticalSliceExteriorCore
    C.toLevelCobordismData center (tcoord center)
  have hnot : ∀ x : EuclideanSpace ℝ (Fin (a + 2 + 2)),
      x ∉ criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) r := by
    intro x hx
    rw [hempty] at hx
    exact hx.elim
  have hsub : criticalSliceExteriorCore C.toLevelCobordismData center
      (tcoord center) r ⊆ slabRegularSet C.G := fun x hx => (hnot x hx).elim
  obtain ⟨R₀⟩ := exists_compactTimeTamedField C.toLevelCobordismData
    (isCompact_criticalSliceExteriorCore C.toLevelCobordismData center
      (tcoord center) r) hsub
  obtain ⟨R, hsafe⟩ := R₀.exists_large_safeTime_of_empty hempty (s ^ 2)
  obtain ⟨hmerge, -⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos r hr R hsafe
  obtain ⟨F, -⟩ := hmerge hne heq
  exact hnot _ (F.coreArc₁_mem 0)

/-- **The committed residual fails on the split side.** -/
theorem not_chartBandPlaneWindingInputs_split
    {a : ℕ} (KB : ProductionMorseSaddleChartBandPlaneWindingInputs a)
    {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (hne : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos)
    (heq : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg) :
    False := by
  obtain ⟨r, hr, hempty⟩ := exists_empty_criticalSliceExteriorCore
    C.toLevelCobordismData center (tcoord center)
  have hnot : ∀ x : EuclideanSpace ℝ (Fin (a + 2 + 2)),
      x ∉ criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) r := by
    intro x hx
    rw [hempty] at hx
    exact hx.elim
  have hsub : criticalSliceExteriorCore C.toLevelCobordismData center
      (tcoord center) r ⊆ slabRegularSet C.G := fun x hx => (hnot x hx).elim
  obtain ⟨R₀⟩ := exists_compactTimeTamedField C.toLevelCobordismData
    (isCompact_criticalSliceExteriorCore C.toLevelCobordismData center
      (tcoord center) r) hsub
  obtain ⟨R, hsafe⟩ := R₀.exists_large_safeTime_of_empty hempty (s ^ 2)
  obtain ⟨-, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hregneg hregpos Vneg Vpos r hr R hsafe
  obtain ⟨F, -⟩ := hsplit hne heq
  exact hnot _ (F.coreArc₁_mem 0)

/-! ## The residual with the chronological quantitative data restored -/

/-- **The saddle residual, with the three quantitative chart facts supplied.**

This is `ProductionMorseSaddleChartBandAmbientInputs a` together with exactly
the extra hypotheses that the point of use,
`productionMorseSaddleTopologyFrameSupplies_of_chartSafeFlowConjugateBandInputs`,
actually provides:

* the level scale is positive;
* the chart covers the whole zero fiber inside the ball of radius `2 * r`
  around the center;
* the chart's parameter ball lands inside the ball of radius `r` around the
  center;
* one crossing of the critical slab moves the compact-core flow by less than
  `r`.

Without them the statement is refutable
(`not_chartBandPlaneWindingInputs_merge`): the compact core can be empty. -/
abbrev ProductionMorseSaddleChartBandCoverAmbientInputs (a : ℕ) :=
  ∀ {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (_hs0 : 0 < s)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (r : ℝ) (_hr : 0 < r)
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) r))
    (_hsafe : s ^ 2 ≤ R.safeTime)
    (_hcover : ∀ v : EuclideanSpace ℝ (Fin (a + 2 + 2)),
      dist v center < 2 * r → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < M.radius ∧ M.param u = v)
    (_hchart : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < T.radius →
      dist (M.param u) center < r)
    (_hflow : ((R.base.bound : ℝ)) * s ^ 2 < r),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      ∃ (F : SaddleFlowBandMarking R hregneg hregpos Vneg Vpos
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos))
        (H : ContinuousMap.Homotopy F.ambientBandCurve
          (T.definiteCircleCurve ρ hρ hρrad)),
        (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
          ∀ w : I, H (w, 0) = H (w, 1)) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ (F : SaddleFlowBandMarking R hregpos hregneg Vpos Vneg
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg))
        (H : ContinuousMap.Homotopy F.ambientBandCurve
          (T.definiteCircleCurve ρ hρ hρrad)),
        (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
          ∀ w : I, H (w, 0) = H (w, 1))

/-- **The corrected residual closes the named saddle residual.**  The chart is
instantiated at the chronological data of the package; the four extra
hypotheses are the chronological quantitative facts. -/
theorem productionMorseSaddleTopologyFrameSupplies_of_chartBandCoverAmbient
    {a : ℕ} (KB : ProductionMorseSaddleChartBandCoverAmbientInputs a) :
    ProductionMorseSaddleTopologyFrameSupplies a := by
  intro X Y SX SY SC D t ht hpositive hindex
  have hcov : 0 < (D.position.eventModel t ht).fiberCoverRadius :=
    (D.position.eventModel t ht).fiberCoverRadius_pos
  have hsafe : D.chronologicalWindowRadius t ht ^ 2 ≤
      (D.chronologicalSaddleCriticalExteriorTimeField t ht).safeTime := by
    rw [D.chronologicalSaddleCriticalExteriorTimeField_safeTime t ht]
    have h := D.chronologicalWindowRadius_sq_le_safeTime t ht
    rwa [abs_of_nonneg (sq_nonneg _)] at h
  have hcoverprop : ∀ v : EuclideanSpace ℝ (Fin (a + 2 + 2)),
      dist v (D.position.eventCenter t ht) <
        (D.position.eventModel t ht).fiberCoverRadius →
      D.signedOutput.cobordism.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2),
        ‖u‖ < (D.position.eventModel t ht).radius ∧
          (D.position.eventModel t ht).param u = v :=
    (D.position.eventModel t ht).covers_fiber.choose_spec.2
  obtain ⟨hmergeCase, hsplitCase⟩ :=
    KB (D.chronologicalEventEmbeddedShrink t ht) hindex
      (D.chronologicalSaddleBoundaryRadius t ht)
      (D.chronologicalWindowRadius t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalWindowRadius_sq_lt_saddleBoundaryRadius_sq t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      (D.chronologicalWindowRadius_pos t ht)
      (D.chronologicalBeforeTime_regular t ht)
      (D.chronologicalAfterTime_regular t ht)
      (D.chronologicalBeforeField t ht)
      (D.chronologicalAfterField t ht)
      ((D.position.eventModel t ht).fiberCoverRadius / 2) (by linarith)
      (D.chronologicalSaddleCriticalExteriorTimeField t ht) hsafe
      (fun v hv hzero => hcoverprop v (by linarith) hzero)
      (fun u hu =>
        D.chronologicalEventEmbeddedShrink_param_dist_lt_half_cover t ht hu)
      (by
        have h := D.chronologicalWindowRadius_flowDistance_lt_half_cover t ht
        rw [D.chronologicalSaddleCriticalExteriorTimeField_base t ht]
        exact h)
  have hdim : 3 ≤ a + 2 + 1 := by omega
  have hcircle := productionMorseSaddleChartCircleFrameClassOne a
    (D.chronologicalEventEmbeddedShrink t ht) hindex
    (D.chronologicalSaddleBoundaryRadius_pos t ht)
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
  constructor
  · intro Htop
    obtain ⟨F, H, hreg, hHclosed⟩ := hmergeCase Htop.negative_ne Htop.positive_eq
    have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
      (D.chronologicalEventEmbeddedShrink t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) F H hreg hHclosed
    exact ⟨orbitFrameClass_splice_of_flowConjugateBandLift hdim F
      (F.toMarking.conjugateCosetBandLift_of_bandClass hdim
        (hF.trans hcircle))⟩
  · intro Htop
    obtain ⟨F, H, hreg, hHclosed⟩ := hsplitCase Htop.positive_ne Htop.negative_eq
    have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
      (D.chronologicalEventEmbeddedShrink t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) F H hreg hHclosed
    exact ⟨orbitFrameClass_splice_of_flowConjugateBandLift hdim F
      (F.toMarking.conjugateCosetBandLift_of_bandClass hdim
        (hF.trans hcircle))⟩

/-- **The whole saddle side from the corrected residual.** -/
theorem productionMorseSaddleSupplies_of_chartBandCoverAmbient
    {a : ℕ} (KB : ProductionMorseSaddleChartBandCoverAmbientInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily
    (productionMorseSaddlePairingFamily a)
    (productionMorseSaddleTopologyFrameSupplies_of_chartBandCoverAmbient KB)

/-! ## The winding form is unsalvageable, not merely over-general -/

/-- **The band boundary always meets the compact core.**  Both critical-slab
flow times of a flow band marking are determined by the two slice times, and
when the two slices are symmetric about the critical time they are opposite.
The critical-slab flow line through `F.coreArc₁ 0` is a piece of the ambient
band boundary loop, and at flow time `0` it is the core point itself.  Hence a
`ChartWindingLoop` — which places the whole band boundary inside the event
chart — exhibits `F.coreArc₁ 0` as a chart point of parameter norm
`< T.radius`. -/
theorem chartWindingLoop_forces_core_chart_point
    {a : ℕ} {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center} {T : M.EmbeddedShrink} {r : ℝ}
    {R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) r)}
    {tbefore tafter : ℝ}
    {hbefore : sliceRegular C.toLevelCobordismData.G tbefore}
    {hafter : sliceRegular C.toLevelCobordismData.G tafter}
    {Vbefore : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
    {Vafter : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (hsym : tbefore + tafter = 2 * tcoord center)
    (W : ChartWindingLoop T F.ambientBandCurve) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < T.radius ∧
      M.param u = F.coreArc₁ 0 := by
  have hK0 := F.coreArc₁_mem 0
  rw [mem_criticalSliceExteriorCore] at hK0
  -- the two flow times are the two signed slice times
  have htb : tbefore = tcoord center + F.dbefore := by
    have h1 := R.tcoord_flow (F.coreArc₁_mem 0) F.dbefore_safe
    rw [F.coreArc₁_before 0, tcoord_spaceTime, hK0.2.1] at h1
    exact h1
  have hta : tafter = tcoord center + F.dafter := by
    have h1 := R.tcoord_flow (F.coreArc₁_mem 0) F.dafter_safe
    rw [F.coreArc₁_after 0, tcoord_spaceTime, hK0.2.1] at h1
    exact h1
  have hopp : F.dbefore + F.dafter = 0 := by
    linarith only [htb, hta, hsym]
  -- the midpoint of the connector is the core point itself
  set w : I := ⟨1 / 2, by constructor <;> norm_num⟩ with hw
  have hwval : (w : ℝ) = 1 / 2 := rfl
  have hzero : (1 - (w : ℝ)) * F.dbefore + (w : ℝ) * F.dafter = 0 := by
    rw [hwval]
    linarith
  have hconn : ((F.ambientConnector₀ w :
      ↥C.toLevelCobordismData.regularPoints) :
      EuclideanSpace ℝ (Fin (a + 2 + 2))) = F.coreArc₁ 0 := by
    rw [SaddleFlowBandMarking.ambientConnector₀_coe, hzero]
    exact R.base.flow_zero _
  -- the connector is a piece of the band boundary loop
  have hsub : Set.range F.ambientConnector₀ ⊆ Set.range F.ambientBandLoop := by
    unfold SaddleFlowBandMarking.ambientBandLoop
    simp only [Path.trans_range, Path.symm_range]
    intro z hz
    simp only [Set.mem_union]
    tauto
  obtain ⟨u₀, hu₀⟩ := hsub ⟨w, rfl⟩
  have hcurve : F.ambientBandCurve u₀ = F.coreArc₁ 0 := by
    show ((F.ambientBandLoop u₀ :
      ↥C.toLevelCobordismData.regularPoints) :
      EuclideanSpace ℝ (Fin (a + 2 + 2))) = F.coreArc₁ 0
    rw [hu₀]
    exact hconn
  refine ⟨W.chartMap u₀, W.norm_lt u₀, ?_⟩
  have hch := W.chart u₀
  rw [hcurve] at hch
  exact hch

/-- **No once-around chart loop exists where the chart is inside the excised
ball.**  If the whole chart parameter ball lands strictly inside the ball of
radius `r` about the center — which is what the point of use supplies, with
`r` half the complete-cover radius — then the chart is disjoint from the
compact core `criticalSliceExteriorCore … r`, and by
`chartWindingLoop_forces_core_chart_point` no `ChartWindingLoop` on the band
boundary can exist. -/
theorem not_chartWindingLoop_of_chart_inside_ball
    {a : ℕ} {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center} {T : M.EmbeddedShrink} {r : ℝ}
    {R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) r)}
    {tbefore tafter : ℝ}
    {hbefore : sliceRegular C.toLevelCobordismData.G tbefore}
    {hafter : sliceRegular C.toLevelCobordismData.G tafter}
    {Vbefore : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
    {Vafter : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat)
    (hsym : tbefore + tafter = 2 * tcoord center)
    (hchart : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < T.radius →
      dist (M.param u) center < r)
    (W : ChartWindingLoop T F.ambientBandCurve) : False := by
  obtain ⟨u, hu, hpu⟩ := chartWindingLoop_forces_core_chart_point F hsym W
  have hK0 := F.coreArc₁_mem 0
  rw [mem_criticalSliceExteriorCore] at hK0
  have h1 := hchart u hu
  rw [hpu] at h1
  linarith [hK0.2.2]

end Submission
