import Submission.ProductionMorseSaddleChartBandCoverExistence

/-!
# The saddle band residual, pinned to the actual core radius

`ProductionMorseSaddleChartBandCoverWindingInputs` quantifies over *every*
positive core radius `r`.  That is a defect, not a generalization: for large
`r` the compact core

`criticalSliceExteriorCore C center (tcoord center) r`

is empty (`exists_criticalSliceExteriorTimeField` still produces a
`CompactTimeTamedField` over the empty set for every `r > 0`), while the
`core₁` / `core₂` fields of `SaddleBandTransport` demand actual points of it.
So the committed residual is *false*, and any proof of the saddle side built on
it is unusable.

This file repairs that.  `r` is pinned to the single value which the
instantiation point
`productionMorseSaddleTopologyFrameSupplies_of_chartBandCoverWinding` actually
supplies, namely `M.fiberCoverRadius / 2`, and the resulting residual is
verified against that instantiation
(`productionMorseSaddleTopologyFrameSupplies_of_bandFinal`,
`productionMorseSaddleSupplies_of_bandFinal`).

Three further hypotheses are added, each of which is discharged at the
instantiation point and each of which the geometry genuinely provides, so the
pinned residual is strictly *weaker* than the committed one restricted to
`r = M.fiberCoverRadius / 2`:

* `unitTime` — outside the half-cover ball the critical-exterior flow still
  moves ambient time at unit speed on the two adjacent regular slices, not only
  on the critical slice itself.  At the instantiation point this is
  `CompactTimeTamedField.tcoord_flow` for
  `chronologicalHalfExteriorSlabTimeField`, whose core is the whole event slab
  outside the half-cover ball and whose base field, collar and safe time are
  *definitionally* those of `chronologicalSaddleCriticalExteriorTimeField`.
* `smallCover` — the production event covers the zero fiber near its centre at
  *arbitrarily small* chart-parameter radius, not merely at `M.radius`.  This
  is `ValueSeparatedSignedMorsePackage.eventModel_covers_fiber_within_morseRadius`,
  the hypothesis on which every existing saddle exterior-cut argument
  (`chronologicalSaddleRecovery_positiveArc`, `…_negativeArc`,
  `ProductionMorseSaddlePairingExistence`) is built.
* `isolated` — the event centre is the only time-critical point on its critical
  slice (`chronologicalCriticalSlice_isolated`).

## What the pinned residual still asks for

Exactly the four items of the saddle band, on the topology-selected side:

* four cut parameters on the intrinsic after parametrization, each marked pair
  distinct and not the pair of identified endpoints;
* the two marked subarcs flow backwards into the compact core;
* crossing the slab they land on the two prescribed before components;
* one `FullChartWindingLoop` on the resulting band boundary.

## Reducing the core memberships to a distance bound

`SaddleBandTransport.ofFarArcs` converts the two `core` fields into a purely
metric condition: it is enough that the two marked after subarcs stay at
distance `≥ r + R.base.bound * |dafter|` from the event centre.  The backward
flow moves a point by at most `R.base.bound * |dafter|`, so such an arc lands at
distance `≥ r`; it lands on the critical slice by `unitTime`, and stays on the
zero fiber because the flow does.  This is the same estimate that
`chronologicalSaddleRecovery_positiveArc` performs by hand for its single
exterior cut.

The threshold is sharp — `far_of_flow_mem_criticalSliceExteriorCore` shows
`r - R.base.bound * |dafter| ≤ dist` is already necessary — and by
`pinned_cut_radius_window` both thresholds are strictly below
`2 * r = M.fiberCoverRadius`, the radius up to which `_hcover` supplies chart
parameters.  So there is a genuine open annulus of cut radii which are at once
far enough for the compact core and near enough for the chart.

## The shape of a solution, and the one structural caveat

Reading the four items together, the cuts want to be the four chart-boundary
marks of `saddlePositiveCommonOrbitCyclicMarking` (respectively
`saddleNegativeCommonOrbitCyclicMarking`):

* the two *marked* subarcs are then the two exterior cyclic cuts, which
  `saddlePositiveCommonOrbit_exists_uniformExteriorCuts` shows avoid every chart
  point of parameter norm `< ρ`, hence — via `smallCover` — avoid a ball around
  the centre;
* the two *complementary* subarcs are exactly the two local branch segments,
  which are literally `M.param` images of parameter norm `≤ ρ < M.radius`, so
  they carry their own chart reading for the `FullChartWindingLoop` with no
  appeal to `_hcover` at all;
* the transported far arcs are closed off by `arcClosedOrbitParam`, whose
  closing arcs are the complementary before-branch segments, again inside the
  chart.

The caveat is quantitative and worth recording.  `smallCover` places the
exterior cuts outside a ball whose radius is the `ε` it returns for parameter
radius `ρ`; the pinned core, by contrast, sits at `M.fiberCoverRadius / 2`,
and `M.fiberCoverRadius` is an opaque `Exists.choose` of `covers_fiber` about
which nothing beyond positivity is provable.  Nothing forces
`ε ≥ M.fiberCoverRadius / 2`.

The way around it does not need any change to a committed file: run the whole
band construction at a *recovery scale*, exactly as
`chronologicalSaddleRecovery_positiveArc` runs the exterior-arc construction —
own compact time field on `ChronologicalSaddleAuxiliaryLocalData.exteriorSlabCore`
at radius `centerCoverRadius`, own level scale small enough for that field's
`safeTime` — and transport the resulting frame-class splice back to the fixed
chronological window slices along
`chronologicalSaddleRecoveryAfterToWindowOrbitEquiv` /
`chronologicalSaddleRecoveryBeforeToWindowOrbitEquiv`, using
`SlabTamedField.orbitFrameClass_eq_sliceOrbitEquiv`, which says orbit frame
classes are preserved by the slice orbit equivalence of a regular slab, and
`chronologicalSaddleRecoveryAfterToWindowOrbitEquiv_branch`, which identifies
the transported branch orbits.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## From a distance bound to compact-core membership -/

/-- **The backward flow of a far point lands in the compact critical core.**
Only three things are used: the flow preserves the zero fiber, it moves ambient
time at unit speed at the far point, and it displaces points by at most
`bound * |d|`. -/
theorem flow_mem_criticalSliceExteriorCore_of_far {n : ℕ}
    {C : LevelCobordismData n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {r : ℝ}
    (R : CompactTimeTamedField C
      (criticalSliceExteriorCore C center (tcoord center) r))
    {x : EuclideanSpace ℝ (Fin (n + 2))} {d : ℝ}
    (hfib : C.G x = 0)
    (htime : tcoord x = tcoord center + d)
    (hunit : tcoord (R.base.flow x (-d)) = tcoord x + -d)
    (hfar : r + (R.base.bound : ℝ) * |d| ≤ dist x center) :
    R.base.flow x (-d) ∈
      criticalSliceExteriorCore C center (tcoord center) r := by
  rw [mem_criticalSliceExteriorCore]
  refine ⟨R.flow_mem_fiber (show x ∈ C.fiber from hfib) (-d), ?_, ?_⟩
  · rw [hunit, htime]; ring
  · have hd : dist x (R.base.flow x (-d)) ≤ (R.base.bound : ℝ) * |d| := by
      have h := R.base.dist_flow_self_le x 0 (-d)
      simp only [R.base.flow_zero, zero_sub, abs_neg] at h
      exact h
    have htri := dist_triangle x (R.base.flow x (-d)) center
    linarith

/-- **Conversely, a compact-core membership forces the source point to be
far.**  Together with `flow_mem_criticalSliceExteriorCore_of_far` this brackets
the `core` fields of `SaddleBandTransport` sharply between two metric
conditions on the marked after subarcs:

* `r - bound * |d| ≤ dist x center` is necessary;
* `r + bound * |d| ≤ dist x center` is sufficient.

Both thresholds are strictly below `2 * r = M.fiberCoverRadius`, because
`_hflow` gives `bound * |d| < r` (`pinned_cut_radius_window`).  So there is an
open annulus of admissible cut radii which are simultaneously *far enough* for
the compact core and *near enough* to be covered by `_hcover` — the demand is
neither vacuous nor contradictory. -/
theorem far_of_flow_mem_criticalSliceExteriorCore {n : ℕ}
    {C : LevelCobordismData n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {r : ℝ}
    (R : CompactTimeTamedField C
      (criticalSliceExteriorCore C center (tcoord center) r))
    {x : EuclideanSpace ℝ (Fin (n + 2))} {d : ℝ}
    (hmem : R.base.flow x (-d) ∈
      criticalSliceExteriorCore C center (tcoord center) r) :
    r - (R.base.bound : ℝ) * |d| ≤ dist x center := by
  rw [mem_criticalSliceExteriorCore] at hmem
  have hd : dist x (R.base.flow x (-d)) ≤ (R.base.bound : ℝ) * |d| := by
    have h := R.base.dist_flow_self_le x 0 (-d)
    simp only [R.base.flow_zero, zero_sub, abs_neg] at h
    exact h
  have htri := dist_triangle (R.base.flow x (-d)) x center
  rw [dist_comm (R.base.flow x (-d)) x] at htri
  linarith [hmem.2.2]

/-- **The window of admissible cut radii is nonempty.**  At the pinned radius
`r = M.fiberCoverRadius / 2` the `_hflow` hypothesis reads
`bound * s ^ 2 < r`, so a cut at any ambient radius `c` with

`r + bound * s ^ 2 ≤ c < 2 * r = M.fiberCoverRadius`

makes the marked subarcs far enough to flow into the compact core
(`flow_mem_criticalSliceExteriorCore_of_far`) while keeping the complementary
band-boundary arcs inside the ball on which `_hcover` produces chart
parameters (`exists_fullChart_param_of_mem_pinnedCore`).  This is the
quantitative reason the pinned residual is coherent. -/
theorem pinned_cut_radius_window {r b : ℝ} (hb : b < r) :
    r + b < 2 * r := by linarith

/-- **The chart point which a full-chart winding loop needs is supplied by the
pinned complete cover.**  This is
`exists_fullChart_param_of_mem_criticalSliceExteriorCore` with `r` pinned:
every compact-core point of the pinned core lies within `M.fiberCoverRadius` of
the centre exactly when the winding argument asks for it, and `_hcover` then
produces the chart parameter.  So the `FullChartWindingLoop` demand of the
pinned residual is not refutable by
`not_chartWindingLoop_of_chart_inside_ball`. -/
theorem exists_fullChart_param_of_mem_pinnedCore {n : ℕ}
    {C : FramedLevelCobordism n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {M : StandardMorseEventAt (n := n) C center}
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < M.fiberCoverRadius → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < M.radius ∧ M.param u = v)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ criticalSliceExteriorCore C.toLevelCobordismData center
      (tcoord center) (M.fiberCoverRadius / 2))
    (hdist : dist x center < M.fiberCoverRadius) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < M.radius ∧ M.param u = x := by
  rw [mem_criticalSliceExteriorCore] at hx
  exact hcover x hdist hx.1

/-! ## The cut-and-flow datum from cuts, distances and branch identifications -/

namespace SaddleBandTransport

variable {n : ℕ}

/-- **A saddle band transport datum from far cuts.**  The two compact-core
fields, the `coreTime` field and both safety fields are discharged from
* the two slice times being the critical time displaced by the two flow times,
* unit time speed of the flow outside the half-cover ball,
* the flow displacement bound, and
* the single metric condition that the two marked after subarcs stay at
  distance `≥ r + bound * |dafter|` from the event centre.

That threshold is sharp: `far_of_flow_mem_criticalSliceExteriorCore` shows
`r - bound * |dafter| ≤ dist` is already necessary, and by
`pinned_cut_radius_window` both bounds are strictly below `2 * r`, so the
condition is compatible with keeping the complementary band-boundary arcs
inside the ball covered by `_hcover`.

What is left is the honest content: four cut parameters and the two branch
identifications. -/
def ofFarArcs
    {C : LevelCobordismData n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {r : ℝ}
    {R : CompactTimeTamedField C
      (criticalSliceExteriorCore C center (tcoord center) r)}
    {tbefore tafter : ℝ}
    {hbefore : sliceRegular C.G tbefore} {hafter : sliceRegular C.G tafter}
    {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
    {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
    {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}
    (dbefore dafter : ℝ)
    (hdbefore : |dbefore| ≤ R.safeTime) (hdafter : |dafter| ≤ R.safeTime)
    (htbefore : tbefore = tcoord center + dbefore)
    (htafter : tafter = tcoord center + dafter)
    (hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
      tcoord x = tafter → r ≤ dist x center →
      tcoord (R.base.flow x (-dafter)) = tcoord x + -dafter)
    (cut₀ cut₁ cut₂ cut₃ : I)
    (hcut₀₁ : cut₀ ≠ cut₁)
    (hcut₀₁ends : ¬(cut₀ = 0 ∧ cut₁ = 1))
    (hcut₁₀ends : ¬(cut₀ = 1 ∧ cut₁ = 0))
    (hcut₂₃ : cut₂ ≠ cut₃)
    (hcut₂₃ends : ¬(cut₂ = 0 ∧ cut₃ = 1))
    (hcut₃₂ends : ¬(cut₂ = 1 ∧ cut₃ = 0))
    (far₁ : ∀ q : I, r + (R.base.bound : ℝ) * |dafter| ≤
      dist ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
        cut₀ cut₁ q) center)
    (far₂ : ∀ q : I, r + (R.base.bound : ℝ) * |dafter| ≤
      dist ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
        cut₂ cut₃ q) center)
    (branch₁ : Vbefore.orbitPoint O₁ ∈ Vbefore.orbit
      (transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
        cut₀ cut₁ (dbefore - dafter) 0))
    (branch₂ : Vbefore.orbitPoint O₂ ∈ Vbefore.orbit
      (transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
        cut₂ cut₃ (dbefore - dafter) 0)) :
    SaddleBandTransport R hbefore hafter Vbefore Vafter O₁ O₂ Ohat := by
  have key : ∀ (c c' : I), (∀ q : I, r + (R.base.bound : ℝ) * |dafter| ≤
        dist ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
          c c' q) center) →
      ∀ q : I, R.base.flow
        ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
          c c' q) (-dafter) ∈
        criticalSliceExteriorCore C center (tcoord center) r := by
    intro c c' hfar q
    have hfib : C.G
        ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
          c c' q) = 0 :=
      sliceAmbientSubarc_mem_fiber
        (Vafter.intrinsicSimpleClosedOrbitParam Ohat) c c' q
    have htime : tcoord
        ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
          c c' q) = tcoord center + dafter := by
      rw [SimpleClosedOrbitParam.sliceAmbientSubarc_apply, tcoord_spaceTime,
        htafter]
    refine flow_mem_criticalSliceExteriorCore_of_far R hfib htime ?_ (hfar q)
    refine hunit _ hfib (by rw [htime, htafter]) ?_
    have h1 := hfar q
    have h2 : (0 : ℝ) ≤ (R.base.bound : ℝ) * |dafter| :=
      mul_nonneg R.base.bound.coe_nonneg (abs_nonneg _)
    linarith
  exact
    { dbefore := dbefore
      dafter := dafter
      dbefore_safe := hdbefore
      dafter_safe := hdafter
      coreTime := by
        intro x hx
        rw [mem_criticalSliceExteriorCore] at hx
        rw [hx.2.1, htbefore]
      cut₀ := cut₀
      cut₁ := cut₁
      cut₂ := cut₂
      cut₃ := cut₃
      cut₀_ne := hcut₀₁
      cut₀_ne_ends := hcut₀₁ends
      cut₁_ne_ends := hcut₁₀ends
      cut₂_ne := hcut₂₃
      cut₂_ne_ends := hcut₂₃ends
      cut₃_ne_ends := hcut₃₂ends
      core₁ := key cut₀ cut₁ far₁
      core₂ := key cut₂ cut₃ far₂
      branch₁ := branch₁
      branch₂ := branch₂ }

end SaddleBandTransport

/-! ## The pinned residual -/

/-- **The saddle residual in cut-and-flow winding form, with the core radius
pinned.**

This is `ProductionMorseSaddleChartBandCoverWindingInputs a` with

* the free core radius `r` replaced by the single value the instantiation
  point supplies, `M.fiberCoverRadius / 2` — without which the residual is
  outright false, because for large `r` the compact core is empty while the
  `core` fields of `SaddleBandTransport` demand points of it;
* three extra hypotheses (`_hunit`, `_hsmallCover`, `_hisol`), each discharged
  at the instantiation point, which make the residual strictly weaker.

`SaddleBandTransport.ofFarArcs` turns the two compact-core fields into the
single metric condition that the two marked after subarcs stay at distance
`≥ M.fiberCoverRadius` from the centre. -/
abbrev ProductionMorseSaddleBandFinalInputs (a : ℕ) :=
  ∀ {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (_hfull : M.FullRadiusSmooth)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (_hs0 : 0 < s)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (M.fiberCoverRadius / 2)))
    (_hsafe : s ^ 2 ≤ R.safeTime)
    (_hcover : ∀ v : EuclideanSpace ℝ (Fin (a + 2 + 2)),
      dist v center < M.fiberCoverRadius → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < M.radius ∧ M.param u = v)
    (_hchart : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < T.radius →
      dist (M.param u) center < M.fiberCoverRadius / 2)
    (_hflow : ((R.base.bound : ℝ)) * s ^ 2 < M.fiberCoverRadius / 2)
    (_hunit : ∀ x : EuclideanSpace ℝ (Fin (a + 2 + 2)), C.G x = 0 →
      (tcoord x = tcoord center - s ^ 2 ∨ tcoord x = tcoord center + s ^ 2) →
      M.fiberCoverRadius / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime →
        tcoord (R.base.flow x d) = tcoord x + d)
    (_hsmallCover : ∀ sig : ℝ, 0 < sig → ∃ ε > 0,
      ∀ v : EuclideanSpace ℝ (Fin (a + 2 + 2)),
        dist v center < ε → C.G v = 0 →
        ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < sig ∧ M.param u = v)
    (_hisol : ∀ v : EuclideanSpace ℝ (Fin (a + 2 + 2)),
      v ∈ timeCritical C.G → tcoord v = tcoord center → v = center),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      ∃ Bd : SaddleBandTransport R hregneg hregpos Vneg Vpos
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos),
        Nonempty (FullChartWindingLoop M Bd.marking.ambientBandCurve)) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ Bd : SaddleBandTransport R hregpos hregneg Vpos Vneg
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg),
        Nonempty (FullChartWindingLoop M Bd.marking.ambientBandCurve))

/-! ## The pinned residual closes the saddle topology frame supply -/

/-- The unit time speed of the critical-exterior flow on the two adjacent
regular slices, outside the half-cover ball.  This is the `_hunit` hypothesis
of the pinned residual, at the chronological point of use.  The core of
`chronologicalHalfExteriorSlabTimeField` is the *whole event slab* outside the
half-cover ball, and `chronologicalSaddleCriticalExteriorTimeField` is a
restriction of it, so its base field and safe time agree definitionally. -/
theorem chronologicalSaddleExterior_tcoord_flow {n : ℕ}
    {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
    {SC : SignedFramedLevelCobordism S₀ S₁}
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (x : EuclideanSpace ℝ (Fin (n + 2)))
    (hfib : D.signedOutput.cobordism.G x = 0)
    (htime : tcoord x = tcoord (D.position.eventCenter t ht) -
          D.chronologicalWindowRadius t ht ^ 2 ∨
        tcoord x = tcoord (D.position.eventCenter t ht) +
          D.chronologicalWindowRadius t ht ^ 2)
    (hfar : (D.position.eventModel t ht).fiberCoverRadius / 2 ≤
      dist x (D.position.eventCenter t ht))
    (d : ℝ)
    (hd : |d| ≤ (D.chronologicalSaddleCriticalExteriorTimeField t ht).safeTime) :
    tcoord ((D.chronologicalSaddleCriticalExteriorTimeField t ht).base.flow
        x d) = tcoord x + d := by
  have hmem : x ∈ D.chronologicalHalfExteriorSlabCore t ht := by
    refine ⟨⟨hfib, ?_⟩, hfar⟩
    show tcoord x ∈ Icc (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after
    rcases htime with h | h
    · have hb := D.chronologicalBeforeTime_mem_bracket t ht
      rw [show tcoord x = D.chronologicalBeforeTime t ht from h]
      exact ⟨hb.1.le, hb.2.le⟩
    · have hb := D.chronologicalAfterTime_mem_bracket t ht
      rw [show tcoord x = D.chronologicalAfterTime t ht from h]
      exact ⟨hb.1.le, hb.2.le⟩
  exact (D.chronologicalHalfExteriorSlabTimeField t ht).tcoord_flow hmem hd

/-- **The pinned cut-and-flow winding residual closes the saddle topology
frame supply.**  Every argument is instantiated exactly as in
`productionMorseSaddleTopologyFrameSupplies_of_chartBandCoverWinding`; the core
radius is the same `fiberCoverRadius / 2` that proof already used, and the
three extra hypotheses are `chronologicalSaddleExterior_tcoord_flow`,
`eventModel_covers_fiber_within_morseRadius` and
`chronologicalCriticalSlice_isolated`. -/
theorem productionMorseSaddleTopologyFrameSupplies_of_bandFinal
    {a : ℕ} (KB : ProductionMorseSaddleBandFinalInputs a) :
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
      (D.chronologicalEventFullRadiusSmooth t ht)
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
      (D.chronologicalSaddleCriticalExteriorTimeField t ht) hsafe
      hcoverprop
      (fun u hu =>
        D.chronologicalEventEmbeddedShrink_param_dist_lt_half_cover t ht hu)
      (by
        have h := D.chronologicalWindowRadius_flowDistance_lt_half_cover t ht
        rw [D.chronologicalSaddleCriticalExteriorTimeField_base t ht]
        exact h)
      (fun x hfib htime hfar d hd =>
        chronologicalSaddleExterior_tcoord_flow D t ht x hfib htime hfar d hd)
      (fun sig hsig => D.eventModel_covers_fiber_within_morseRadius t ht hsig)
      (D.chronologicalCriticalSlice_isolated t ht)
  have hdim : 3 ≤ a + 2 + 1 := by omega
  have hcircle := productionMorseSaddleChartCircleFrameClassOne a
    (D.chronologicalEventEmbeddedShrink t ht) hindex
    (D.chronologicalSaddleBoundaryRadius_pos t ht)
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
  constructor
  · intro Htop
    obtain ⟨Bd, ⟨W⟩⟩ := hmergeCase Htop.negative_ne Htop.positive_eq
    obtain ⟨H, hreg, hHclosed⟩ :=
      exists_regularHomotopy_of_fullChartWindingLoop
        (D.chronologicalEventFullRadiusSmooth t ht)
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) W
    have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
      (D.chronologicalEventEmbeddedShrink t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) Bd.marking H
      hreg hHclosed
    exact ⟨orbitFrameClass_splice_of_flowConjugateBandLift hdim Bd.marking
      (Bd.marking.toMarking.conjugateCosetBandLift_of_bandClass hdim
        (hF.trans hcircle))⟩
  · intro Htop
    obtain ⟨Bd, ⟨W⟩⟩ := hsplitCase Htop.positive_ne Htop.negative_eq
    obtain ⟨H, hreg, hHclosed⟩ :=
      exists_regularHomotopy_of_fullChartWindingLoop
        (D.chronologicalEventFullRadiusSmooth t ht)
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) W
    have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
      (D.chronologicalEventEmbeddedShrink t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) Bd.marking H
      hreg hHclosed
    exact ⟨orbitFrameClass_splice_of_flowConjugateBandLift hdim Bd.marking
      (Bd.marking.toMarking.conjugateCosetBandLift_of_bandClass hdim
        (hF.trans hcircle))⟩

/-- **The whole saddle side from the pinned cut-and-flow band data and one
winding number.** -/
theorem productionMorseSaddleSupplies_of_bandFinal
    {a : ℕ} (KB : ProductionMorseSaddleBandFinalInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily
    (productionMorseSaddlePairingFamily a)
    (productionMorseSaddleTopologyFrameSupplies_of_bandFinal KB)

end Submission
