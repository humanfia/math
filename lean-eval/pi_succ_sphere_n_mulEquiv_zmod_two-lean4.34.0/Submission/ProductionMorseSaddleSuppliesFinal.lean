import Submission.ProductionMorseSaddleBandScale

/-!
# The saddle side, reduced to chart avoidance

`ProductionMorseSaddleBandScale` reduces the whole saddle frontier to
`ProductionMorseSaddleBandScaleInputs`: on the side selected by the branch
topology, one `SaddleBandTransport` at the band's own cover radius `eps`
together with one `FullChartWindingLoop` on its band boundary.

This file removes from that residual everything which is *metric*.  The two
`core` fields of `SaddleBandTransport` — the demand that the two marked after
subarcs flow backwards into the compact critical core at radius `eps / 2` — are
replaced by the purely chart-theoretic statement that the two marked subarcs
avoid every open chart point of the relevant level.  Nothing else changes.

The conversion is the composite of two committed brackets:

* `le_dist_center_of_saddleChart_avoid` (the level-free form of the two
  `ProductionMorseSaddleBandScale` bridge lemmas): a zero-fiber point of the
  slice `tcoord center + w` which is not `spacePart (M.param u)` for any chart
  parameter of norm `< ρ` and quadratic value `w` lies at distance `≥ eps` from
  the centre, because `_hcover` would otherwise produce such a `u`;
* `SaddleBandTransport.ofFarArcs`, which accepts any after subarc at distance
  `≥ eps / 2 + bound * |dafter|` from the centre — and `_hflow` says
  `bound * |dafter| < eps / 2`, so `eps` beats that threshold.

## What the reduced residual asks for

`SaddleChartAvoidBand` carries exactly

* four cut parameters, each marked pair distinct and not the pair of identified
  endpoints — the six conditions `SaddleBandTransport` already asks for;
* `avoid₁`, `avoid₂`: the two marked after subarcs avoid every open chart point
  of the after level;
* `branch₁`, `branch₂`: crossing the slab, the two marked subarcs land on the
  two prescribed before components.

Everything else in the structure is a *context* field which the ambient
hypotheses of `ProductionMorseSaddleBandScaleInputs` already supply verbatim
(`hindex`, `hcover`, `hflow`, `hunit`) or by a one-line computation (`hρM`,
`htbefore`, `htafter`, `hdbefore`, `hdafter`).  Carrying them inside the record
keeps the residual's statement short; it does not add to its content, and
`productionMorseSaddleBandScaleInputs_of_avoid` discharges every one of them at
the point of use.

## Satisfiability check: the cuts and the avoidance are already available

The cut and avoidance fields are not invented hypotheses.  On the
topology-selected side the after slice carries *both* local branches on one
orbit component — that is exactly the hypothesis `horbit` of
`saddlePositiveCommonOrbitCyclicMarking`, and it is exactly the second
hypothesis (`heq`) of the merge case of the residual.  Marking the four
chart-boundary ends on that single intrinsic circle gives four cyclic cuts, two
of which are the two local branch segments; the uniform exterior-cut theorem
`saddlePositiveCommonOrbit_exists_uniformExteriorCuts` says that *every* open
chart point of the after level misses the other two.

The two local cuts have disjoint ranges
(`saddlePositiveSpatialSegments_disjoint`), so they are not cyclically adjacent
(`SimpleClosedOrbitParam.CyclicMarking.exterior_pair_of_disjoint_cyclicCutRange`
— cyclically adjacent cuts share a mark).  Hence the exterior pair is either
`{0, 2}` or `{1, 3}` in the sorted enumeration, and in *both* cases the two
exterior cuts are affine subarcs of the intrinsic parametrization: `[m₀, m₁]`
and `[m₂, m₃]` in the first case, `[m₁, m₂]` and `[m₃, 1]` in the second.
Consequently

`saddlePositiveCommonOrbit_exists_avoidCuts`
`saddleNegativeCommonOrbit_exists_avoidCuts`

*construct* four cut parameters satisfying all six cut conditions of
`SaddleBandTransport` and both avoidance clauses, outright.  So the honest
content still asked of `ProductionMorseSaddleBandAvoidInputs` is exactly

* `branch₁`, `branch₂` — crossing the slab, the two marked exterior after
  subarcs land on the two prescribed before components;
* one `FullChartWindingLoop` on the resulting band boundary.

Neither is refutable.  For the winding loop, `exists_fullChart_param_of_mem_bandScaleCore`
shows that the compact-core chart point which
`chartWindingLoop_forces_core_chart_point` extracts is precisely what `_hcover`
supplies at the band's own scale, so the `T.radius` refutation
`not_chartWindingLoop_of_chart_inside_ball` does not apply.  Geometrically both
are the standard picture: in the first case the two *complementary* subarcs are
the two local branch segments, literal `M.param` images of parameter norm
`ρ < M.radius`, so the two orbit arcs of the band boundary carry their own
chart reading; the two marked exterior arcs are the ones which cross the slab
and re-emerge along the two lower branches.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## The chart-avoidance bridge at an arbitrary level -/

/-- **A zero-fiber point of a level slice which is not an open chart point of
that level lies outside the cover ball.**

This is the level-free form of `le_dist_center_of_saddlePositive_chart_avoid`
and `le_dist_center_of_saddleNegative_chart_avoid`: the level offset `w` is a
free real, so the single statement covers the upper slice (`w = s ^ 2`) and the
lower slice (`w = -(s ^ 2)`) at once. -/
theorem le_dist_center_of_saddleChart_avoid {n : ℕ}
    {C : FramedLevelCobordism n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {M : StandardMorseEventAt (n := n) C center} (hindex : M.index = .saddle)
    {ρ eps w : ℝ} (hρM : ρ < M.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hfib : C.G x = 0)
    (htime : tcoord x = tcoord center + w)
    (havoid : ∀ u : EuclideanSpace ℝ (Fin 2),
      morseQuadratic .saddle (u 0, u 1) = w → ‖u‖ < ρ →
      spacePart (M.param u) ≠ spacePart x) :
    eps ≤ dist x center := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨u, hu, hup⟩ := hcover x hlt hfib
  have huM : ‖u‖ < M.radius := hu.trans hρM
  have hquad : morseQuadratic .saddle (u 0, u 1) = w := by
    have htm := M.time_model u huM
    rw [hindex, hup, htime] at htm
    linarith
  exact havoid u hquad hu (congrArg spacePart hup)

/-! ## The band datum in chart-avoidance form -/

/-- **Cut-and-avoid data for one saddle band.**

The record `SaddleBandTransport` in the shape the geometry actually produces
it: the two compact-core memberships are replaced by the statement that the two
marked after subarcs avoid the open chart of their level.  The remaining fields
after `cut₃_ne_ends` are the context of the point of use, supplied verbatim by
the hypotheses of `ProductionMorseSaddleBandScaleInputs`. -/
structure SaddleChartAvoidBand {n : ℕ} {C : FramedLevelCobordism n}
    {center : EuclideanSpace ℝ (Fin (n + 2))}
    (M : StandardMorseEventAt (n := n) C center)
    (ρ eps dbefore dafter : ℝ)
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    {tbefore tafter : ℝ}
    (hbefore : sliceRegular C.G tbefore) (hafter : sliceRegular C.G tafter)
    (Vbefore : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore))
    (Vafter : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter))
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) where
  cut₀ : I
  cut₁ : I
  cut₂ : I
  cut₃ : I
  cut₀_ne : cut₀ ≠ cut₁
  cut₀_ne_ends : ¬(cut₀ = 0 ∧ cut₁ = 1)
  cut₁_ne_ends : ¬(cut₀ = 1 ∧ cut₁ = 0)
  cut₂_ne : cut₂ ≠ cut₃
  cut₂_ne_ends : ¬(cut₂ = 0 ∧ cut₃ = 1)
  cut₃_ne_ends : ¬(cut₂ = 1 ∧ cut₃ = 0)
  /-- The first marked after subarc avoids every open chart point of its
  level. -/
  avoid₁ : ∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
    morseQuadratic .saddle (u 0, u 1) = dafter → ‖u‖ < ρ →
    spacePart (M.param u) ≠
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
        (Set.Icc.convexComb cut₀ cut₁ q)
  /-- The second marked after subarc avoids every open chart point of its
  level. -/
  avoid₂ : ∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
    morseQuadratic .saddle (u 0, u 1) = dafter → ‖u‖ < ρ →
    spacePart (M.param u) ≠
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
        (Set.Icc.convexComb cut₂ cut₃ q)
  /-- Crossing the whole slab, the first subarc lands on the first before
  component. -/
  branch₁ : Vbefore.orbitPoint O₁ ∈ Vbefore.orbit
    (transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
      cut₀ cut₁ (dbefore - dafter) 0)
  /-- Crossing the whole slab, the second subarc lands on the second before
  component. -/
  branch₂ : Vbefore.orbitPoint O₂ ∈ Vbefore.orbit
    (transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
      cut₂ cut₃ (dbefore - dafter) 0)
  -- context supplied by the point of use
  hindex : M.index = .saddle
  hρM : ρ < M.radius
  htbefore : tbefore = tcoord center + dbefore
  htafter : tafter = tcoord center + dafter
  hdbefore : |dbefore| ≤ R.safeTime
  hdafter : |dafter| ≤ R.safeTime
  hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
    dist v center < eps → C.G v = 0 →
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v
  hflow : ((R.base.bound : ℝ)) * |dafter| < eps / 2
  hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
    tcoord x = tafter → eps / 2 ≤ dist x center →
    ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d

namespace SaddleChartAvoidBand

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}
variable {ρ eps dbefore dafter : ℝ}
variable {R : CompactTimeTamedField C.toLevelCobordismData
  (criticalSliceExteriorCore C.toLevelCobordismData center
    (tcoord center) (eps / 2))}
variable {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore} {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
variable {Vafter : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **The marked subarcs are far from the centre.**  This is the whole metric
content of the reduction: chart avoidance plus the cover hypothesis put the
subarc outside the ball of radius `eps`, and `hflow` puts the threshold of
`SaddleBandTransport.ofFarArcs` strictly below `eps`. -/
theorem far_of_avoid
    (B : SaddleChartAvoidBand M ρ eps dbefore dafter R hbefore hafter
      Vbefore Vafter O₁ O₂ Ohat) {c₀ c₁ : I}
    (havoid : ∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
      morseQuadratic .saddle (u 0, u 1) = dafter → ‖u‖ < ρ →
      spacePart (M.param u) ≠
        (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
          (Set.Icc.convexComb c₀ c₁ q)) (q : I) :
    eps / 2 + (R.base.bound : ℝ) * |dafter| ≤
      dist ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
        c₀ c₁ q) center := by
  set x := (Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
    c₀ c₁ q with hx
  have hfib : C.G x = 0 :=
    sliceAmbientSubarc_mem_fiber
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat) c₀ c₁ q
  have hx' : x = cobSpaceTime
      ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
        (Set.Icc.convexComb c₀ c₁ q)) tafter := by
    rw [hx]
    rfl
  have htime : tcoord x = tcoord center + dafter := by
    calc
      tcoord x = tcoord (cobSpaceTime
          ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
            (Set.Icc.convexComb c₀ c₁ q)) tafter) := congrArg tcoord hx'
      _ = tafter := tcoord_spaceTime _ _
      _ = tcoord center + dafter := B.htafter
  have hspace : spacePart x =
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
        (Set.Icc.convexComb c₀ c₁ q) := by
    calc
      spacePart x = spacePart (cobSpaceTime
          ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
            (Set.Icc.convexComb c₀ c₁ q)) tafter) := congrArg spacePart hx'
      _ = _ := spacePart_spaceTime _ _
  have hdist : eps ≤ dist x center := by
    refine le_dist_center_of_saddleChart_avoid B.hindex B.hρM B.hcover hfib
      htime ?_
    intro u hquad hnorm
    rw [hspace]
    exact havoid q u hquad hnorm
  have hf := B.hflow
  linarith

/-- **The chart-avoidance band datum is a cut-and-flow band transport
datum.** -/
def toTransport
    (B : SaddleChartAvoidBand M ρ eps dbefore dafter R hbefore hafter
      Vbefore Vafter O₁ O₂ Ohat) :
    SaddleBandTransport R hbefore hafter Vbefore Vafter O₁ O₂ Ohat :=
  SaddleBandTransport.ofFarArcs dbefore dafter B.hdbefore B.hdafter
    B.htbefore B.htafter
    (fun x hfib htime hfar => by
      refine B.hunit x hfib htime hfar (-dafter) ?_
      rw [abs_neg]
      exact B.hdafter)
    B.cut₀ B.cut₁ B.cut₂ B.cut₃
    B.cut₀_ne B.cut₀_ne_ends B.cut₁_ne_ends
    B.cut₂_ne B.cut₂_ne_ends B.cut₃_ne_ends
    (B.far_of_avoid B.avoid₁) (B.far_of_avoid B.avoid₂)
    B.branch₁ B.branch₂

end SaddleChartAvoidBand

/-! ## The saddle residual in chart-avoidance form -/

/-- **The saddle residual with the metric core conditions removed.**

This is `ProductionMorseSaddleBandScaleInputs a` with `SaddleBandTransport`
replaced by `SaddleChartAvoidBand`: the two compact-core memberships have
become the two chart-avoidance statements, which is the form in which the
uniform exterior-cut theorems of `ProductionMorseSaddlePuncturedArcFlow`
produce them.  All the metric hypotheses of the band scale — `_heps`,
`_hsafe`, `_hflow`, `_hcover`, `_hunit` — are still *given*, and
`productionMorseSaddleBandScaleInputs_of_avoid` uses them to rebuild the
compact-core memberships. -/
abbrev ProductionMorseSaddleBandAvoidInputs (a : ℕ) :=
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
    (eps : ℝ) (_heps : 0 < eps)
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    (_hsafe : s ^ 2 ≤ R.safeTime)
    (_hflow : ((R.base.bound : ℝ)) * s ^ 2 < eps / 2)
    (_hcover : ∀ v : EuclideanSpace ℝ (Fin (a + 2 + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    (_hunit : ∀ x : EuclideanSpace ℝ (Fin (a + 2 + 2)), C.G x = 0 →
      (tcoord x = tcoord center - s ^ 2 ∨ tcoord x = tcoord center + s ^ 2) →
      eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime →
        tcoord (R.base.flow x d) = tcoord x + d)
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
      ∃ B : SaddleChartAvoidBand M ρ eps (-(s ^ 2)) (s ^ 2) R
            hregneg hregpos Vneg Vpos
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos),
        Nonempty
          (FullChartWindingLoop M B.toTransport.marking.ambientBandCurve)) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ B : SaddleChartAvoidBand M ρ eps (s ^ 2) (-(s ^ 2)) R
            hregpos hregneg Vpos Vneg
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg),
        Nonempty
          (FullChartWindingLoop M B.toTransport.marking.ambientBandCurve))

/-- **The chart-avoidance residual is the band-scale residual.** -/
theorem productionMorseSaddleBandScaleInputs_of_avoid {a : ℕ}
    (KB : ProductionMorseSaddleBandAvoidInputs a) :
    ProductionMorseSaddleBandScaleInputs a := by
  intro C center M T hindex hfull ρ s hρ hs hρrad hs0 hregneg hregpos
    Vneg Vpos eps heps R hsafe hflow hcover hunit hisol
  obtain ⟨hmerge, hsplit⟩ := KB T hindex hfull ρ s hρ hs hρrad hs0
    hregneg hregpos Vneg Vpos eps heps R hsafe hflow hcover hunit hisol
  constructor
  · intro hne heq
    obtain ⟨B, hW⟩ := hmerge hne heq
    exact ⟨B.toTransport, hW⟩
  · intro hne heq
    obtain ⟨B, hW⟩ := hsplit hne heq
    exact ⟨B.toTransport, hW⟩

/-- **The whole saddle side from chart-avoidance band data.** -/
theorem productionMorseSaddleSupplies_of_bandAvoid {a : ℕ}
    (KB : ProductionMorseSaddleBandAvoidInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_bandScale
    (productionMorseSaddleBandScaleInputs_of_avoid KB)

/-- **The chart points which a full-chart winding loop needs are supplied by
the band-scale cover.**  `chartWindingLoop_forces_core_chart_point` exhibits a
point of the compact core `criticalSliceExteriorCore … (eps / 2)` as a chart
point of parameter norm `< M.radius`; at the band's own scale `_hcover`
produces exactly such a parameter for every core point within `eps` of the
centre — with the stronger bound `‖u‖ < ρ`.  So the winding demand of the
reduced residual is not refutable by
`not_chartWindingLoop_of_chart_inside_ball`. -/
theorem exists_fullChart_param_of_mem_bandScaleCore {n : ℕ}
    {C : FramedLevelCobordism n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {M : StandardMorseEventAt (n := n) C center} {ρ eps : ℝ}
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ criticalSliceExteriorCore C.toLevelCobordismData center
      (tcoord center) (eps / 2))
    (hdist : dist x center < eps) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = x := by
  rw [mem_criticalSliceExteriorCore] at hx
  exact hcover x hdist hx.1

/-! ## Satisfiability of the avoidance clause

The three lemmas below are the promised check: the `cut`, `cut_ne` and `avoid`
fields of `SaddleChartAvoidBand` are exactly what the four-mark common-orbit
cyclic marking of `ProductionMorseSaddlePuncturedArcFlow` already provides for
a cut which is not one of the two local branch cuts. -/

namespace SimpleClosedOrbitParam.CyclicMarking

variable {m : ℕ} {X : FramedLevelSet m} {V : TamedField X}
variable {P : SimpleClosedOrbitParam X V} {k : ℕ}

theorem sortedMark_ne_one (A : P.CyclicMarking k) (i : Fin (k + 1)) :
    A.sortedMark i ≠ 1 :=
  A.mark_ne_one (A.sortedLabel i)

/-- **The four `SaddleBandTransport` cut conditions hold for two consecutive
sorted marks.** -/
theorem sortedMark_cut_conditions (A : P.CyclicMarking k) (i : Fin k) :
    A.sortedMark i.castSucc ≠ A.sortedMark i.succ ∧
      ¬(A.sortedMark i.castSucc = 0 ∧ A.sortedMark i.succ = 1) ∧
      ¬(A.sortedMark i.castSucc = 1 ∧ A.sortedMark i.succ = 0) := by
  refine ⟨ne_of_lt (A.sortedMark_strictMono Fin.castSucc_lt_succ), ?_, ?_⟩
  · rintro ⟨-, h⟩
    exact A.sortedMark_ne_one i.succ h
  · rintro ⟨h, -⟩
    exact A.sortedMark_ne_one i.castSucc h

/-- **The linear subarc between two consecutive sorted marks stays inside the
corresponding cyclic cut.**  This is what turns a cut-level exclusion into the
pointwise `avoid` field of `SaddleChartAvoidBand`. -/
theorem curve_convexComb_mem_cyclicCutRange (A : P.CyclicMarking k)
    (i : Fin k) (q : I) :
    P.curve (Set.Icc.convexComb (A.sortedMark i.castSucc)
        (A.sortedMark i.succ) q) ∈ A.cyclicCutRange i.castSucc := by
  rw [A.cyclicCutRange_castSucc i, A.range_adjacentSubpath i]
  have hle : A.sortedMark i.castSucc ≤ A.sortedMark i.succ :=
    (A.sortedMark_strictMono Fin.castSucc_lt_succ).le
  exact ⟨_, ⟨Set.Icc.le_convexComb hle q, Set.Icc.convexComb_le hle q⟩, rfl⟩

theorem curve_mem_cyclicCutRange_castSucc (A : P.CyclicMarking k) (i : Fin k)
    {t : I} (ht : t ∈ Set.Icc (A.sortedMark i.castSucc) (A.sortedMark i.succ)) :
    P.curve t ∈ A.cyclicCutRange i.castSucc := by
  rw [A.cyclicCutRange_castSucc i, A.range_adjacentSubpath i]
  exact ⟨t, ht, rfl⟩

theorem curve_mem_cyclicCutRange_last (A : P.CyclicMarking k) {t : I}
    (ht : t ∈ Set.Icc (A.sortedMark (Fin.last k)) 1 ∪
      Set.Icc 0 (A.sortedMark 0)) :
    P.curve t ∈ A.cyclicCutRange (Fin.last k) := by
  rw [A.cyclicCutRange_last, A.range_wrapSubpath]
  exact ⟨t, ht, rfl⟩

theorem sortedMark_last_le_one (A : P.CyclicMarking k) :
    A.sortedMark (Fin.last k) ≤ (1 : I) :=
  (A.sortedMark (Fin.last k)).property.2

theorem zero_le_sortedMark_zero (A : P.CyclicMarking k) :
    (0 : I) ≤ A.sortedMark 0 :=
  (A.sortedMark 0).property.1

/-- The linear subarc from the largest mark to the identified endpoint stays
inside the wrap cut. -/
theorem curve_convexComb_last_mem_cyclicCutRange (A : P.CyclicMarking k)
    (q : I) :
    P.curve (Set.Icc.convexComb (A.sortedMark (Fin.last k)) 1 q) ∈
      A.cyclicCutRange (Fin.last k) := by
  refine A.curve_mem_cyclicCutRange_last (Or.inl ⟨?_, ?_⟩)
  · exact Set.Icc.le_convexComb A.sortedMark_last_le_one q
  · exact Set.Icc.convexComb_le A.sortedMark_last_le_one q

theorem curve_sortedMark_castSucc_mem (A : P.CyclicMarking k) (i : Fin k) :
    P.curve (A.sortedMark i.castSucc) ∈ A.cyclicCutRange i.castSucc :=
  A.curve_mem_cyclicCutRange_castSucc i
    ⟨le_rfl, (A.sortedMark_strictMono Fin.castSucc_lt_succ).le⟩

theorem curve_sortedMark_succ_mem (A : P.CyclicMarking k) (i : Fin k) :
    P.curve (A.sortedMark i.succ) ∈ A.cyclicCutRange i.castSucc :=
  A.curve_mem_cyclicCutRange_castSucc i
    ⟨(A.sortedMark_strictMono Fin.castSucc_lt_succ).le, le_rfl⟩

theorem curve_sortedMark_last_mem_last (A : P.CyclicMarking k) :
    P.curve (A.sortedMark (Fin.last k)) ∈ A.cyclicCutRange (Fin.last k) :=
  A.curve_mem_cyclicCutRange_last (Or.inl ⟨le_rfl, A.sortedMark_last_le_one⟩)

theorem curve_sortedMark_zero_mem_last (A : P.CyclicMarking k) :
    P.curve (A.sortedMark 0) ∈ A.cyclicCutRange (Fin.last k) :=
  A.curve_mem_cyclicCutRange_last (Or.inr ⟨A.zero_le_sortedMark_zero, le_rfl⟩)

/-- **Two cyclic cuts of a four-marked orbit with disjoint ranges are not
cyclically adjacent.**  Consequently the complementary pair is either
`{0, 2}` or `{1, 3}` — in both cases a pair of cuts realisable by *affine*
subarcs of the intrinsic parametrization, which is what
`SaddleBandTransport` marks. -/
theorem exterior_pair_of_disjoint_cyclicCutRange (A : P.CyclicMarking 3)
    {i j : Fin 4}
    (hdisj : Disjoint (A.cyclicCutRange i) (A.cyclicCutRange j)) :
    ((0 : Fin 4) ≠ i ∧ (0 : Fin 4) ≠ j ∧
        (2 : Fin 4) ≠ i ∧ (2 : Fin 4) ≠ j) ∨
      ((1 : Fin 4) ≠ i ∧ (1 : Fin 4) ≠ j ∧
        (3 : Fin 4) ≠ i ∧ (3 : Fin 4) ≠ j) := by
  have hkey : ∀ x, x ∈ A.cyclicCutRange i → x ∈ A.cyclicCutRange j → False :=
    fun x h1 h2 => Set.disjoint_left.mp hdisj h1 h2
  have h0a := A.curve_sortedMark_castSucc_mem (0 : Fin 3)
  have h0b := A.curve_sortedMark_succ_mem (0 : Fin 3)
  have h1a := A.curve_sortedMark_castSucc_mem (1 : Fin 3)
  have h1b := A.curve_sortedMark_succ_mem (1 : Fin 3)
  have h2a := A.curve_sortedMark_castSucc_mem (2 : Fin 3)
  have h2b := A.curve_sortedMark_succ_mem (2 : Fin 3)
  have h3a := A.curve_sortedMark_last_mem_last
  have h3b := A.curve_sortedMark_zero_mem_last
  fin_cases i <;> fin_cases j
  · exact (hkey _ h0a h0a).elim
  · exact (hkey _ h0b h1a).elim
  · exact Or.inr ⟨by decide, by decide, by decide, by decide⟩
  · exact (hkey _ h0a h3b).elim
  · exact (hkey _ h1a h0b).elim
  · exact (hkey _ h1a h1a).elim
  · exact (hkey _ h1b h2a).elim
  · exact Or.inl ⟨by decide, by decide, by decide, by decide⟩
  · exact Or.inr ⟨by decide, by decide, by decide, by decide⟩
  · exact (hkey _ h2a h1b).elim
  · exact (hkey _ h2a h2a).elim
  · exact (hkey _ h2b h3a).elim
  · exact (hkey _ h3b h0a).elim
  · exact Or.inl ⟨by decide, by decide, by decide, by decide⟩
  · exact (hkey _ h3a h2b).elim
  · exact (hkey _ h3a h3a).elim

theorem sortedMark_last_ne_zero (A : P.CyclicMarking (k + 1)) :
    A.sortedMark (Fin.last (k + 1)) ≠ 0 := by
  intro h
  have hlt : A.sortedMark 0 < A.sortedMark (Fin.last (k + 1)) := by
    apply A.sortedMark_strictMono
    exact Fin.lt_last_iff_ne_last.mpr (by simp [Fin.ext_iff])
  rw [h] at hlt
  exact absurd hlt (not_lt_of_ge (A.zero_le_sortedMark_zero))

end SimpleClosedOrbitParam.CyclicMarking

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **The exterior cyclic cuts of the upper common orbit supply the `avoid`
field.**  Two of the four cuts of the four-mark common-orbit marking are the
two local branch segments; every subarc which stays inside one of the other two
avoids every open chart point of the upper level, which is verbatim the
`avoid₁` / `avoid₂` field of `SaddleChartAvoidBand` at `dafter = s ^ 2`. -/
theorem saddlePositiveCommonOrbit_avoid_of_mem_exteriorCut
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs0 : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (horbit : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
          hρrad hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
          hρrad hregpos Vpos) :
    ∃ i j : Fin 4, i ≠ j ∧ ∀ r : Fin 4, r ≠ i → r ≠ j →
      ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        y ∈ (T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs
          hρrad hregpos Vpos horbit).cyclicCutRange r →
        ∀ u : EuclideanSpace ℝ (Fin 2),
          morseQuadratic .saddle (u 0, u 1) = s ^ 2 → ‖u‖ < ρ →
          spacePart (M.param u) ≠ y := by
  obtain ⟨i, j, hij, -, -, hother⟩ :=
    T.saddlePositiveCommonOrbit_exists_uniformExteriorCuts hindex ρ s hρ hs0
      hs hρrad hregpos Vpos horbit
  refine ⟨i, j, hij, ?_⟩
  intro r hri hrj y hy u hquad hnorm hEq
  exact hother r hri hrj u hquad hnorm (hEq ▸ hy)

/-- The lower-level analogue, at `dafter = -(s ^ 2)`. -/
theorem saddleNegativeCommonOrbit_avoid_of_mem_exteriorCut
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs0 : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (horbit : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
          hρrad hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
          hρrad hregneg Vneg) :
    ∃ i j : Fin 4, i ≠ j ∧ ∀ r : Fin 4, r ≠ i → r ≠ j →
      ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        y ∈ (T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs
          hρrad hregneg Vneg horbit).cyclicCutRange r →
        ∀ u : EuclideanSpace ℝ (Fin 2),
          morseQuadratic .saddle (u 0, u 1) = -(s ^ 2) → ‖u‖ < ρ →
          spacePart (M.param u) ≠ y := by
  obtain ⟨i, j, hij, -, -, hother⟩ :=
    T.saddleNegativeCommonOrbit_exists_uniformExteriorCuts hindex ρ s hρ hs0
      hs hρrad hregneg Vneg horbit
  refine ⟨i, j, hij, ?_⟩
  intro r hri hrj y hy u hquad hnorm hEq
  exact hother r hri hrj u hquad hnorm (hEq ▸ hy)

/-- The intrinsic branch parametrization is the intrinsic parametrization of
the branch orbit index — the object `SaddleBandTransport` and
`SaddleChartAvoidBand` mark. -/
theorem saddlePositiveBranchOrbitParam_eq_intrinsic (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) (b : SaddleBranch) (ρ s : ℝ)
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos)) :
    T.saddlePositiveBranchOrbitParam hindex b ρ s hρ hs hρrad hregpos Vpos =
      Vpos.intrinsicSimpleClosedOrbitParam
        (T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad
          hregpos Vpos) := rfl

theorem saddleNegativeBranchOrbitParam_eq_intrinsic (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) (b : SaddleBranch) (ρ s : ℝ)
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg)) :
    T.saddleNegativeBranchOrbitParam hindex b ρ s hρ hs hρrad hregneg Vneg =
      Vneg.intrinsicSimpleClosedOrbitParam
        (T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad
          hregneg Vneg) := rfl

/-- **The cut and avoidance fields of `SaddleChartAvoidBand` are already
supplied by the geometry, on the upper side.**

The four chart-boundary ends of the common orbit split it into four cyclic
cuts; two of them are the two local branch segments, and those two are
disjoint, hence *not* cyclically adjacent
(`exterior_pair_of_disjoint_cyclicCutRange`).  So the complementary pair is
either `{0, 2}` or `{1, 3}` in the sorted enumeration, and in both cases the
two exterior cuts are affine subarcs of the intrinsic parametrization: the
first case marks `[m₀, m₁]` and `[m₂, m₃]`, the second marks `[m₁, m₂]` and
`[m₃, 1]`.  Both marked subarcs then avoid every open chart point of the upper
level by `saddlePositiveCommonOrbit_exists_uniformExteriorCuts`.

Consequently the only content genuinely left in
`ProductionMorseSaddleBandAvoidInputs` is the pair of branch identifications
together with the full-chart winding loop. -/
theorem saddlePositiveCommonOrbit_exists_avoidCuts
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs0 : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (horbit : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
          hρrad hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
          hρrad hregpos Vpos) :
    ∃ c₀ c₁ c₂ c₃ : I,
      c₀ ≠ c₁ ∧ ¬(c₀ = 0 ∧ c₁ = 1) ∧ ¬(c₀ = 1 ∧ c₁ = 0) ∧
      c₂ ≠ c₃ ∧ ¬(c₂ = 0 ∧ c₃ = 1) ∧ ¬(c₂ = 1 ∧ c₃ = 0) ∧
      (∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
        morseQuadratic .saddle (u 0, u 1) = s ^ 2 → ‖u‖ < ρ →
        spacePart (M.param u) ≠
          (Vpos.intrinsicSimpleClosedOrbitParam
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)).curve (Set.Icc.convexComb c₀ c₁ q)) ∧
      (∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
        morseQuadratic .saddle (u 0, u 1) = s ^ 2 → ‖u‖ < ρ →
        spacePart (M.param u) ≠
          (Vpos.intrinsicSimpleClosedOrbitParam
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)).curve (Set.Icc.convexComb c₂ c₃ q)) := by
  obtain ⟨i, j, hij, hi, hj, hother⟩ :=
    T.saddlePositiveCommonOrbit_exists_uniformExteriorCuts hindex ρ s hρ hs0
      hs hρrad hregpos Vpos horbit
  set A := T.saddlePositiveCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
    hregpos Vpos horbit with hA
  have hdisj : Disjoint (A.cyclicCutRange i) (A.cyclicCutRange j) := by
    rw [← hi, ← hj]
    exact T.saddlePositiveSpatialSegments_disjoint hindex ρ s hρ hs0 hs hρrad
  rcases A.exterior_pair_of_disjoint_cyclicCutRange hdisj with
    ⟨h0i, h0j, h2i, h2j⟩ | ⟨h1i, h1j, h3i, h3j⟩
  · refine ⟨A.sortedMark ((0 : Fin 3).castSucc),
      A.sortedMark ((0 : Fin 3).succ),
      A.sortedMark ((2 : Fin 3).castSucc),
      A.sortedMark ((2 : Fin 3).succ),
      (A.sortedMark_cut_conditions (0 : Fin 3)).1,
      (A.sortedMark_cut_conditions (0 : Fin 3)).2.1,
      (A.sortedMark_cut_conditions (0 : Fin 3)).2.2,
      (A.sortedMark_cut_conditions (2 : Fin 3)).1,
      (A.sortedMark_cut_conditions (2 : Fin 3)).2.1,
      (A.sortedMark_cut_conditions (2 : Fin 3)).2.2, ?_, ?_⟩
    · intro q u hquad hnorm hEq
      exact hother _ h0i h0j u hquad hnorm
        (hEq ▸ A.curve_convexComb_mem_cyclicCutRange (0 : Fin 3) q)
    · intro q u hquad hnorm hEq
      exact hother _ h2i h2j u hquad hnorm
        (hEq ▸ A.curve_convexComb_mem_cyclicCutRange (2 : Fin 3) q)
  · refine ⟨A.sortedMark ((1 : Fin 3).castSucc),
      A.sortedMark ((1 : Fin 3).succ),
      A.sortedMark (Fin.last 3), 1,
      (A.sortedMark_cut_conditions (1 : Fin 3)).1,
      (A.sortedMark_cut_conditions (1 : Fin 3)).2.1,
      (A.sortedMark_cut_conditions (1 : Fin 3)).2.2,
      A.sortedMark_ne_one (Fin.last 3), ?_, ?_, ?_, ?_⟩
    · rintro ⟨h, -⟩
      exact A.sortedMark_last_ne_zero h
    · rintro ⟨-, h⟩
      simp at h
    · intro q u hquad hnorm hEq
      exact hother _ h1i h1j u hquad hnorm
        (hEq ▸ A.curve_convexComb_mem_cyclicCutRange (1 : Fin 3) q)
    · intro q u hquad hnorm hEq
      exact hother _ h3i h3j u hquad hnorm
        (hEq ▸ A.curve_convexComb_last_mem_cyclicCutRange q)

/-- The lower-side analogue. -/
theorem saddleNegativeCommonOrbit_exists_avoidCuts
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs0 : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (horbit : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
          hρrad hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
          hρrad hregneg Vneg) :
    ∃ c₀ c₁ c₂ c₃ : I,
      c₀ ≠ c₁ ∧ ¬(c₀ = 0 ∧ c₁ = 1) ∧ ¬(c₀ = 1 ∧ c₁ = 0) ∧
      c₂ ≠ c₃ ∧ ¬(c₂ = 0 ∧ c₃ = 1) ∧ ¬(c₂ = 1 ∧ c₃ = 0) ∧
      (∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
        morseQuadratic .saddle (u 0, u 1) = -(s ^ 2) → ‖u‖ < ρ →
        spacePart (M.param u) ≠
          (Vneg.intrinsicSimpleClosedOrbitParam
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)).curve (Set.Icc.convexComb c₀ c₁ q)) ∧
      (∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
        morseQuadratic .saddle (u 0, u 1) = -(s ^ 2) → ‖u‖ < ρ →
        spacePart (M.param u) ≠
          (Vneg.intrinsicSimpleClosedOrbitParam
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)).curve (Set.Icc.convexComb c₂ c₃ q)) := by
  obtain ⟨i, j, hij, hi, hj, hother⟩ :=
    T.saddleNegativeCommonOrbit_exists_uniformExteriorCuts hindex ρ s hρ hs0
      hs hρrad hregneg Vneg horbit
  set A := T.saddleNegativeCommonOrbitCyclicMarking hindex ρ s hρ hs hρrad
    hregneg Vneg horbit with hA
  have hdisj : Disjoint (A.cyclicCutRange i) (A.cyclicCutRange j) := by
    rw [← hi, ← hj]
    exact T.saddleNegativeSpatialSegments_disjoint hindex ρ s hρ hs0 hs hρrad
  rcases A.exterior_pair_of_disjoint_cyclicCutRange hdisj with
    ⟨h0i, h0j, h2i, h2j⟩ | ⟨h1i, h1j, h3i, h3j⟩
  · refine ⟨A.sortedMark ((0 : Fin 3).castSucc),
      A.sortedMark ((0 : Fin 3).succ),
      A.sortedMark ((2 : Fin 3).castSucc),
      A.sortedMark ((2 : Fin 3).succ),
      (A.sortedMark_cut_conditions (0 : Fin 3)).1,
      (A.sortedMark_cut_conditions (0 : Fin 3)).2.1,
      (A.sortedMark_cut_conditions (0 : Fin 3)).2.2,
      (A.sortedMark_cut_conditions (2 : Fin 3)).1,
      (A.sortedMark_cut_conditions (2 : Fin 3)).2.1,
      (A.sortedMark_cut_conditions (2 : Fin 3)).2.2, ?_, ?_⟩
    · intro q u hquad hnorm hEq
      exact hother _ h0i h0j u hquad hnorm
        (hEq ▸ A.curve_convexComb_mem_cyclicCutRange (0 : Fin 3) q)
    · intro q u hquad hnorm hEq
      exact hother _ h2i h2j u hquad hnorm
        (hEq ▸ A.curve_convexComb_mem_cyclicCutRange (2 : Fin 3) q)
  · refine ⟨A.sortedMark ((1 : Fin 3).castSucc),
      A.sortedMark ((1 : Fin 3).succ),
      A.sortedMark (Fin.last 3), 1,
      (A.sortedMark_cut_conditions (1 : Fin 3)).1,
      (A.sortedMark_cut_conditions (1 : Fin 3)).2.1,
      (A.sortedMark_cut_conditions (1 : Fin 3)).2.2,
      A.sortedMark_ne_one (Fin.last 3), ?_, ?_, ?_, ?_⟩
    · rintro ⟨h, -⟩
      exact A.sortedMark_last_ne_zero h
    · rintro ⟨-, h⟩
      simp at h
    · intro q u hquad hnorm hEq
      exact hother _ h1i h1j u hquad hnorm
        (hEq ▸ A.curve_convexComb_mem_cyclicCutRange (1 : Fin 3) q)
    · intro q u hquad hnorm hEq
      exact hother _ h3i h3j u hquad hnorm
        (hEq ▸ A.curve_convexComb_last_mem_cyclicCutRange q)

end StandardMorseEventAt.EmbeddedShrink

/-! ## The saddle side -/

/-- **The saddle side of the production frontier, from one named residual.**

The residual `ProductionMorseSaddleBandAvoidInputs a` asks, on the side the
branch topology selects, for four cut parameters of the intrinsic after
parametrization together with

* the two chart-avoidance statements — supplied by
  `saddlePositiveCommonOrbit_exists_avoidCuts` /
  `saddleNegativeCommonOrbit_exists_avoidCuts`, which construct the cuts and
  prove the avoidance outright;
* the two branch identifications and one `FullChartWindingLoop` on the band
  boundary.

Everything metric — the compact-core memberships, the `coreTime` field, both
safety fields — is discharged here from `_hcover`, `_hflow`, `_hsafe` and
`_hunit` by `SaddleChartAvoidBand.toTransport`. -/
theorem productionMorseSaddleSupplies {a : ℕ}
    (KB : ProductionMorseSaddleBandAvoidInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_bandAvoid KB

end Submission
