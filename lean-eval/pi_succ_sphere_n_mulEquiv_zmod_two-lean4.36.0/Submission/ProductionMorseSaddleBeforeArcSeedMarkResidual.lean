import Submission.ProductionMorseSaddleBeforeArcCutDichotomy

/-!
# The saddle side from one chart-boundary end per component

`ProductionMorseSaddleBeforeArcMarkResidual` reduced the whole saddle side to
the two **mark** memberships

> **both** chart-boundary ends of each before branch at radius
> `chronologicalSaddleEndpointParamRadius` lie on that component's transported
> exterior cut.

This file halves that: the residual `SaddleBandBefore*ArcSeedMarks` asks only
for the end labelled `.negative`, and

```
ProductionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs a →
  ProductionMorseSaddleSupplies a
```

closes the saddle side, hence the whole project, from it.  The converse
`productionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs_of_marks` is proved
too, so the two residuals are *equivalent*.

Two ingredients make the reduction work.

* **Both endpoints of a transported exterior cut are interior points of the
  local branch segment** at that radius: on the segment and different from the
  two chart-boundary ends.  For the base point `F.before₁Param.curve 0` this
  is `beforeArcBase_interior_merge`; the same argument at
  `F.before₁Param.curve halfI` uses the *second* connector clause of
  `Rebased*BandProvenance` and is `beforeArcPoint_interior_merge` below.
* `SimpleClosedOrbitParam.CyclicMarking.marks_mem_range_of_one_mark`: an
  embedded arc on a circle whose two endpoints are interior points of a cyclic
  cut is one of the two arcs determined by its endpoints; the arc inside the
  cut misses both marks, so an arc hitting *one* mark is the other one and
  hits both.

`marks_mem_range_of_escape` records the parallel criterion: an arc with one
point *off* the cut also carries both marks.  Either criterion suffices;
the seed form is used for the residual because it is literally a conjunct of
the residual it replaces.

## Status of the residual

`chronologicalSaddleBeforeArcBandPart` (in
`ProductionMorseSaddleBeforeArcSatisfiability`) already proves, with no
hypotheses at all, everything the residual below asks for except the two seed
clauses: the distinct labels `e₁ ≠ e₂`, the full `Rebased*BandProvenance`,
and `SaddleBandBeforeCutsPinned`.  The residual is that band-existence theorem
with one extra conjunct per component, and each conjunct is a *single*
membership taken verbatim from `SaddleBandBefore*ArcMarks`.

## What the remaining conjunct needs, and why it is not a rearrangement

Write `rho` for `chronologicalSaddleBoundaryRadius`, `rho'` for
`chronologicalSaddleEndpointParamRadius` and `s` for `bandCaptureScale`.  The
following pieces of the natural route *are* available.

* The `rho'`-boundary ends are far from the centre: they are chart points of
  parameter norm `rho' > rho`, so
  `le_dist_of_saddleNegativeBranchOrbit_not_mem_segment` (at the boundary
  radius) puts them at distance at least `bandCoverRadius` from the centre,
  and `bandCaptureScale_flowDistance_lt` makes the whole complementary cyclic
  cut at radius `rho` safe for the slab flow.
* Consequently `orbitIndex_eq_of_slabFlowFamily` together with
  `flowedNegativeBoundaryEnd_mem_positiveBranchOrbit` places the forward slab
  flow of a `rho'`-boundary end on the after component `Ohat`, which
  `Rebased*BandProvenance` decomposes as `seg⁻ ∪ A₁ ∪ seg⁺ ∪ A₂`; and the
  flowed end misses `A₂` because its backward flow is `psi₂ ⊆ O₂`, disjoint
  from `O₁`.

What is missing is the exclusion of `seg±`, i.e. a **chart reading of the
flowed `rho'`-boundary end**.  Every chart reading in the development comes
from `ChronologicalSaddleEndpointLocalFiberCover`, whose four balls are
centred at the *critical* boundary ends `saddleCriticalBoundaryEnd p rho`,
and `bandCaptureScale` is chosen small only relative to those recovery
margins (`bandCaptureScale_positive_close`, `…_negative_close`).  Since
`chronologicalSaddleEndpointParamRadius = (rho + T.radius) / 2` is *not*
close to `rho`, the `rho'`-boundary ends lie outside all four recovery balls,
so no capture applies to them; and `le_dist_of_cover_of_norm_eq` rules out
replacing the capture by a metric comparison of the chart image with
`bandCoverRadius`.  The residual therefore asks for a genuinely new local
surjectivity of the event chart (or a new smallness condition on the band
scale), not for a rearrangement of what is already proved.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## Escape of a transported exterior cut from its local branch segment -/

namespace StandardMorseEventAt.EmbeddedShrink

section Escapes

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}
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

/-- **The escape condition of a merge-side band.**  Neither transported
exterior cut is contained in its component's local branch segment at radius
`ρ`. -/
def SaddleBandBeforeNegativeArcEscapes
    (T : M.EmbeddedShrink) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (e₁ e₂ : SaddleBranch)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  (∃ q : I, halfArc F.before₁Param q ∉
      Set.range (T.saddleNegativeSpatialSegment e₁ ρ s hρ hs hρrad)) ∧
    (∃ q : I, halfArc F.before₂Param q ∉
      Set.range (T.saddleNegativeSpatialSegment e₂ ρ s hρ hs hρrad))

/-- **The escape condition of a split-side band.** -/
def SaddleBandBeforePositiveArcEscapes
    (T : M.EmbeddedShrink) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (e₁ e₂ : SaddleBranch)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  (∃ q : I, halfArc F.before₁Param q ∉
      Set.range (T.saddlePositiveSpatialSegment e₁ ρ s hρ hs hρrad)) ∧
    (∃ q : I, halfArc F.before₂Param q ∉
      Set.range (T.saddlePositiveSpatialSegment e₂ ρ s hρ hs hρrad))

/-- **The seed-mark condition of a merge-side band.**  This is
`SaddleBandBeforeNegativeArcMarks` with the universally quantified end label
`e` fixed to `.negative`: only *one* of the two chart-boundary ends of each
before branch is asked to lie on that component's transported exterior
cut. -/
def SaddleBandBeforeNegativeArcSeedMarks
    (T : M.EmbeddedShrink) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (e₁ e₂ : SaddleBranch)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  spacePart (M.saddleNegativeBoundaryEnd e₁ .negative ρ s) ∈
      Set.range (halfArc F.before₁Param) ∧
    spacePart (M.saddleNegativeBoundaryEnd e₂ .negative ρ s) ∈
      Set.range (halfArc F.before₂Param)

/-- **The seed-mark condition of a split-side band.** -/
def SaddleBandBeforePositiveArcSeedMarks
    (T : M.EmbeddedShrink) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (e₁ e₂ : SaddleBranch)
    (F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    Prop :=
  spacePart (M.saddlePositiveBoundaryEnd e₁ .negative ρ s) ∈
      Set.range (halfArc F.before₁Param) ∧
    spacePart (M.saddlePositiveBoundaryEnd e₂ .negative ρ s) ∈
      Set.range (halfArc F.before₂Param)

/-- **The seed-mark condition is exactly half of the mark condition.** -/
theorem saddleBandBeforeNegativeArcSeedMarks_of_marks
    (T : M.EmbeddedShrink) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (e₁ e₂ : SaddleBranch)
    {F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat}
    (h : T.SaddleBandBeforeNegativeArcMarks hρ hs hρrad e₁ e₂ F) :
    T.SaddleBandBeforeNegativeArcSeedMarks hρ hs hρrad e₁ e₂ F :=
  ⟨h.1 .negative, h.2 .negative⟩

/-- **The split-side counterpart.** -/
theorem saddleBandBeforePositiveArcSeedMarks_of_marks
    (T : M.EmbeddedShrink) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (e₁ e₂ : SaddleBranch)
    {F : SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat}
    (h : T.SaddleBandBeforePositiveArcMarks hρ hs hρrad e₁ e₂ F) :
    T.SaddleBandBeforePositiveArcSeedMarks hρ hs hρrad e₁ e₂ F :=
  ⟨h.1 .negative, h.2 .negative⟩

end Escapes

/-! ## The two marks of an escaping arc -/

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **An escaping arc on a negative branch component carries both
chart-boundary ends.** -/
theorem saddleNegativeArcMarks_of_escape
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center - s ^ 2))
    (V : TamedField (T.saddleNegativeSlice s hreg))
    (P : SimpleClosedOrbitParam (T.saddleNegativeSlice s hreg) V)
    (hP : V.orbitPoint (T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs
        hρrad hreg V) ∈ V.orbit P.p)
    (hstart : P.curve 0 ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad))
    (hend : P.curve halfI ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad))
    (hesc : ∃ q : I, halfArc P q ∉
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad)) :
    ∀ e : SaddleBranch,
      spacePart (M.saddleNegativeBoundaryEnd b e ρ s) ∈
        Set.range (halfArc P) := by
  classical
  set O := T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V
    with hO
  set A := T.saddleNegativeBranchCyclicMarking hindex b ρ s hρ hs hρrad hreg V
    with hA
  have horbitEq : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      V.orbit P.p := by
    rw [V.orbitPoint_orbit O, V.orbit_eq_of_mem hP]
  have hbase : (T.saddleNegativeBranchOrbitParam hindex b ρ s hρ hs hρrad
      hreg V).p = V.orbitPoint O := rfl
  have horbitBase : V.orbit
      (T.saddleNegativeBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p =
      V.orbit P.p := by
    rw [hbase, ← V.orbitPoint_orbit O, horbitEq]
  have hgamma : ∀ u : I, halfArc P u ∈ V.orbit
      (T.saddleNegativeBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p := by
    intro u
    rw [horbitBase]
    exact P.curve_mem_orbit _
  have hinj : Function.Injective (halfArc P) := injective_halfArc P
  have hcut := T.saddleNegativeBranch_localSegment_range_eq_cut hindex b ρ s
    hρ hs hρrad hreg V
  have h0 : halfArc P 0 ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad) := by
    rw [halfArc_zero]; exact hstart
  have h1 : halfArc P 1 ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad) := by
    rw [halfArc_apply, Set.Icc.convexComb_one]; exact hend
  have hmain := A.marks_mem_range_of_escape (halfArc P) hgamma hinj hcut h0 h1
    hesc
  have hpoint : ∀ i : Fin 2, A.point i =
      spacePart (M.saddleNegativeBoundaryEnd b (saddleBranchOfFinTwo i) ρ s) :=
    fun _ => rfl
  intro e
  cases e with
  | negative =>
      have h := hmain 0
      rw [hpoint 0, saddleBranchOfFinTwo_zero] at h
      exact h
  | positive =>
      have h := hmain 1
      rw [hpoint 1, saddleBranchOfFinTwo_one] at h
      exact h

/-- **An escaping arc on a positive branch component carries both
chart-boundary ends.** -/
theorem saddlePositiveArcMarks_of_escape
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center + s ^ 2))
    (V : TamedField (T.saddlePositiveSlice s hreg))
    (P : SimpleClosedOrbitParam (T.saddlePositiveSlice s hreg) V)
    (hP : V.orbitPoint (T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs
        hρrad hreg V) ∈ V.orbit P.p)
    (hstart : P.curve 0 ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad))
    (hend : P.curve halfI ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad))
    (hesc : ∃ q : I, halfArc P q ∉
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad)) :
    ∀ e : SaddleBranch,
      spacePart (M.saddlePositiveBoundaryEnd b e ρ s) ∈
        Set.range (halfArc P) := by
  classical
  set O := T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V
    with hO
  set A := T.saddlePositiveBranchCyclicMarking hindex b ρ s hρ hs hρrad hreg V
    with hA
  have horbitEq : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      V.orbit P.p := by
    rw [V.orbitPoint_orbit O, V.orbit_eq_of_mem hP]
  have hbase : (T.saddlePositiveBranchOrbitParam hindex b ρ s hρ hs hρrad
      hreg V).p = V.orbitPoint O := rfl
  have horbitBase : V.orbit
      (T.saddlePositiveBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p =
      V.orbit P.p := by
    rw [hbase, ← V.orbitPoint_orbit O, horbitEq]
  have hgamma : ∀ u : I, halfArc P u ∈ V.orbit
      (T.saddlePositiveBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p := by
    intro u
    rw [horbitBase]
    exact P.curve_mem_orbit _
  have hinj : Function.Injective (halfArc P) := injective_halfArc P
  have hcut := T.saddlePositiveBranch_localSegment_range_eq_cut hindex b ρ s
    hρ hs hρrad hreg V
  have h0 : halfArc P 0 ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad) := by
    rw [halfArc_zero]; exact hstart
  have h1 : halfArc P 1 ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad) := by
    rw [halfArc_apply, Set.Icc.convexComb_one]; exact hend
  have hmain := A.marks_mem_range_of_escape (halfArc P) hgamma hinj hcut h0 h1
    hesc
  have hpoint : ∀ i : Fin 2, A.point i =
      spacePart (M.saddlePositiveBoundaryEnd b (saddleBranchOfFinTwo i) ρ s) :=
    fun _ => rfl
  intro e
  cases e with
  | negative =>
      have h := hmain 0
      rw [hpoint 0, saddleBranchOfFinTwo_zero] at h
      exact h
  | positive =>
      have h := hmain 1
      rw [hpoint 1, saddleBranchOfFinTwo_one] at h
      exact h

/-- **An arc on a negative branch component which carries one chart-boundary
end carries both.**  The two endpoints of the arc are interior points of the
local branch segment: on it, and distinct from the two chart-boundary
ends. -/
theorem saddleNegativeArcMarks_of_seed
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center - s ^ 2))
    (V : TamedField (T.saddleNegativeSlice s hreg))
    (P : SimpleClosedOrbitParam (T.saddleNegativeSlice s hreg) V)
    (hP : V.orbitPoint (T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs
        hρrad hreg V) ∈ V.orbit P.p)
    (hstart : P.curve 0 ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad))
    (hend : P.curve halfI ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad))
    (hstartne : ∀ e : SaddleBranch,
      P.curve 0 ≠ spacePart (M.saddleNegativeBoundaryEnd b e ρ s))
    (hendne : ∀ e : SaddleBranch,
      P.curve halfI ≠ spacePart (M.saddleNegativeBoundaryEnd b e ρ s))
    (hseed : spacePart (M.saddleNegativeBoundaryEnd b .negative ρ s) ∈
      Set.range (halfArc P)) :
    ∀ e : SaddleBranch,
      spacePart (M.saddleNegativeBoundaryEnd b e ρ s) ∈
        Set.range (halfArc P) := by
  classical
  set O := T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V
    with hO
  set A := T.saddleNegativeBranchCyclicMarking hindex b ρ s hρ hs hρrad hreg V
    with hA
  have horbitEq : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      V.orbit P.p := by
    rw [V.orbitPoint_orbit O, V.orbit_eq_of_mem hP]
  have hbase : (T.saddleNegativeBranchOrbitParam hindex b ρ s hρ hs hρrad
      hreg V).p = V.orbitPoint O := rfl
  have horbitBase : V.orbit
      (T.saddleNegativeBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p =
      V.orbit P.p := by
    rw [hbase, ← V.orbitPoint_orbit O, horbitEq]
  have hgamma : ∀ u : I, halfArc P u ∈ V.orbit
      (T.saddleNegativeBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p := by
    intro u
    rw [horbitBase]
    exact P.curve_mem_orbit _
  have hinj : Function.Injective (halfArc P) := injective_halfArc P
  have hcut := T.saddleNegativeBranch_localSegment_range_eq_cut hindex b ρ s
    hρ hs hρrad hreg V
  have hpoint : ∀ i : Fin 2, A.point i =
      spacePart (M.saddleNegativeBoundaryEnd b (saddleBranchOfFinTwo i) ρ s) :=
    fun _ => rfl
  have h0 : halfArc P 0 ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad) := by
    rw [halfArc_zero]; exact hstart
  have h1 : halfArc P 1 ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad) := by
    rw [halfArc_apply, Set.Icc.convexComb_one]; exact hend
  have hs0 : ∀ l : Fin 2, halfArc P 0 ≠ A.point l := by
    intro l
    rw [halfArc_zero, hpoint l]
    exact hstartne _
  have hs1 : ∀ l : Fin 2, halfArc P 1 ≠ A.point l := by
    intro l
    rw [halfArc_apply, Set.Icc.convexComb_one, hpoint l]
    exact hendne _
  have hseed' : A.point 0 ∈ Set.range (halfArc P) := by
    rw [hpoint 0, saddleBranchOfFinTwo_zero]
    exact hseed
  have hmain := A.marks_mem_range_of_one_mark (halfArc P) hgamma hinj hcut h0 h1
    hs0 hs1 hseed'
  intro e
  cases e with
  | negative =>
      have h := hmain 0
      rw [hpoint 0, saddleBranchOfFinTwo_zero] at h
      exact h
  | positive =>
      have h := hmain 1
      rw [hpoint 1, saddleBranchOfFinTwo_one] at h
      exact h

/-- **The positive-slice counterpart.** -/
theorem saddlePositiveArcMarks_of_seed
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center + s ^ 2))
    (V : TamedField (T.saddlePositiveSlice s hreg))
    (P : SimpleClosedOrbitParam (T.saddlePositiveSlice s hreg) V)
    (hP : V.orbitPoint (T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs
        hρrad hreg V) ∈ V.orbit P.p)
    (hstart : P.curve 0 ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad))
    (hend : P.curve halfI ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad))
    (hstartne : ∀ e : SaddleBranch,
      P.curve 0 ≠ spacePart (M.saddlePositiveBoundaryEnd b e ρ s))
    (hendne : ∀ e : SaddleBranch,
      P.curve halfI ≠ spacePart (M.saddlePositiveBoundaryEnd b e ρ s))
    (hseed : spacePart (M.saddlePositiveBoundaryEnd b .negative ρ s) ∈
      Set.range (halfArc P)) :
    ∀ e : SaddleBranch,
      spacePart (M.saddlePositiveBoundaryEnd b e ρ s) ∈
        Set.range (halfArc P) := by
  classical
  set O := T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V
    with hO
  set A := T.saddlePositiveBranchCyclicMarking hindex b ρ s hρ hs hρrad hreg V
    with hA
  have horbitEq : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      V.orbit P.p := by
    rw [V.orbitPoint_orbit O, V.orbit_eq_of_mem hP]
  have hbase : (T.saddlePositiveBranchOrbitParam hindex b ρ s hρ hs hρrad
      hreg V).p = V.orbitPoint O := rfl
  have horbitBase : V.orbit
      (T.saddlePositiveBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p =
      V.orbit P.p := by
    rw [hbase, ← V.orbitPoint_orbit O, horbitEq]
  have hgamma : ∀ u : I, halfArc P u ∈ V.orbit
      (T.saddlePositiveBranchOrbitParam hindex b ρ s hρ hs hρrad hreg V).p := by
    intro u
    rw [horbitBase]
    exact P.curve_mem_orbit _
  have hinj : Function.Injective (halfArc P) := injective_halfArc P
  have hcut := T.saddlePositiveBranch_localSegment_range_eq_cut hindex b ρ s
    hρ hs hρrad hreg V
  have hpoint : ∀ i : Fin 2, A.point i =
      spacePart (M.saddlePositiveBoundaryEnd b (saddleBranchOfFinTwo i) ρ s) :=
    fun _ => rfl
  have h0 : halfArc P 0 ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad) := by
    rw [halfArc_zero]; exact hstart
  have h1 : halfArc P 1 ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad) := by
    rw [halfArc_apply, Set.Icc.convexComb_one]; exact hend
  have hs0 : ∀ l : Fin 2, halfArc P 0 ≠ A.point l := by
    intro l
    rw [halfArc_zero, hpoint l]
    exact hstartne _
  have hs1 : ∀ l : Fin 2, halfArc P 1 ≠ A.point l := by
    intro l
    rw [halfArc_apply, Set.Icc.convexComb_one, hpoint l]
    exact hendne _
  have hseed' : A.point 0 ∈ Set.range (halfArc P) := by
    rw [hpoint 0, saddleBranchOfFinTwo_zero]
    exact hseed
  have hmain := A.marks_mem_range_of_one_mark (halfArc P) hgamma hinj hcut h0 h1
    hs0 hs1 hseed'
  intro e
  cases e with
  | negative =>
      have h := hmain 0
      rw [hpoint 0, saddleBranchOfFinTwo_zero] at h
      exact h
  | positive =>
      have h := hmain 1
      rw [hpoint 1, saddleBranchOfFinTwo_one] at h
      exact h

end StandardMorseEventAt.EmbeddedShrink

/-! ## Interiority of an arbitrary connector base point -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **Any point of a merge-side transported exterior cut which is the twice
flowed image of a marked upper chart-boundary end is an interior point of its
own local branch segment.**  This is `beforeArcBase_interior_merge` with the
base point replaced by an arbitrary point `y` of the component. -/
theorem beforeArcPoint_interior_merge
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (Vneg : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
        (D.bandCaptureScale t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (hne : (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg ≠
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg)
    (e : SaddleBranch) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (horb : y ∈ (((D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex hindex e
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vneg : Vneg.OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (p : SaddleBranch × SaddleBranch)
    {arc0 : EuclideanSpace ℝ (Fin (n + 2))}
    (harcK : arc0 ∈ criticalSliceExteriorCore
      D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventCenter t ht)
      (tcoord (D.position.eventCenter t ht)) (D.bandCoverRadius t ht / 2))
    (hsrc : arc0 = (D.bandTimeField t ht).base.flow
      ((D.position.eventModel t ht).saddlePositiveBoundaryEnd p.1 p.2
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      (-(D.bandCaptureScale t ht ^ 2)))
    (hflow : (D.bandTimeField t ht).base.flow arc0
        (-(D.bandCaptureScale t ht ^ 2)) =
      cobSpaceTime y (D.shortBeforeTimeAt t ht (D.bandCaptureScale t ht))) :
    y ∈ Set.range ((D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeSpatialSegment e
      (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
        (D.bandCaptureScale_lt_window t ht))
      (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)) ∧
    ∀ e' : SaddleBranch, y ≠ spacePart
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd e e'
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)) := by
  obtain ⟨u, hu, hup⟩ := D.exists_paramCapture_positiveEnd t ht hindex p harcK
    hsrc (by rw [abs_neg, abs_of_nonneg (sq_nonneg _)])
  refine D.mem_segment_and_ne_boundaryEnd_of_paramCapture_negative t ht hindex
    Vneg hne e hu ?_ horb
  rw [hup, hflow]
  rfl

/-- **The split-side counterpart.** -/
theorem beforeArcPoint_interior_split
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (Vpos : TamedField
      ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
        (D.bandCaptureScale t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))))
    (hne : (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos ≠
      (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos)
    (e : SaddleBranch) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (horb : y ∈ (((D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex hindex e
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)
        (D.chronologicalSaddleEndpointParamRadius_pos t ht)
        (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht))
        (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht (D.bandCaptureScale_pos t ht)
          (D.bandCaptureScale_lt_window t ht)) Vpos : Vpos.OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (p : SaddleBranch × SaddleBranch)
    {arc0 : EuclideanSpace ℝ (Fin (n + 2))}
    (harcK : arc0 ∈ criticalSliceExteriorCore
      D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventCenter t ht)
      (tcoord (D.position.eventCenter t ht)) (D.bandCoverRadius t ht / 2))
    (hsrc : arc0 = (D.bandTimeField t ht).base.flow
      ((D.position.eventModel t ht).saddleNegativeBoundaryEnd p.2 p.1
        (D.chronologicalSaddleBoundaryRadius t ht) (D.bandCaptureScale t ht))
      (-(-(D.bandCaptureScale t ht ^ 2))))
    (hflow : (D.bandTimeField t ht).base.flow arc0
        (D.bandCaptureScale t ht ^ 2) =
      cobSpaceTime y (D.shortAfterTimeAt t ht (D.bandCaptureScale t ht))) :
    y ∈ Set.range ((D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveSpatialSegment e
      (D.chronologicalSaddleEndpointParamRadius t ht)
      (D.bandCaptureScale t ht)
      (D.chronologicalSaddleEndpointParamRadius_pos t ht)
      (D.shortScale_sq_lt_endpointParam_sq t ht (D.bandCaptureScale_pos t ht)
        (D.bandCaptureScale_lt_window t ht))
      (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)) ∧
    ∀ e' : SaddleBranch, y ≠ spacePart
      ((D.position.eventModel t ht).saddlePositiveBoundaryEnd e e'
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht)) := by
  obtain ⟨u, hu, hup⟩ := D.exists_paramCapture_negativeEnd t ht hindex p harcK
    hsrc (by rw [abs_of_nonneg (sq_nonneg _)])
  refine D.mem_segment_and_ne_boundaryEnd_of_paramCapture_positive t ht hindex
    Vpos hne e hu ?_ horb
  rw [hup, hflow]
  rfl

/-! ## The escape residual -/

def ChronologicalSaddleBeforeArcSeedMarkBandTwoRadius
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
            SaddleBandBeforeCutsPinned F ∧
            (D.chronologicalEventEmbeddedShrink t
                ht).SaddleBandBeforeNegativeArcSeedMarks
              (D.chronologicalSaddleEndpointParamRadius_pos t ht)
              (D.shortScale_sq_lt_endpointParam_sq t ht
                (D.bandCaptureScale_pos t ht)
                (D.bandCaptureScale_lt_window t ht))
              (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
              e₁ e₂ F) ∧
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
            SaddleBandBeforeCutsPinned F ∧
            (D.chronologicalEventEmbeddedShrink t
                ht).SaddleBandBeforePositiveArcSeedMarks
              (D.chronologicalSaddleEndpointParamRadius_pos t ht)
              (D.shortScale_sq_lt_endpointParam_sq t ht
                (D.bandCaptureScale_pos t ht)
                (D.bandCaptureScale_lt_window t ht))
              (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht)
              e₁ e₂ F)

end ValueSeparatedSignedMorsePackage

/-- The escape residual as a dimension-uniform family. -/
abbrev ProductionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)} {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle),
    D.ChronologicalSaddleBeforeArcSeedMarkBandTwoRadius t ht hindex

/-- **The seed-mark residual implies the mark residual.** -/
theorem productionMorseSaddleBeforeArcMarkTwoRadiusInputs_of_seedMarks {a : ℕ}
    (KE : ProductionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs a) :
    ProductionMorseSaddleBeforeArcMarkTwoRadiusInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos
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
  constructor
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hseed⟩ :=
      (KE C D t ht hindex Vneg Vpos).1 h1 h2
    have hpc := hprov
    obtain ⟨hd, -, -, -, -, -, hc₁₀, hc₁₁, hc₂₀, hc₂₁⟩ := hpc
    obtain ⟨p₁₀, hp₁₀⟩ := hc₁₀
    obtain ⟨p₁₁, hp₁₁⟩ := hc₁₁
    obtain ⟨p₂₀, hp₂₀⟩ := hc₂₀
    obtain ⟨p₂₁, hp₂₁⟩ := hc₂₁
    have hidxN := (D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex_radius_le hindex .negative hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    have hidxP := (D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex_radius_le hindex .positive hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    have hne' : (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg ≠
      (D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg := by
      intro hEq
      exact h1 (by rw [hidxN, hidxP, hEq])
    have hOrb : ∀ (P : SimpleClosedOrbitParam
          ((D.chronologicalEventEmbeddedShrink t ht).saddleNegativeSlice
            (D.bandCaptureScale t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw)) Vneg)
        (O : Vneg.OrbitIndex) (c : I),
        Vneg.orbitPoint O ∈ Vneg.orbit P.p → P.curve c ∈ (O : Set _) := by
      intro P O c hO
      rw [Vneg.orbitPoint_orbit O, Vneg.orbit_eq_of_mem hO]
      exact P.curve_mem_orbit c
    have hidx₁ := (D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex_radius_le hindex e₁ hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    have hstep₁ : Vneg.orbitPoint ((D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex e₁
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg) ∈
        Vneg.orbit F.before₁Param.p := by
      rw [← congrArg Vneg.orbitPoint hidx₁]
      exact F.before₁Param_orbit
    have hidx₂ := (D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeBranchOrbitIndex_radius_le hindex e₂ hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    have hstep₂ : Vneg.orbitPoint ((D.chronologicalEventEmbeddedShrink t
          ht).saddleNegativeBranchOrbitIndex hindex e₂
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg) ∈
        Vneg.orbit F.before₂Param.p := by
      rw [← congrArg Vneg.orbitPoint hidx₂]
      exact F.before₂Param_orbit
    have hflow₁₀ : (D.bandTimeField t ht).base.flow (F.coreArc₁ 0)
        (-(D.bandCaptureScale t ht ^ 2)) = cobSpaceTime (F.before₁Param.curve 0)
          (D.shortBeforeTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₁_before 0
      rw [Set.Icc.convexComb_zero, hpin.1] at h
      rw [← hd]
      exact h
    have hflow₁₁ : (D.bandTimeField t ht).base.flow (F.coreArc₁ 1)
        (-(D.bandCaptureScale t ht ^ 2)) =
        cobSpaceTime (F.before₁Param.curve halfI)
          (D.shortBeforeTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₁_before 1
      rw [Set.Icc.convexComb_one, hpin.2.1] at h
      rw [← hd]
      exact h
    have hflow₂₀ : (D.bandTimeField t ht).base.flow (F.coreArc₂ 0)
        (-(D.bandCaptureScale t ht ^ 2)) = cobSpaceTime (F.before₂Param.curve 0)
          (D.shortBeforeTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₂_before 0
      rw [Set.Icc.convexComb_zero, hpin.2.2.1] at h
      rw [← hd]
      exact h
    have hflow₂₁ : (D.bandTimeField t ht).base.flow (F.coreArc₂ 1)
        (-(D.bandCaptureScale t ht ^ 2)) =
        cobSpaceTime (F.before₂Param.curve halfI)
          (D.shortBeforeTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₂_before 1
      rw [Set.Icc.convexComb_one, hpin.2.2.2] at h
      rw [← hd]
      exact h
    have hbase₁₀ := D.beforeArcPoint_interior_merge t ht hindex Vneg hne' e₁
      (hOrb F.before₁Param _ 0 hstep₁) p₁₀ (F.coreArc₁_mem 0) hp₁₀ hflow₁₀
    have hbase₁₁ := D.beforeArcPoint_interior_merge t ht hindex Vneg hne' e₁
      (hOrb F.before₁Param _ halfI hstep₁) p₁₁ (F.coreArc₁_mem 1) hp₁₁ hflow₁₁
    have hbase₂₀ := D.beforeArcPoint_interior_merge t ht hindex Vneg hne' e₂
      (hOrb F.before₂Param _ 0 hstep₂) p₂₀ (F.coreArc₂_mem 0) hp₂₀ hflow₂₀
    have hbase₂₁ := D.beforeArcPoint_interior_merge t ht hindex Vneg hne' e₂
      (hOrb F.before₂Param _ halfI hstep₂) p₂₁ (F.coreArc₂_mem 1) hp₂₁ hflow₂₁
    have hmark₁ := (D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeArcMarks_of_seed hindex e₁ hρ' hs' hρ'rad
      (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg F.before₁Param hstep₁
      hbase₁₀.1 hbase₁₁.1 hbase₁₀.2 hbase₁₁.2 hseed.1
    have hmark₂ := (D.chronologicalEventEmbeddedShrink t
        ht).saddleNegativeArcMarks_of_seed hindex e₂ hρ' hs' hρ'rad
      (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg F.before₂Param hstep₂
      hbase₂₀.1 hbase₂₁.1 hbase₂₀.2 hbase₂₁.2 hseed.2
    exact ⟨e₁, e₂, hlab, F, hprov, hpin, hmark₁, hmark₂⟩
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hseed⟩ :=
      (KE C D t ht hindex Vneg Vpos).2 h1 h2
    have hpc := hprov
    obtain ⟨hd, -, -, -, -, -, hc₁₀, hc₁₁, hc₂₀, hc₂₁⟩ := hpc
    obtain ⟨p₁₀, hp₁₀⟩ := hc₁₀
    obtain ⟨p₁₁, hp₁₁⟩ := hc₁₁
    obtain ⟨p₂₀, hp₂₀⟩ := hc₂₀
    obtain ⟨p₂₁, hp₂₁⟩ := hc₂₁
    have hidxN := (D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex_radius_le hindex .negative hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    have hidxP := (D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex_radius_le hindex .positive hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    have hne' : (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .negative
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortAfterTimeAt_regular t ht hb hbw) Vpos ≠
      (D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex .positive
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortAfterTimeAt_regular t ht hb hbw) Vpos := by
      intro hEq
      exact h1 (by rw [hidxN, hidxP, hEq])
    have hOrb : ∀ (P : SimpleClosedOrbitParam
          ((D.chronologicalEventEmbeddedShrink t ht).saddlePositiveSlice
            (D.bandCaptureScale t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw)) Vpos)
        (O : Vpos.OrbitIndex) (c : I),
        Vpos.orbitPoint O ∈ Vpos.orbit P.p → P.curve c ∈ (O : Set _) := by
      intro P O c hO
      rw [Vpos.orbitPoint_orbit O, Vpos.orbit_eq_of_mem hO]
      exact P.curve_mem_orbit c
    have hidx₁ := (D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex_radius_le hindex e₁ hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    have hstep₁ : Vpos.orbitPoint ((D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex e₁
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortAfterTimeAt_regular t ht hb hbw) Vpos) ∈
        Vpos.orbit F.before₁Param.p := by
      rw [← congrArg Vpos.orbitPoint hidx₁]
      exact F.before₁Param_orbit
    have hidx₂ := (D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveBranchOrbitIndex_radius_le hindex e₂ hs0
      hρ hs hρrad hρ' hs' hρ'rad hle (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    have hstep₂ : Vpos.orbitPoint ((D.chronologicalEventEmbeddedShrink t
          ht).saddlePositiveBranchOrbitIndex hindex e₂
        (D.chronologicalSaddleEndpointParamRadius t ht)
        (D.bandCaptureScale t ht) hρ' hs' hρ'rad (D.shortAfterTimeAt_regular t ht hb hbw) Vpos) ∈
        Vpos.orbit F.before₂Param.p := by
      rw [← congrArg Vpos.orbitPoint hidx₂]
      exact F.before₂Param_orbit
    have hflow₁₀ : (D.bandTimeField t ht).base.flow (F.coreArc₁ 0)
        (D.bandCaptureScale t ht ^ 2) = cobSpaceTime (F.before₁Param.curve 0)
          (D.shortAfterTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₁_before 0
      rw [Set.Icc.convexComb_zero, hpin.1] at h
      rw [← hd]
      exact h
    have hflow₁₁ : (D.bandTimeField t ht).base.flow (F.coreArc₁ 1)
        (D.bandCaptureScale t ht ^ 2) =
        cobSpaceTime (F.before₁Param.curve halfI)
          (D.shortAfterTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₁_before 1
      rw [Set.Icc.convexComb_one, hpin.2.1] at h
      rw [← hd]
      exact h
    have hflow₂₀ : (D.bandTimeField t ht).base.flow (F.coreArc₂ 0)
        (D.bandCaptureScale t ht ^ 2) = cobSpaceTime (F.before₂Param.curve 0)
          (D.shortAfterTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₂_before 0
      rw [Set.Icc.convexComb_zero, hpin.2.2.1] at h
      rw [← hd]
      exact h
    have hflow₂₁ : (D.bandTimeField t ht).base.flow (F.coreArc₂ 1)
        (D.bandCaptureScale t ht ^ 2) =
        cobSpaceTime (F.before₂Param.curve halfI)
          (D.shortAfterTimeAt t ht (D.bandCaptureScale t ht)) := by
      have h := F.coreArc₂_before 1
      rw [Set.Icc.convexComb_one, hpin.2.2.2] at h
      rw [← hd]
      exact h
    have hbase₁₀ := D.beforeArcPoint_interior_split t ht hindex Vpos hne' e₁
      (hOrb F.before₁Param _ 0 hstep₁) p₁₀ (F.coreArc₁_mem 0) hp₁₀ hflow₁₀
    have hbase₁₁ := D.beforeArcPoint_interior_split t ht hindex Vpos hne' e₁
      (hOrb F.before₁Param _ halfI hstep₁) p₁₁ (F.coreArc₁_mem 1) hp₁₁ hflow₁₁
    have hbase₂₀ := D.beforeArcPoint_interior_split t ht hindex Vpos hne' e₂
      (hOrb F.before₂Param _ 0 hstep₂) p₂₀ (F.coreArc₂_mem 0) hp₂₀ hflow₂₀
    have hbase₂₁ := D.beforeArcPoint_interior_split t ht hindex Vpos hne' e₂
      (hOrb F.before₂Param _ halfI hstep₂) p₂₁ (F.coreArc₂_mem 1) hp₂₁ hflow₂₁
    have hmark₁ := (D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveArcMarks_of_seed hindex e₁ hρ' hs' hρ'rad
      (D.shortAfterTimeAt_regular t ht hb hbw) Vpos F.before₁Param hstep₁
      hbase₁₀.1 hbase₁₁.1 hbase₁₀.2 hbase₁₁.2 hseed.1
    have hmark₂ := (D.chronologicalEventEmbeddedShrink t
        ht).saddlePositiveArcMarks_of_seed hindex e₂ hρ' hs' hρ'rad
      (D.shortAfterTimeAt_regular t ht hb hbw) Vpos F.before₂Param hstep₂
      hbase₂₀.1 hbase₂₁.1 hbase₂₀.2 hbase₂₁.2 hseed.2
    exact ⟨e₁, e₂, hlab, F, hprov, hpin, hmark₁, hmark₂⟩

/-- **The satisfiability check: the seed-mark residual is literally half of
the mark residual.**

Every conjunct of the seed residual is a conjunct of
`ProductionMorseSaddleBeforeArcMarkTwoRadiusInputs`, so the new residual is
implied by the one it replaces; with
`productionMorseSaddleBeforeArcMarkTwoRadiusInputs_of_seedMarks` the two are
*equivalent*.  In particular nothing has been added: the residual is neither
stronger than the committed one nor refutable by anything that does not also
refute it. -/
theorem productionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs_of_marks
    {a : ℕ} (KM : ProductionMorseSaddleBeforeArcMarkTwoRadiusInputs a) :
    ProductionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs a := by
  intro X Y S T C D t ht hindex Vneg Vpos
  constructor
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hmark⟩ :=
      (KM C D t ht hindex Vneg Vpos).1 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov, hpin, hmark.1 .negative, hmark.2 .negative⟩
  · intro h1 h2
    obtain ⟨e₁, e₂, hlab, F, hprov, hpin, hmark⟩ :=
      (KM C D t ht hindex Vneg Vpos).2 h1 h2
    exact ⟨e₁, e₂, hlab, F, hprov, hpin, hmark.1 .negative, hmark.2 .negative⟩

/-- **The whole saddle side from the seed-mark residual alone.** -/
theorem productionMorseSaddleSupplies_of_beforeArcSeedMarks {a : ℕ}
    (KE : ProductionMorseSaddleBeforeArcSeedMarkTwoRadiusInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_beforeArcMarks
    (productionMorseSaddleBeforeArcMarkTwoRadiusInputs_of_seedMarks KE)

end Submission
