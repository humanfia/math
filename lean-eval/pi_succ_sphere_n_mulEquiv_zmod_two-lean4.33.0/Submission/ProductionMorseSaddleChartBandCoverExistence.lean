import Submission.ProductionMorseSaddleOrbitArcParam
import Submission.ProductionMorseSaddleFullChartWinding

/-!
# The saddle band, built from cut-and-flow data alone

`ProductionMorseSaddleChartBandCoverAmbientInputs a` — the corrected saddle
residual of `ProductionMorseSaddleChartBandWindingExistence` — asks, on the
side the branch topology selects, for a `SaddleFlowBandMarking` together with
an ambient free homotopy of its band boundary loop to the chart circle.

The `SaddleFlowBandMarking` part of that demand was the blocked one.  Its
`coreArc` fields ask for a *pointwise* identity

`R.base.flow (coreArc q) dbefore =
  cobSpaceTime (before₁Param.curve (Set.Icc.convexComb c₀ c₁ q)) tbefore`,

so with intrinsic before-parametrizations it is an affine reparametrization
identity between two unrelated parametrizations of the same arc — which the
repository only ever establishes at the level of *ranges*
(`saddlePositiveCommonOrbit_exists_uniformExteriorCuts` and friends), and which
is not expected to hold.

`Submission.ProductionMorseSaddleOrbitArcParam` removes the obstruction: the
two before-parametrizations are *constructed from the transported arcs* by
`TamedField.arcClosedOrbitParam`, so both identities hold by construction and
the before cut parameters are `0` and `1/2`.

This file packages what is left as `SaddleBandTransport`, a record of purely
geometric cut-and-flow data on the after orbit:

* two flow times across the critical slab, safe for the compact core;
* the compact core sits at the time the before flow time reaches;
* four cut parameters on the intrinsic after parametrization, each marked pair
  distinct and not the pair of identified endpoints;
* the two backward flow images of the marked after subarcs lie in the compact
  core;
* those two transported arcs start on the two prescribed before-orbit
  components.

`SaddleBandTransport.marking` turns such a record into the required
`SaddleFlowBandMarking`, giving two chains.

The plain one keeps the ambient homotopy of the committed residual:

`ProductionMorseSaddleChartBandCoverArcInputs a`
  → `ProductionMorseSaddleChartBandCoverAmbientInputs a`
  → `ProductionMorseSaddleSupplies a`
(`productionMorseSaddleSupplies_of_chartBandCoverArc`).

The headline one replaces that homotopy by a winding number read in the *event*
chart, using the production event's full-radius smoothness and
`Submission.ProductionMorseSaddleFullChartWinding`:

`ProductionMorseSaddleChartBandCoverWindingInputs a`
  → `ProductionMorseSaddleTopologyFrameSupplies a`
  → `ProductionMorseSaddleSupplies a`
(`productionMorseSaddleSupplies_of_chartBandCoverWinding`).

Note that the winding form is legitimate only at the *event* radius
`M.radius`.  At the embedded radius `T.radius` it is refuted by
`not_chartWindingLoop_of_chart_inside_ball`, because `_hchart` puts that ball
strictly inside the excised ball while the compact core lies outside it; at
`M.radius` the very chart points the refutation asks for are exactly what
`_hcover` supplies — see
`exists_fullChart_param_of_mem_criticalSliceExteriorCore`.

## Satisfiability of the derivable fields

Two fields of `SaddleBandTransport` are not geometric at all at the point of
use, and are discharged here once and for all:

* `coreTime` — `coreTime_criticalSliceExteriorCore_merge` and `…_split` prove
  it for the compact core `criticalSliceExteriorCore C center (tcoord center) r`
  with the two chronological flow times `∓ s ^ 2`;
* `dbefore_safe`, `dafter_safe` — `|∓ s ^ 2| = s ^ 2 ≤ R.safeTime` is exactly
  the `_hsafe` hypothesis the residual is handed.

So the record only ever asks for the four cuts, the two core memberships and
the two branch identifications: the actual saddle band.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

variable {n : ℕ}

/-! ## The geometric band datum -/

/-- **Cut-and-flow data for one saddle band.**

On the side selected by the branch topology, the band is described entirely on
the *after* orbit: four cut parameters of its intrinsic once-around
parametrization mark two subarcs, and the critical-slab flow carries them back
onto the two before-orbit components.  The two before parametrizations are not
part of the data — they are built from the transported arcs. -/
structure SaddleBandTransport {C : LevelCobordismData n}
    {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (R : CompactTimeTamedField C K) {tbefore tafter : ℝ}
    (hbefore : sliceRegular C.G tbefore) (hafter : sliceRegular C.G tafter)
    (Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore))
    (Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter))
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) where
  /-- Flow time from the compact core down to the before slice. -/
  dbefore : ℝ
  /-- Flow time from the compact core up to the after slice. -/
  dafter : ℝ
  dbefore_safe : |dbefore| ≤ R.safeTime
  dafter_safe : |dafter| ≤ R.safeTime
  /-- The compact core lies on the slice which the before flow time reaches. -/
  coreTime : ∀ x ∈ K, tcoord x + dbefore = tbefore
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
  /-- The first marked after subarc flows back into the compact core. -/
  core₁ : ∀ q : I, R.base.flow
    ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
      cut₀ cut₁ q) (-dafter) ∈ K
  /-- The second marked after subarc flows back into the compact core. -/
  core₂ : ∀ q : I, R.base.flow
    ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
      cut₂ cut₃ q) (-dafter) ∈ K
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

namespace SaddleBandTransport

variable {C : LevelCobordismData n} {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
variable {R : CompactTimeTamedField C K} {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore}
variable {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField (SlabTamedField.sliceFLSAt C tbefore hbefore)}
variable {Vafter : TamedField (SlabTamedField.sliceFLSAt C tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **The saddle band marking of a cut-and-flow datum.**  The after
parametrization is the intrinsic one; the two before parametrizations are the
loops closed off from the two transported arcs, so both `coreArc` transport
identities hold by construction. -/
def marking
    (D : SaddleBandTransport R hbefore hafter Vbefore Vafter O₁ O₂ Ohat) :
    SaddleFlowBandMarking R hbefore hafter Vbefore Vafter O₁ O₂ Ohat :=
  SaddleFlowBandMarking.ofAfterArcsFreeBefore D.dbefore D.dafter
    D.dbefore_safe D.dafter_safe
    (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
    (Vafter.orbitPoint_mem_orbit_intrinsicParam Ohat)
    D.cut₀ D.cut₁ D.cut₂ D.cut₃ D.core₁ D.core₂ D.coreTime
    (injective_curve_convexComb _ D.cut₀_ne D.cut₀_ne_ends D.cut₁_ne_ends)
    (injective_curve_convexComb _ D.cut₂_ne D.cut₂_ne_ends D.cut₃_ne_ends)
    D.branch₁ D.branch₂

end SaddleBandTransport

/-! ## The derivable fields at the chronological point of use -/

/-- **The compact core of a critical slice sits at the critical time.**  This
discharges the `coreTime` field on the merge side, where the before slice is
the one below the event and the before flow time is `-(s ^ 2)`. -/
theorem coreTime_criticalSliceExteriorCore_merge (C : LevelCobordismData n)
    (center : EuclideanSpace ℝ (Fin (n + 2))) (r s : ℝ) :
    ∀ x ∈ criticalSliceExteriorCore C center (tcoord center) r,
      tcoord x + -(s ^ 2) = tcoord center - s ^ 2 := by
  intro x hx
  rw [mem_criticalSliceExteriorCore] at hx
  rw [hx.2.1]
  ring

/-- The same on the split side, where the before slice is the one above the
event and the before flow time is `s ^ 2`. -/
theorem coreTime_criticalSliceExteriorCore_split (C : LevelCobordismData n)
    (center : EuclideanSpace ℝ (Fin (n + 2))) (r s : ℝ) :
    ∀ x ∈ criticalSliceExteriorCore C center (tcoord center) r,
      tcoord x + s ^ 2 = tcoord center + s ^ 2 := by
  intro x hx
  rw [mem_criticalSliceExteriorCore] at hx
  rw [hx.2.1]

theorem abs_neg_sq_le_safeTime {C : LevelCobordismData n}
    {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (R : CompactTimeTamedField C K) {s : ℝ} (hsafe : s ^ 2 ≤ R.safeTime) :
    |(-(s ^ 2) : ℝ)| ≤ R.safeTime := by
  rw [abs_neg, abs_of_nonneg (sq_nonneg s)]
  exact hsafe

theorem abs_sq_le_safeTime {C : LevelCobordismData n}
    {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (R : CompactTimeTamedField C K) {s : ℝ} (hsafe : s ^ 2 ≤ R.safeTime) :
    |(s ^ 2 : ℝ)| ≤ R.safeTime := by
  rw [abs_of_nonneg (sq_nonneg s)]
  exact hsafe

/-! ## Checking the branch fields against the chart -/

/-- `orbitPoint O ∈ orbit x` is just `x ∈ O`. -/
theorem orbitPoint_mem_orbit_of_mem {X : FramedLevelSet n} {V : TamedField X}
    {O : V.OrbitIndex} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (O : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    V.orbitPoint O ∈ V.orbit x := by
  rw [V.orbitPoint_orbit O] at hx
  rw [V.orbit_eq_of_mem hx]
  exact V.mem_orbit_self _

/-- **The `branch` fields of `SaddleBandTransport`, read in the chart.**  If the
transported arc starts at a chart point on the prescribed hyperbola branch of
the lower slice, it starts on the prescribed before-orbit component. -/
theorem orbitPoint_saddleNegativeBranch_mem_orbit
    {C : FramedLevelCobordism n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {M : StandardMorseEventAt (n := n) C center} (T : M.EmbeddedShrink)
    (Hs : M.FullRadiusSmooth) (hindex : M.index = .saddle)
    (b : SaddleBranch) (ρ s : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (hquad : morseQuadratic .saddle (u 0, u 1) = -(s ^ 2))
    (hsign : 0 < signedBranch b (u 1))
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hu : ‖u‖ < M.radius)
    (hreg : sliceRegular C.G (tcoord center - s ^ 2))
    (V : TamedField (T.saddleNegativeSlice s hreg))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x = spacePart (M.param u)) :
    V.orbitPoint (T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad
        hreg V) ∈ V.orbit x := by
  apply orbitPoint_mem_orbit_of_mem
  rw [hx, T.saddleNegativeBranchOrbitIndex_coe]
  exact T.saddleNegativeParam_mem_branch_orbit_full Hs hindex b ρ s u hquad
    hsign hρ hs hu (hρrad.trans_le T.radius_le) hreg V

/-- The same on the upper slice. -/
theorem orbitPoint_saddlePositiveBranch_mem_orbit
    {C : FramedLevelCobordism n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {M : StandardMorseEventAt (n := n) C center} (T : M.EmbeddedShrink)
    (Hs : M.FullRadiusSmooth) (hindex : M.index = .saddle)
    (b : SaddleBranch) (ρ s : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (hquad : morseQuadratic .saddle (u 0, u 1) = s ^ 2)
    (hsign : 0 < signedBranch b (u 0))
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hu : ‖u‖ < M.radius)
    (hreg : sliceRegular C.G (tcoord center + s ^ 2))
    (V : TamedField (T.saddlePositiveSlice s hreg))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x = spacePart (M.param u)) :
    V.orbitPoint (T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad
        hreg V) ∈ V.orbit x := by
  apply orbitPoint_mem_orbit_of_mem
  rw [hx, T.saddlePositiveBranchOrbitIndex_coe]
  exact T.saddlePositiveParam_mem_branch_orbit_full Hs hindex b ρ s u hquad
    hsign hρ hs hu (hρrad.trans_le T.radius_le) hreg V

/-! ## Why the winding form is available at the full chart radius -/

/-- **The compact-core points which a chart winding loop needs are supplied by
the complete cover.**  `chartWindingLoop_forces_core_chart_point` shows that
any once-around chart reading of the band boundary exhibits a compact-core
point as a chart point.  At the embedded radius `T.radius` that is impossible
(`not_chartWindingLoop_of_chart_inside_ball`).  At the event radius `M.radius`
it is exactly what `_hcover` provides, for every core point within the
complete-cover ball. -/
theorem exists_fullChart_param_of_mem_criticalSliceExteriorCore
    {C : FramedLevelCobordism n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {M : StandardMorseEventAt (n := n) C center} {r : ℝ}
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < 2 * r → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < M.radius ∧ M.param u = v)
    {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ criticalSliceExteriorCore C.toLevelCobordismData center
      (tcoord center) r)
    (hdist : dist x center < 2 * r) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < M.radius ∧ M.param u = x := by
  rw [mem_criticalSliceExteriorCore] at hx
  exact hcover x hdist hx.1

/-! ## The remaining saddle residual, in cut-and-flow form -/

/-- **The saddle residual with the band marking replaced by cut-and-flow
data.**  This is `ProductionMorseSaddleChartBandCoverAmbientInputs a` with the
only blocked component — the existence of a `SaddleFlowBandMarking` on the
three actual branch orbits — replaced by the geometric record
`SaddleBandTransport`, whose before-orbit parametrizations are constructed
rather than prescribed.

Concretely, on the side the branch topology selects one has to supply

* four cut parameters on the intrinsic after parametrization, each marked pair
  distinct and not the pair of identified endpoints;
* that the critical-slab flow carries the two marked subarcs backwards into
  the compact core of the critical slice;
* that carrying them all the way across the slab lands them on the two
  prescribed before components;

together with the ambient free homotopy of the resulting band boundary loop to
the chart circle through spatially regular points.  The two flow times, their
safety and the `coreTime` field are supplied by the chronological data — see
`coreTime_criticalSliceExteriorCore_merge`, `…_split`, `abs_neg_sq_le_safeTime`
and `abs_sq_le_safeTime`. -/
abbrev ProductionMorseSaddleChartBandCoverArcInputs (a : ℕ) :=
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
      ∃ (D : SaddleBandTransport R hregneg hregpos Vneg Vpos
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos))
        (H : ContinuousMap.Homotopy D.marking.ambientBandCurve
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
      ∃ (D : SaddleBandTransport R hregpos hregneg Vpos Vneg
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg))
        (H : ContinuousMap.Homotopy D.marking.ambientBandCurve
          (T.definiteCircleCurve ρ hρ hρrad)),
        (∀ q, Function.Surjective (spatialDeriv C.G (H q))) ∧
          ∀ w : I, H (w, 0) = H (w, 1))

/-- **The cut-and-flow residual implies the corrected ambient one.**  Forget
which cut-and-flow datum realizes the marking. -/
theorem productionMorseSaddleChartBandCoverAmbientInputs_of_coverArc
    {a : ℕ} (KB : ProductionMorseSaddleChartBandCoverArcInputs a) :
    ProductionMorseSaddleChartBandCoverAmbientInputs a := by
  intro C center Mev T hindex ρ s hρ hs hρrad hs0 hregneg hregpos Vneg Vpos
    r hr R hsafe hcover hchart hflow
  obtain ⟨hmerge, hsplit⟩ :=
    KB T hindex ρ s hρ hs hρrad hs0 hregneg hregpos Vneg Vpos r hr R hsafe
      hcover hchart hflow
  refine ⟨fun hne heq => ?_, fun hne heq => ?_⟩
  · obtain ⟨D, H, hregH, hcl⟩ := hmerge hne heq
    exact ⟨D.marking, H, hregH, hcl⟩
  · obtain ⟨D, H, hregH, hcl⟩ := hsplit hne heq
    exact ⟨D.marking, H, hregH, hcl⟩

/-- **The whole saddle side from cut-and-flow band data plus one ambient
homotopy.** -/
theorem productionMorseSaddleSupplies_of_chartBandCoverArc
    {a : ℕ} (KB : ProductionMorseSaddleChartBandCoverArcInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_chartBandCoverAmbient
    (productionMorseSaddleChartBandCoverAmbientInputs_of_coverArc KB)

/-! ## The headline residual: cut-and-flow data plus one winding number -/

/-- **The saddle residual in cut-and-flow winding form.**

This is the sharpest form reached here.  Compared with
`ProductionMorseSaddleChartBandCoverArcInputs` two things change.

* The `SaddleFlowBandMarking` has already been replaced by the geometric
  record `SaddleBandTransport` — four cuts on the intrinsic after
  parametrization, two compact-core memberships, two branch identifications.
* The ambient free homotopy has been replaced by a `FullChartWindingLoop`: the
  band boundary loop read in the *event* chart of radius `M.radius`, missing
  the saddle centre, with canonical angle increment exactly `2 π`.  This is
  legitimate here — and not at the embedded radius `T.radius`, where
  `not_chartWindingLoop_of_chart_inside_ball` refutes it — because the residual
  is handed the production event's full-radius smoothness, and because
  `_hcover` places the whole zero fiber within distance `2 * r` of the centre
  inside the parameter ball of radius `M.radius`.

So what is asked for is: four cut parameters, two core memberships, two branch
identifications, a chart reading of the band boundary, and one integer. -/
abbrev ProductionMorseSaddleChartBandCoverWindingInputs (a : ℕ) :=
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

/-- **The cut-and-flow winding residual closes the saddle topology frame
supply.**  The chart, the level scale, the compact core and the four
quantitative chronological facts are all instantiated exactly as in
`productionMorseSaddleTopologyFrameSupplies_of_chartBandCoverAmbient`; the
extra full-radius smoothness is
`ValueSeparatedSignedMorsePackage.chronologicalEventFullRadiusSmooth`. -/
theorem productionMorseSaddleTopologyFrameSupplies_of_chartBandCoverWinding
    {a : ℕ} (KB : ProductionMorseSaddleChartBandCoverWindingInputs a) :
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

/-- **The whole saddle side from cut-and-flow band data and one winding
number.** -/
theorem productionMorseSaddleSupplies_of_chartBandCoverWinding
    {a : ℕ} (KB : ProductionMorseSaddleChartBandCoverWindingInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily
    (productionMorseSaddlePairingFamily a)
    (productionMorseSaddleTopologyFrameSupplies_of_chartBandCoverWinding KB)

end Submission
