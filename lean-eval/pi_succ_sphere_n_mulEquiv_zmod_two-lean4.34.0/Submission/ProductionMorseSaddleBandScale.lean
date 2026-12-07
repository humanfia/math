import Submission.ProductionMorseSaddleShortScaleTransport
import Submission.ProductionMorseSaddleBandFinal

/-!
# The saddle band at its own scale

`ProductionMorseSaddleBandFinal` pins the core radius of the saddle band
residual to `M.fiberCoverRadius / 2`, the value the committed capstone
`productionMorseSaddleTopologyFrameSupplies_of_chartBandCoverWinding` happens to
instantiate.  That repairs the falsity of the free-radius form, but it leaves a
quantitative mismatch: the only tool which places an orbit arc *away* from the
event centre is `saddlePositiveCommonOrbit_exists_uniformExteriorCuts` together
with a fiber cover at chart-parameter radius `ρ`, and the ambient radius that
cover returns (`eventModel_covers_fiber_within_morseRadius`) has no provable
relation to the opaque `Exists.choose` that is `M.fiberCoverRadius`.

This file removes the mismatch by letting the band choose its own scale, exactly
as `chronologicalSaddleRecovery_positiveArc` lets the exterior *arc* choose its
own scale:

* `eventExteriorSlabCore` / `eventCriticalExteriorTimeFieldAt` — the event slab
  outside a ball of *arbitrary* positive radius, and its compact time field,
  restricted to the critical slice;
* `bandScale` — a level scale small enough for that field's safe time and for
  its flow displacement bound;
* `ProductionMorseSaddleBandScaleInputs` — the residual, stated at a cover
  radius `ε` with the core at `ε / 2`, so that the admissible cut window
  `[ε / 2 + bound * s ^ 2, ε)` is nonempty and its lower end is *below* the
  radius `ε` outside which the uniform exterior cuts already lie;
* `productionMorseSaddleTopologyFrameSupplies_of_bandScale` — the capstone,
  which transports the resulting three-orbit frame splice from the band's own
  slices back to the fixed chronological window slices along
  `ProductionMorseSaddleShortScaleTransport`.

## Why the window is now the right size

At the instantiation point `ε` is the ambient radius returned by
`eventModel_covers_fiber_within_morseRadius` for chart-parameter radius
`ρ = chronologicalSaddleBoundaryRadius`.  So:

* every zero-fiber point within `ε` of the centre is `M.param u` with
  `‖u‖ < ρ`, hence — by
  `saddlePositiveCommonOrbit_exists_uniformExteriorCuts` — is *not* on either of
  the two exterior cyclic cuts of the four-mark chart-boundary marking.  The two
  exterior cuts therefore lie at distance `≥ ε` from the centre;
* `_hflow` gives `bound * s ^ 2 < ε / 2`, so `SaddleBandTransport.ofFarArcs`
  accepts any arc at distance `≥ ε / 2 + bound * s ^ 2`, which `ε` beats;
* the two *complementary* subarcs are the two local branch segments, which are
  literally `M.param` images of parameter norm `ρ < M.radius`, so they carry
  their own chart reading for the `FullChartWindingLoop`.

Large `ε` does not produce a spurious counterexample: `_hcover` at a large
radius says the whole local zero fiber is the injective chart image of a disc of
parameter radius `ρ`, which no closed orbit component can be, so the hypotheses
become inconsistent rather than the conclusion false.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-! ## The event slab outside a ball of arbitrary radius -/

/-- The whole event slab outside a ball of arbitrary positive radius around the
event centre.  Unlike the critical-slice core it contains the two adjacent
regular slices, so one compact time field controls the crossing. -/
def eventExteriorSlabCore (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) (q : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  slabFiber D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after ∩
    {v | q ≤ dist v (D.position.eventCenter t ht)}

theorem isCompact_eventExteriorSlabCore
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) (q : ℝ) :
    IsCompact (D.eventExteriorSlabCore t ht q) := by
  apply (isCompact_slabFiber
    D.signedOutput.cobordism.toLevelCobordismData
    (D.position.eventBracket t ht).before
    (D.position.eventBracket t ht).after).inter_right
  exact isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem eventExteriorSlabCore_subset_slabRegularSet
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {q : ℝ} (hq : 0 < q) :
    D.eventExteriorSlabCore t ht q ⊆
      slabRegularSet D.signedOutput.cobordism.G := by
  intro v hv
  rw [eventExteriorSlabCore] at hv
  have hspatial : Surjective
      (spatialDeriv D.signedOutput.cobordism.G v) := by
    by_contra hnot
    have hcritical : v ∈ timeCritical D.signedOutput.cobordism.G :=
      ⟨hv.1.1, hnot⟩
    have hvc : v = D.position.eventCenter t ht :=
      (D.position.eventBracket t ht).isolates v hcritical hv.1.2
    have hdist : q ≤ dist v (D.position.eventCenter t ht) := hv.2
    rw [hvc, dist_self] at hdist
    exact (not_lt_of_ge hdist) hq
  exact mem_slabRegularSet_of_spatial_surjective
    (D.signedOutput.cobordism.regular v hv.1.1) hspatial

/-- The compact time field on the event slab outside a ball of arbitrary
positive radius. -/
def eventExteriorSlabTimeField (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {q : ℝ} (hq : 0 < q) :
    CompactTimeTamedField D.signedOutput.cobordism.toLevelCobordismData
      (D.eventExteriorSlabCore t ht q) :=
  (exists_compactTimeTamedField
    D.signedOutput.cobordism.toLevelCobordismData
    (D.isCompact_eventExteriorSlabCore t ht q)
    (D.eventExteriorSlabCore_subset_slabRegularSet t ht hq)).some

theorem criticalSliceExteriorCore_subset_eventExteriorSlabCore
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) (q : ℝ) :
    criticalSliceExteriorCore D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventCenter t ht)
        (tcoord (D.position.eventCenter t ht)) q ⊆
      D.eventExteriorSlabCore t ht q := by
  intro v hv
  rw [mem_criticalSliceExteriorCore] at hv
  refine ⟨⟨hv.1, ?_⟩, hv.2.2⟩
  show tcoord v ∈ Icc (D.position.eventBracket t ht).before
    (D.position.eventBracket t ht).after
  rw [hv.2.1]
  exact ⟨(D.position.eventBracket t ht).before_lt.le,
    (D.position.eventBracket t ht).lt_after.le⟩

/-- The compact time field on the critical slice outside a ball of arbitrary
positive radius, restricted from the slab field so that base flow, collar and
safe time agree definitionally. -/
def eventCriticalExteriorTimeFieldAt (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {q : ℝ} (hq : 0 < q) :
    CompactTimeTamedField D.signedOutput.cobordism.toLevelCobordismData
      (criticalSliceExteriorCore
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventCenter t ht)
        (tcoord (D.position.eventCenter t ht)) q) :=
  (D.eventExteriorSlabTimeField t ht hq).restrict
    (D.criticalSliceExteriorCore_subset_eventExteriorSlabCore t ht q)

/-- The unit time speed of the exterior flow on the two adjacent short slices,
outside the ball of radius `q`. -/
theorem eventExterior_tcoord_flow (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) {q : ℝ} (hq : 0 < q)
    {b : ℝ} (hb : 0 < b) (hbw : b < D.chronologicalWindowRadius t ht)
    (x : EuclideanSpace ℝ (Fin (n + 2)))
    (hfib : D.signedOutput.cobordism.G x = 0)
    (htime : tcoord x = D.shortBeforeTimeAt t ht b ∨
      tcoord x = D.shortAfterTimeAt t ht b)
    (hfar : q ≤ dist x (D.position.eventCenter t ht))
    (d : ℝ) (hd : |d| ≤ (D.eventCriticalExteriorTimeFieldAt t ht hq).safeTime) :
    tcoord ((D.eventCriticalExteriorTimeFieldAt t ht hq).base.flow x d) =
      tcoord x + d := by
  have hmem : x ∈ D.eventExteriorSlabCore t ht q := by
    refine ⟨⟨hfib, ?_⟩, hfar⟩
    show tcoord x ∈ Icc (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after
    have hsq := D.shortScale_sq_lt_window_sq t ht hb hbw
    rcases htime with h | h
    · have hb1 := (D.chronologicalBeforeTime_mem_bracket t ht).1
      have hb2 := (D.chronologicalBeforeTime_mem_bracket t ht).2
      rw [h]
      constructor
      · have : D.chronologicalBeforeTime t ht ≤ D.shortBeforeTimeAt t ht b := by
          rw [chronologicalBeforeTime, shortBeforeTimeAt]
          linarith
        linarith
      · have : D.shortBeforeTimeAt t ht b ≤ D.chronologicalBeforeTime t ht +
            D.chronologicalWindowRadius t ht ^ 2 := by
          rw [chronologicalBeforeTime, shortBeforeTimeAt]
          nlinarith [sq_nonneg b]
        have hb3 : D.chronologicalBeforeTime t ht +
            D.chronologicalWindowRadius t ht ^ 2 =
            tcoord (D.position.eventCenter t ht) := by
          rw [chronologicalBeforeTime]; ring
        have hcb : tcoord (D.position.eventCenter t ht) <
            (D.position.eventBracket t ht).after := by
          have := (D.position.eventBracket t ht).lt_after
          linarith
        linarith
    · have ha1 := (D.chronologicalAfterTime_mem_bracket t ht).1
      have ha2 := (D.chronologicalAfterTime_mem_bracket t ht).2
      rw [h]
      constructor
      · have hca : (D.position.eventBracket t ht).before <
            tcoord (D.position.eventCenter t ht) := by
          have := (D.position.eventBracket t ht).before_lt
          linarith
        have : tcoord (D.position.eventCenter t ht) ≤
            D.shortAfterTimeAt t ht b := by
          rw [shortAfterTimeAt]
          nlinarith [sq_nonneg b]
        linarith
      · have : D.shortAfterTimeAt t ht b ≤ D.chronologicalAfterTime t ht := by
          rw [shortAfterTimeAt, chronologicalAfterTime]
          linarith
        linarith
  exact (D.eventExteriorSlabTimeField t ht hq).tcoord_flow hmem hd

/-! ## The band's own level scale -/

/-- The ambient radius within which every zero-fiber point is a chart point of
parameter norm below the chronological saddle boundary radius. -/
def bandCoverRadius (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : ℝ :=
  (D.eventModel_covers_fiber_within_morseRadius t ht
    (D.chronologicalSaddleBoundaryRadius_pos t ht)).choose

theorem bandCoverRadius_pos (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    0 < D.bandCoverRadius t ht :=
  (D.eventModel_covers_fiber_within_morseRadius t ht
    (D.chronologicalSaddleBoundaryRadius_pos t ht)).choose_spec.1

theorem bandCoverRadius_cover (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v (D.position.eventCenter t ht) < D.bandCoverRadius t ht →
      D.signedOutput.cobordism.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2),
        ‖u‖ < D.chronologicalSaddleBoundaryRadius t ht ∧
        (D.position.eventModel t ht).param u = v :=
  (D.eventModel_covers_fiber_within_morseRadius t ht
    (D.chronologicalSaddleBoundaryRadius_pos t ht)).choose_spec.2

/-- The compact time field the band uses: the critical-slice exterior at half
the band cover radius. -/
def bandTimeField (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    CompactTimeTamedField D.signedOutput.cobordism.toLevelCobordismData
      (criticalSliceExteriorCore
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventCenter t ht)
        (tcoord (D.position.eventCenter t ht))
        (D.bandCoverRadius t ht / 2)) :=
  D.eventCriticalExteriorTimeFieldAt t ht
    (by have := D.bandCoverRadius_pos t ht; linarith)

/-- The level scale the band uses: small enough for its own field's safe time
and flow displacement bound, and below the chronological window radius so the
resulting components transport back. -/
def bandScale (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : ℝ :=
  min
      (min (D.chronologicalWindowRadius t ht)
        (Real.sqrt (D.bandTimeField t ht).safeTime))
      (Real.sqrt (D.bandCoverRadius t ht /
        (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1)))) / 2

private theorem bandScaleMin_pos (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    0 < min
      (min (D.chronologicalWindowRadius t ht)
        (Real.sqrt (D.bandTimeField t ht).safeTime))
      (Real.sqrt (D.bandCoverRadius t ht /
        (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1)))) := by
  have hbound : (0 : ℝ) ≤ ((D.bandTimeField t ht).base.bound : ℝ) :=
    (D.bandTimeField t ht).base.bound.coe_nonneg
  refine lt_min (lt_min (D.chronologicalWindowRadius_pos t ht)
    (Real.sqrt_pos.2 (D.bandTimeField t ht).safeTime_pos))
    (Real.sqrt_pos.2 ?_)
  exact div_pos (D.bandCoverRadius_pos t ht) (by linarith)

theorem bandScale_pos (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : 0 < D.bandScale t ht := by
  have h := D.bandScaleMin_pos t ht
  rw [bandScale]
  linarith

theorem bandScale_lt_window (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.bandScale t ht < D.chronologicalWindowRadius t ht := by
  have h := D.bandScaleMin_pos t ht
  have hle : min
      (min (D.chronologicalWindowRadius t ht)
        (Real.sqrt (D.bandTimeField t ht).safeTime))
      (Real.sqrt (D.bandCoverRadius t ht /
        (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1)))) ≤
      D.chronologicalWindowRadius t ht :=
    (min_le_left _ _).trans (min_le_left _ _)
  rw [bandScale]
  linarith

theorem bandScale_sq_le_safeTime (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.bandScale t ht ^ 2 ≤ (D.bandTimeField t ht).safeTime := by
  have hm := D.bandScaleMin_pos t ht
  set m := min
      (min (D.chronologicalWindowRadius t ht)
        (Real.sqrt (D.bandTimeField t ht).safeTime))
      (Real.sqrt (D.bandCoverRadius t ht /
        (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1)))) with hmdef
  have hle : m ≤ Real.sqrt (D.bandTimeField t ht).safeTime :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hsq : m ^ 2 ≤ (Real.sqrt (D.bandTimeField t ht).safeTime) ^ 2 :=
    (sq_le_sq₀ hm.le (Real.sqrt_nonneg _)).2 hle
  have hroot : (Real.sqrt (D.bandTimeField t ht).safeTime) ^ 2 =
      (D.bandTimeField t ht).safeTime :=
    Real.sq_sqrt (D.bandTimeField t ht).safeTime_pos.le
  have hband : D.bandScale t ht = m / 2 := rfl
  rw [hband]
  nlinarith [sq_nonneg m]

theorem bandScale_flowDistance_lt (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    (((D.bandTimeField t ht).base.bound : ℝ)) * D.bandScale t ht ^ 2 <
      D.bandCoverRadius t ht / 2 := by
  have hm := D.bandScaleMin_pos t ht
  have hbound : (0 : ℝ) ≤ ((D.bandTimeField t ht).base.bound : ℝ) :=
    (D.bandTimeField t ht).base.bound.coe_nonneg
  have hden : (0 : ℝ) < 2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1) := by
    linarith
  have hcov := D.bandCoverRadius_pos t ht
  set m := min
      (min (D.chronologicalWindowRadius t ht)
        (Real.sqrt (D.bandTimeField t ht).safeTime))
      (Real.sqrt (D.bandCoverRadius t ht /
        (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1)))) with hmdef
  have hle : m ≤ Real.sqrt (D.bandCoverRadius t ht /
      (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1))) := min_le_right _ _
  have hquot : (0 : ℝ) ≤ D.bandCoverRadius t ht /
      (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1)) :=
    (div_pos hcov hden).le
  have hsq : m ^ 2 ≤ D.bandCoverRadius t ht /
      (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1)) := by
    have h1 : m ^ 2 ≤ (Real.sqrt (D.bandCoverRadius t ht /
        (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1)))) ^ 2 :=
      (sq_le_sq₀ hm.le (Real.sqrt_nonneg _)).2 hle
    rwa [Real.sq_sqrt hquot] at h1
  have hmul : D.bandCoverRadius t ht /
      (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1)) *
        (2 * (((D.bandTimeField t ht).base.bound : ℝ) + 1)) =
      D.bandCoverRadius t ht := div_mul_cancel₀ _ (ne_of_gt hden)
  have hband : D.bandScale t ht = m / 2 := rfl
  rw [hband]
  have hquarter : (m / 2) ^ 2 ≤ m ^ 2 := by nlinarith [sq_nonneg m]
  nlinarith [sq_nonneg m, sq_nonneg (m / 2)]

end ValueSeparatedSignedMorsePackage

/-! ## From chart avoidance to the distance bound -/

/-- **A point of the upper saddle slice which is not a chart point of parameter
norm below `ρ` is at distance at least the cover radius from the centre.**

This is the bridge between the two halves of the band construction: the two
exterior cyclic cuts of `saddlePositiveCommonOrbitCyclicMarking` avoid every
such chart point by
`saddlePositiveCommonOrbit_exists_uniformExteriorCuts`, so this lemma places
them outside the ball of radius `eps`, which is exactly what
`SaddleBandTransport.ofFarArcs` needs at the core radius `eps / 2` (its
threshold is `eps / 2 + bound * s ^ 2 < eps` by `_hflow`). -/
theorem le_dist_center_of_saddlePositive_chart_avoid {n : ℕ}
    {C : FramedLevelCobordism n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {M : StandardMorseEventAt (n := n) C center} (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρM : ρ < M.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hfib : C.G x = 0)
    (htime : tcoord x = tcoord center + s ^ 2)
    (havoid : ∀ u : EuclideanSpace ℝ (Fin 2),
      morseQuadratic .saddle (u 0, u 1) = s ^ 2 → ‖u‖ < ρ →
      spacePart (M.param u) ≠ spacePart x) :
    eps ≤ dist x center := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨u, hu, hup⟩ := hcover x hlt hfib
  have huM : ‖u‖ < M.radius := hu.trans hρM
  have hquad : morseQuadratic .saddle (u 0, u 1) = s ^ 2 := by
    have htm := M.time_model u huM
    rw [hindex, hup, htime] at htm
    linarith
  exact havoid u hquad hu (congrArg spacePart hup)

/-- The lower-slice version. -/
theorem le_dist_center_of_saddleNegative_chart_avoid {n : ℕ}
    {C : FramedLevelCobordism n} {center : EuclideanSpace ℝ (Fin (n + 2))}
    {M : StandardMorseEventAt (n := n) C center} (hindex : M.index = .saddle)
    {ρ eps s : ℝ} (hρM : ρ < M.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hfib : C.G x = 0)
    (htime : tcoord x = tcoord center - s ^ 2)
    (havoid : ∀ u : EuclideanSpace ℝ (Fin 2),
      morseQuadratic .saddle (u 0, u 1) = -(s ^ 2) → ‖u‖ < ρ →
      spacePart (M.param u) ≠ spacePart x) :
    eps ≤ dist x center := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨u, hu, hup⟩ := hcover x hlt hfib
  have huM : ‖u‖ < M.radius := hu.trans hρM
  have hquad : morseQuadratic .saddle (u 0, u 1) = -(s ^ 2) := by
    have htm := M.time_model u huM
    rw [hindex, hup, htime] at htm
    linarith
  exact havoid u hquad hu (congrArg spacePart hup)

/-! ## The residual at the band's own scale -/

/-- **The saddle residual with the core radius chosen by the band.**

Compared with `ProductionMorseSaddleBandFinalInputs` the opaque
`M.fiberCoverRadius` is gone.  The residual is handed a radius `eps` together
with the *strong* cover statement — every zero-fiber point within `eps` of the
centre is a chart point of parameter norm below `ρ` — and the compact core sits
at `eps / 2`, with the flow displacement bounded by `eps / 2` as well.

Consequently `SaddleBandTransport.ofFarArcs` accepts any marked after subarc at
distance `≥ eps / 2 + bound * s ^ 2 < eps` from the centre, and the two exterior
cyclic cuts of the four-mark chart-boundary marking are at distance `≥ eps` by
`_hcover` and
`saddlePositiveCommonOrbit_exists_uniformExteriorCuts`. -/
abbrev ProductionMorseSaddleBandScaleInputs (a : ℕ) :=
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

/-- **The band-scale residual closes the saddle topology frame supply.**  The
band is built on the two slices `tcoord center ∓ bandScale ^ 2`, at the compact
time field of the event slab outside the ball of radius
`bandCoverRadius / 2`, and the resulting three-orbit frame splice is carried
back to the fixed chronological window slices by
`ProductionMorseSaddleShortScaleTransport`. -/
theorem productionMorseSaddleTopologyFrameSupplies_of_bandScale
    {a : ℕ} (KB : ProductionMorseSaddleBandScaleInputs a) :
    ProductionMorseSaddleTopologyFrameSupplies a := by
  intro X Y SX SY SC D t ht hpositive hindex
  have hcov : 0 < D.bandCoverRadius t ht := D.bandCoverRadius_pos t ht
  have hb : 0 < D.bandScale t ht := D.bandScale_pos t ht
  have hbw : D.bandScale t ht < D.chronologicalWindowRadius t ht :=
    D.bandScale_lt_window t ht
  obtain ⟨Vpos⟩ := (D.shortAfterSlice t ht hb hbw).exists_tamedField
  obtain ⟨Vneg⟩ := (D.shortBeforeSlice t ht hb hbw).exists_tamedField
  obtain ⟨hmergeCase, hsplitCase⟩ :=
    KB (D.chronologicalEventEmbeddedShrink t ht) hindex
      (D.chronologicalEventFullRadiusSmooth t ht)
      (D.chronologicalSaddleBoundaryRadius t ht) (D.bandScale t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
      hb
      (D.shortBeforeTimeAt_regular t ht hb hbw)
      (D.shortAfterTimeAt_regular t ht hb hbw)
      Vneg Vpos
      (D.bandCoverRadius t ht) hcov
      (D.bandTimeField t ht)
      (D.bandScale_sq_le_safeTime t ht)
      (D.bandScale_flowDistance_lt t ht)
      (D.bandCoverRadius_cover t ht)
      (fun x hfib htime hfar d hd =>
        D.eventExterior_tcoord_flow t ht
          (q := D.bandCoverRadius t ht / 2) (by linarith) hb hbw x hfib htime
          hfar d hd)
      (D.chronologicalCriticalSlice_isolated t ht)
  have hdim : 3 ≤ a + 2 + 1 := by omega
  have hcircle := productionMorseSaddleChartCircleFrameClassOne a
    (D.chronologicalEventEmbeddedShrink t ht) hindex
    (D.chronologicalSaddleBoundaryRadius_pos t ht)
    (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
  constructor
  · intro Htop
    have hposEq :
        (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
            hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos =
          (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
            hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandScale t ht)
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
            (D.bandScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg ≠
          (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
            hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg := by
      intro heq
      apply Htop.negative_ne
      rw [← D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg
          SaddleBranch.negative,
        ← D.shortBeforeToWindowOrbitEquiv_branch t ht hindex hb hbw Vneg
          SaddleBranch.positive, heq]
    obtain ⟨Bd, ⟨W⟩⟩ := hmergeCase hnegNe hposEq
    obtain ⟨H, hregH, hHclosed⟩ :=
      exists_regularHomotopy_of_fullChartWindingLoop
        (D.chronologicalEventFullRadiusSmooth t ht)
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) W
    have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
      (D.chronologicalEventEmbeddedShrink t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) Bd.marking H
      hregH hHclosed
    have hsplice := orbitFrameClass_splice_of_flowConjugateBandLift hdim
      Bd.marking
      (Bd.marking.toMarking.conjugateCosetBandLift_of_bandClass hdim
        (hF.trans hcircle))
    let P : Vpos.OrbitIndex :=
      (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
        hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
        (D.bandScale t ht) (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    let N₀ : Vneg.OrbitIndex :=
      (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
        hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
        (D.bandScale t ht) (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    let N₁ : Vneg.OrbitIndex :=
      (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
        hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
        (D.bandScale t ht) (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    change Vpos.orbitFrameClass P =
      Vneg.orbitFrameClass N₀ + Vneg.orbitFrameClass N₁ + 1 at hsplice
    have hPtransport := D.shortAfterToWindowOrbitEquiv_branch
      t ht hindex hb hbw Vpos SaddleBranch.negative
    change D.shortAfterToWindowOrbitEquiv t ht hb hbw Vpos P =
      D.chronologicalSaddlePositiveOrbit t ht hindex .negative at hPtransport
    have hN₀transport := D.shortBeforeToWindowOrbitEquiv_branch
      t ht hindex hb hbw Vneg SaddleBranch.negative
    change D.shortBeforeToWindowOrbitEquiv t ht hb hbw Vneg N₀ =
      D.chronologicalSaddleNegativeOrbit t ht hindex .negative at hN₀transport
    have hN₁transport := D.shortBeforeToWindowOrbitEquiv_branch
      t ht hindex hb hbw Vneg SaddleBranch.positive
    change D.shortBeforeToWindowOrbitEquiv t ht hb hbw Vneg N₁ =
      D.chronologicalSaddleNegativeOrbit t ht hindex .positive at hN₁transport
    have hPframe : Vpos.orbitFrameClass P =
        (D.chronologicalAfterField t ht).orbitFrameClass
          (D.chronologicalSaddlePositiveOrbit t ht hindex .negative) := by
      calc
        Vpos.orbitFrameClass P =
            (D.chronologicalAfterField t ht).orbitFrameClass
              (D.shortAfterToWindowOrbitEquiv t ht hb hbw Vpos P) :=
          D.orbitFrameClass_shortAfter t ht hb hbw Vpos P
        _ = _ := congrArg
          (fun O => (D.chronologicalAfterField t ht).orbitFrameClass O) hPtransport
    have hN₀frame : Vneg.orbitFrameClass N₀ =
        (D.chronologicalBeforeField t ht).orbitFrameClass
          (D.chronologicalSaddleNegativeOrbit t ht hindex .negative) := by
      calc
        Vneg.orbitFrameClass N₀ =
            (D.chronologicalBeforeField t ht).orbitFrameClass
              (D.shortBeforeToWindowOrbitEquiv t ht hb hbw Vneg N₀) :=
          D.orbitFrameClass_shortBefore t ht hb hbw Vneg N₀
        _ = _ := congrArg
          (fun O => (D.chronologicalBeforeField t ht).orbitFrameClass O) hN₀transport
    have hN₁frame : Vneg.orbitFrameClass N₁ =
        (D.chronologicalBeforeField t ht).orbitFrameClass
          (D.chronologicalSaddleNegativeOrbit t ht hindex .positive) := by
      calc
        Vneg.orbitFrameClass N₁ =
            (D.chronologicalBeforeField t ht).orbitFrameClass
              (D.shortBeforeToWindowOrbitEquiv t ht hb hbw Vneg N₁) :=
          D.orbitFrameClass_shortBefore t ht hb hbw Vneg N₁
        _ = _ := congrArg
          (fun O => (D.chronologicalBeforeField t ht).orbitFrameClass O) hN₁transport
    refine ⟨?_⟩
    calc
      (D.chronologicalAfterField t ht).orbitFrameClass
          (D.chronologicalSaddlePositiveOrbit t ht hindex .negative) =
        Vpos.orbitFrameClass P := hPframe.symm
      _ = Vneg.orbitFrameClass N₀ + Vneg.orbitFrameClass N₁ + 1 := hsplice
      _ = _ := by rw [hN₀frame, hN₁frame]
  · intro Htop
    have hnegEq :
        (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
            hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg =
          (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
            hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandScale t ht)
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
            (D.bandScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos ≠
          (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
            hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
            (D.bandScale t ht)
            (D.chronologicalSaddleBoundaryRadius_pos t ht)
            (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
            (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
            (D.shortAfterTimeAt_regular t ht hb hbw) Vpos := by
      intro heq
      apply Htop.positive_ne
      rw [← D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos
          SaddleBranch.negative,
        ← D.shortAfterToWindowOrbitEquiv_branch t ht hindex hb hbw Vpos
          SaddleBranch.positive, heq]
    obtain ⟨Bd, ⟨W⟩⟩ := hsplitCase hposNe hnegEq
    obtain ⟨H, hregH, hHclosed⟩ :=
      exists_regularHomotopy_of_fullChartWindingLoop
        (D.chronologicalEventFullRadiusSmooth t ht)
        (D.chronologicalEventEmbeddedShrink t ht)
        (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) W
    have hF := pathLoopClassZ2_bandComparisonLoop_eq_chartCircleFrameClass
      (D.chronologicalEventEmbeddedShrink t ht)
      (D.chronologicalSaddleBoundaryRadius_pos t ht)
      (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht) Bd.marking H
      hregH hHclosed
    have hsplice := orbitFrameClass_splice_of_flowConjugateBandLift hdim
      Bd.marking
      (Bd.marking.toMarking.conjugateCosetBandLift_of_bandClass hdim
        (hF.trans hcircle))
    let N : Vneg.OrbitIndex :=
      (D.chronologicalEventEmbeddedShrink t ht).saddleNegativeBranchOrbitIndex
        hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
        (D.bandScale t ht) (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortBeforeTimeAt_regular t ht hb hbw) Vneg
    let P₀ : Vpos.OrbitIndex :=
      (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
        hindex .negative (D.chronologicalSaddleBoundaryRadius t ht)
        (D.bandScale t ht) (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    let P₁ : Vpos.OrbitIndex :=
      (D.chronologicalEventEmbeddedShrink t ht).saddlePositiveBranchOrbitIndex
        hindex .positive (D.chronologicalSaddleBoundaryRadius t ht)
        (D.bandScale t ht) (D.chronologicalSaddleBoundaryRadius_pos t ht)
        (D.shortScale_sq_lt_saddleBoundary_sq t ht hb hbw)
        (D.chronologicalSaddleBoundaryRadius_lt_embedded t ht)
        (D.shortAfterTimeAt_regular t ht hb hbw) Vpos
    change Vneg.orbitFrameClass N =
      Vpos.orbitFrameClass P₀ + Vpos.orbitFrameClass P₁ + 1 at hsplice
    have hNtransport := D.shortBeforeToWindowOrbitEquiv_branch
      t ht hindex hb hbw Vneg SaddleBranch.negative
    change D.shortBeforeToWindowOrbitEquiv t ht hb hbw Vneg N =
      D.chronologicalSaddleNegativeOrbit t ht hindex .negative at hNtransport
    have hP₀transport := D.shortAfterToWindowOrbitEquiv_branch
      t ht hindex hb hbw Vpos SaddleBranch.negative
    change D.shortAfterToWindowOrbitEquiv t ht hb hbw Vpos P₀ =
      D.chronologicalSaddlePositiveOrbit t ht hindex .negative at hP₀transport
    have hP₁transport := D.shortAfterToWindowOrbitEquiv_branch
      t ht hindex hb hbw Vpos SaddleBranch.positive
    change D.shortAfterToWindowOrbitEquiv t ht hb hbw Vpos P₁ =
      D.chronologicalSaddlePositiveOrbit t ht hindex .positive at hP₁transport
    have hNframe : Vneg.orbitFrameClass N =
        (D.chronologicalBeforeField t ht).orbitFrameClass
          (D.chronologicalSaddleNegativeOrbit t ht hindex .negative) := by
      calc
        Vneg.orbitFrameClass N =
            (D.chronologicalBeforeField t ht).orbitFrameClass
              (D.shortBeforeToWindowOrbitEquiv t ht hb hbw Vneg N) :=
          D.orbitFrameClass_shortBefore t ht hb hbw Vneg N
        _ = _ := congrArg
          (fun O => (D.chronologicalBeforeField t ht).orbitFrameClass O) hNtransport
    have hP₀frame : Vpos.orbitFrameClass P₀ =
        (D.chronologicalAfterField t ht).orbitFrameClass
          (D.chronologicalSaddlePositiveOrbit t ht hindex .negative) := by
      calc
        Vpos.orbitFrameClass P₀ =
            (D.chronologicalAfterField t ht).orbitFrameClass
              (D.shortAfterToWindowOrbitEquiv t ht hb hbw Vpos P₀) :=
          D.orbitFrameClass_shortAfter t ht hb hbw Vpos P₀
        _ = _ := congrArg
          (fun O => (D.chronologicalAfterField t ht).orbitFrameClass O) hP₀transport
    have hP₁frame : Vpos.orbitFrameClass P₁ =
        (D.chronologicalAfterField t ht).orbitFrameClass
          (D.chronologicalSaddlePositiveOrbit t ht hindex .positive) := by
      calc
        Vpos.orbitFrameClass P₁ =
            (D.chronologicalAfterField t ht).orbitFrameClass
              (D.shortAfterToWindowOrbitEquiv t ht hb hbw Vpos P₁) :=
          D.orbitFrameClass_shortAfter t ht hb hbw Vpos P₁
        _ = _ := congrArg
          (fun O => (D.chronologicalAfterField t ht).orbitFrameClass O) hP₁transport
    refine ⟨?_⟩
    calc
      (D.chronologicalBeforeField t ht).orbitFrameClass
          (D.chronologicalSaddleNegativeOrbit t ht hindex .negative) =
        Vneg.orbitFrameClass N := hNframe.symm
      _ = Vpos.orbitFrameClass P₀ + Vpos.orbitFrameClass P₁ + 1 := hsplice
      _ = _ := by rw [hP₀frame, hP₁frame]

/-- **The whole saddle side from band data at the band's own scale.** -/
theorem productionMorseSaddleSupplies_of_bandScale
    {a : ℕ} (KB : ProductionMorseSaddleBandScaleInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily
    (productionMorseSaddlePairingFamily a)
    (productionMorseSaddleTopologyFrameSupplies_of_bandScale KB)

end Submission
