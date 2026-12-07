import Submission.ValueSeparatedSignedMorsePackage
import Submission.MorseEventBracketExistence
import Submission.ProductionMorseEventEmbeddedGeometry

/-!
# Chronological windows for production Morse events

The retained value-separated package identifies every chronological event with
one transported production model.  This file carries the concrete embedded
shrink of that model across the center equality and chooses a smaller radius
which also fits strictly inside the canonical symmetric event bracket.  The
two standard Morse times at that radius are therefore regular chronological
slices, not merely formal local-model levels.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {C : SignedFramedLevelCobordism S₀ S₁}

namespace StandardMorseEventAt.EmbeddedShrink

/-- Transport an embedded shrink together with the center-indexed event. -/
def castCenter {C : FramedLevelCobordism n}
    {center center' : EuclideanSpace ℝ (Fin (n + 2))}
    (h : center = center') (M : StandardMorseEventAt C center)
    (T : M.EmbeddedShrink) : (h ▸ M).EmbeddedShrink := by
  subst center'
  exact T

variable {C' : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C' center}

/-- Every embedded event chart has a further positive shrink whose whole
parameter ball lies in the inner half of the complete-cover ball.  This is the
quantitative separation needed to distinguish a born/dying local circle from
an exterior flow cylinder. -/
theorem exists_coverShrinkRadius (T : M.EmbeddedShrink) :
    ∃ r > 0, r ≤ T.radius ∧
      ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < r →
        dist (M.param u) center < M.fiberCoverRadius / 2 := by
  have hzero : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < T.radius := by
    simpa using T.radius_pos
  have hcont : ContinuousAt M.param 0 :=
    (T.param_differentiableAt 0 hzero).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.mp hcont)
    (M.fiberCoverRadius / 2)
      (div_pos M.fiberCoverRadius_pos (by norm_num))
  let r := min T.radius δ / 2
  have hm : 0 < min T.radius δ := lt_min T.radius_pos hδ
  refine ⟨r, by dsimp [r]; positivity, ?_, ?_⟩
  · dsimp [r]
    have hle : min T.radius δ ≤ T.radius := min_le_left _ _
    nlinarith
  · intro u hu
    have hud : dist u 0 < δ := by
      rw [dist_zero_right]
      have hrδ : r < δ := by
        dsimp [r]
        have hle : min T.radius δ ≤ δ := min_le_right _ _
        nlinarith
      exact hu.trans hrδ
    have h := hclose hud
    simpa [M.param_zero] using h

/-- Canonically chosen parameter radius contained in half the ambient cover. -/
def coverShrinkRadius (T : M.EmbeddedShrink) : ℝ :=
  (T.exists_coverShrinkRadius).choose

theorem coverShrinkRadius_pos (T : M.EmbeddedShrink) :
    0 < T.coverShrinkRadius :=
  (T.exists_coverShrinkRadius).choose_spec.1

theorem coverShrinkRadius_le (T : M.EmbeddedShrink) :
    T.coverShrinkRadius ≤ T.radius :=
  (T.exists_coverShrinkRadius).choose_spec.2.1

theorem param_dist_lt_half_cover (T : M.EmbeddedShrink)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < T.coverShrinkRadius) :
    dist (M.param u) center < M.fiberCoverRadius / 2 :=
  (T.exists_coverShrinkRadius).choose_spec.2.2 u hu

/-- The embedded shrink restricted to the cover-contained radius. -/
def coverShrink (T : M.EmbeddedShrink) : M.EmbeddedShrink where
  radius := T.coverShrinkRadius
  radius_pos := T.coverShrinkRadius_pos
  radius_le := T.coverShrinkRadius_le.trans T.radius_le
  param_differentiableAt u hu :=
    T.param_differentiableAt u (hu.trans_le T.coverShrinkRadius_le)
  fderiv_param_injective u hu :=
    T.fderiv_param_injective u (hu.trans_le T.coverShrinkRadius_le)
  param_injOn := T.param_injOn.mono
    (Metric.ball_subset_ball T.coverShrinkRadius_le)

theorem coverShrink_param_dist_lt_half_cover (T : M.EmbeddedShrink)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < T.coverShrink.radius) :
    dist (M.param u) center < M.fiberCoverRadius / 2 :=
  T.param_dist_lt_half_cover hu

end StandardMorseEventAt.EmbeddedShrink

namespace CompactTimeTamedField

variable {C' : LevelCobordismData n}
variable {K L : Set (EuclideanSpace ℝ (Fin (n + 2)))}

/-- Restrict a compact time field to a smaller core without changing its
underlying vector field, collar radius, or safe time. -/
def restrict (R : CompactTimeTamedField C' K) (hLK : L ⊆ K) :
    CompactTimeTamedField C' L where
  base := R.base
  delta := R.delta
  delta_pos := R.delta_pos
  eq_time x hx :=
    R.eq_time x (Metric.cthickening_subset_of_subset R.delta hLK hx)
  subset_regular _x hx :=
    R.subset_regular (Metric.cthickening_subset_of_subset R.delta hLK hx)

@[simp] theorem restrict_base
    (R : CompactTimeTamedField C' K) (hLK : L ⊆ K) :
    (R.restrict hLK).base = R.base := rfl

@[simp] theorem restrict_delta
    (R : CompactTimeTamedField C' K) (hLK : L ⊆ K) :
    (R.restrict hLK).delta = R.delta := rfl

@[simp] theorem restrict_safeTime
    (R : CompactTimeTamedField C' K) (hLK : L ⊆ K) :
    (R.restrict hLK).safeTime = R.safeTime := rfl

end CompactTimeTamedField

namespace ValueSeparatedSignedMorsePackage

/-- The original embedded production chart, viewed at the center selected by
the chronological schedule. -/
def chronologicalEventBaseEmbeddedShrink
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    (D.position.eventModel t ht).EmbeddedShrink := by
  rw [D.eventModel_eq_transportedStandardMorseEvent t ht]
  change
    (D.second.shiftedCenter_chronologicalGlobalEvent t ht ▸
      D.second.toCriticalValueShiftData.productionEvent
        (D.second.chronologicalGlobalEvent t ht)).EmbeddedShrink
  exact
    (D.second.toCriticalValueShiftData.productionEventEmbeddedShrink
      (D.second.chronologicalGlobalEvent t ht)).castCenter
        (D.second.shiftedCenter_chronologicalGlobalEvent t ht)

/-- The chronological embedded chart, further shrunk so its entire parameter
ball lies in the inner half of the complete-cover ball. -/
def chronologicalEventEmbeddedShrink
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    (D.position.eventModel t ht).EmbeddedShrink :=
  (D.chronologicalEventBaseEmbeddedShrink t ht).coverShrink

theorem chronologicalEventEmbeddedShrink_param_dist_lt_half_cover
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ < (D.chronologicalEventEmbeddedShrink t ht).radius) :
    dist ((D.position.eventModel t ht).param u)
        (D.position.eventCenter t ht) <
      (D.position.eventModel t ht).fiberCoverRadius / 2 :=
  StandardMorseEventAt.EmbeddedShrink.coverShrink_param_dist_lt_half_cover
    (D.chronologicalEventBaseEmbeddedShrink t ht) hu

/-- The critical slice is isolated at its scheduled event center. -/
theorem chronologicalCriticalSlice_isolated
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    ∀ v, v ∈ timeCritical D.signedOutput.cobordism.G →
      tcoord v = tcoord (D.position.eventCenter t ht) →
      v = D.position.eventCenter t ht := by
  intro v hv htime
  apply (D.position.eventBracket t ht).isolates v hv
  constructor
  · exact ((D.position.eventBracket t ht).before_lt.trans_eq htime.symm).le
  · exact (htime.trans_lt (D.position.eventBracket t ht).lt_after).le

/-- The complete event slab outside the local-cover ball.  Unlike the
critical-slice core, this contains the incoming and outgoing exterior loops,
so one compact time field controls the whole short crossing. -/
def chronologicalExteriorSlabCore
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  slabFiber D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after ∩
    {v | (D.position.eventModel t ht).fiberCoverRadius ≤
      dist v (D.position.eventCenter t ht)}

/-- The complete event slab outside the concentric half-cover ball.  This
larger compact regular core is the common source from which both the definite
full-radius field and the saddle half-radius field are restricted. -/
def chronologicalHalfExteriorSlabCore
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  slabFiber D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after ∩
    {v | (D.position.eventModel t ht).fiberCoverRadius / 2 ≤
      dist v (D.position.eventCenter t ht)}

theorem isCompact_chronologicalExteriorSlabCore
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    IsCompact (D.chronologicalExteriorSlabCore t ht) := by
  apply (isCompact_slabFiber
    D.signedOutput.cobordism.toLevelCobordismData
    (D.position.eventBracket t ht).before
    (D.position.eventBracket t ht).after).inter_right
  exact isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem isCompact_chronologicalHalfExteriorSlabCore
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    IsCompact (D.chronologicalHalfExteriorSlabCore t ht) := by
  apply (isCompact_slabFiber
    D.signedOutput.cobordism.toLevelCobordismData
    (D.position.eventBracket t ht).before
    (D.position.eventBracket t ht).after).inter_right
  exact isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem chronologicalExteriorSlabCore_subset_slabRegularSet
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalExteriorSlabCore t ht ⊆
      slabRegularSet D.signedOutput.cobordism.G := by
  intro v hv
  rw [chronologicalExteriorSlabCore] at hv
  have hspatial : Function.Surjective
      (spatialDeriv D.signedOutput.cobordism.G v) := by
    by_contra hnot
    have hcritical : v ∈ timeCritical D.signedOutput.cobordism.G :=
      ⟨hv.1.1, hnot⟩
    have hvc : v = D.position.eventCenter t ht :=
      (D.position.eventBracket t ht).isolates v hcritical hv.1.2
    have hdist := hv.2
    change (D.position.eventModel t ht).fiberCoverRadius ≤
      dist v (D.position.eventCenter t ht) at hdist
    rw [hvc, dist_self] at hdist
    exact (not_lt_of_ge hdist)
      (D.position.eventModel t ht).fiberCoverRadius_pos
  exact mem_slabRegularSet_of_spatial_surjective
    (D.signedOutput.cobordism.regular v hv.1.1) hspatial

theorem chronologicalHalfExteriorSlabCore_subset_slabRegularSet
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalHalfExteriorSlabCore t ht ⊆
      slabRegularSet D.signedOutput.cobordism.G := by
  intro v hv
  rw [chronologicalHalfExteriorSlabCore] at hv
  have hspatial : Function.Surjective
      (spatialDeriv D.signedOutput.cobordism.G v) := by
    by_contra hnot
    have hcritical : v ∈ timeCritical D.signedOutput.cobordism.G :=
      ⟨hv.1.1, hnot⟩
    have hvc : v = D.position.eventCenter t ht :=
      (D.position.eventBracket t ht).isolates v hcritical hv.1.2
    have hdist := hv.2
    change (D.position.eventModel t ht).fiberCoverRadius / 2 ≤
      dist v (D.position.eventCenter t ht) at hdist
    rw [hvc, dist_self] at hdist
    exact (not_lt_of_ge hdist)
      (div_pos (D.position.eventModel t ht).fiberCoverRadius_pos
        (by norm_num))
  exact mem_slabRegularSet_of_spatial_surjective
    (D.signedOutput.cobordism.regular v hv.1.1) hspatial

/-- The original full-radius exterior slab is contained in the half-radius
core used to choose the common compact time field. -/
theorem chronologicalExteriorSlabCore_subset_halfExteriorSlabCore
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalExteriorSlabCore t ht ⊆
      D.chronologicalHalfExteriorSlabCore t ht := by
  intro v hv
  rw [chronologicalExteriorSlabCore] at hv
  rw [chronologicalHalfExteriorSlabCore]
  refine ⟨hv.1, ?_⟩
  have hr := (D.position.eventModel t ht).fiberCoverRadius_pos
  have hhalf : (D.position.eventModel t ht).fiberCoverRadius / 2 ≤
      (D.position.eventModel t ht).fiberCoverRadius := by
    linarith
  exact hhalf.trans hv.2

/-- The single compactly supported time field chosen on the larger
half-radius exterior slab. -/
def chronologicalHalfExteriorSlabTimeField
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    CompactTimeTamedField D.signedOutput.cobordism.toLevelCobordismData
      (D.chronologicalHalfExteriorSlabCore t ht) :=
  (exists_compactTimeTamedField
    D.signedOutput.cobordism.toLevelCobordismData
    (D.isCompact_chronologicalHalfExteriorSlabCore t ht)
    (D.chronologicalHalfExteriorSlabCore_subset_slabRegularSet t ht)).some

/-- The definite-event full-radius slab field is a restriction of the common
half-radius choice. -/
def chronologicalExteriorSlabTimeField
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    CompactTimeTamedField D.signedOutput.cobordism.toLevelCobordismData
      (D.chronologicalExteriorSlabCore t ht) :=
  (D.chronologicalHalfExteriorSlabTimeField t ht).restrict
    (D.chronologicalExteriorSlabCore_subset_halfExteriorSlabCore t ht)

theorem criticalSliceExteriorCore_subset_chronologicalExteriorSlabCore
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    criticalSliceExteriorCore
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventCenter t ht)
        (tcoord (D.position.eventCenter t ht))
        (D.position.eventModel t ht).fiberCoverRadius ⊆
      D.chronologicalExteriorSlabCore t ht := by
  intro v hv
  rw [mem_criticalSliceExteriorCore] at hv
  rw [chronologicalExteriorSlabCore]
  refine ⟨⟨hv.1, ?_⟩, hv.2.2⟩
  change tcoord v ∈ Icc
    (D.position.eventBracket t ht).before
    (D.position.eventBracket t ht).after
  rw [hv.2.1]
  exact ⟨(D.position.eventBracket t ht).before_lt.le,
    (D.position.eventBracket t ht).lt_after.le⟩

/-- The half-radius critical exterior is contained in the common
half-radius event slab. -/
theorem criticalSliceHalfExteriorCore_subset_chronologicalHalfExteriorSlabCore
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    criticalSliceExteriorCore
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventCenter t ht)
        (tcoord (D.position.eventCenter t ht))
        ((D.position.eventModel t ht).fiberCoverRadius / 2) ⊆
      D.chronologicalHalfExteriorSlabCore t ht := by
  intro v hv
  rw [mem_criticalSliceExteriorCore] at hv
  rw [chronologicalHalfExteriorSlabCore]
  refine ⟨⟨hv.1, ?_⟩, hv.2.2⟩
  change tcoord v ∈ Icc
    (D.position.eventBracket t ht).before
    (D.position.eventBracket t ht).after
  rw [hv.2.1]
  exact ⟨(D.position.eventBracket t ht).before_lt.le,
    (D.position.eventBracket t ht).lt_after.le⟩

/-- The canonical compactly supported time field on the critical slice outside
the complete local-cover ball.  It is the restriction of the whole exterior
slab field, so its vector field and safe time also control the incoming and
outgoing exterior loops. -/
def chronologicalCriticalExteriorTimeField
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    CompactTimeTamedField D.signedOutput.cobordism.toLevelCobordismData
      (criticalSliceExteriorCore
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventCenter t ht)
        (tcoord (D.position.eventCenter t ht))
        (D.position.eventModel t ht).fiberCoverRadius) :=
  (D.chronologicalExteriorSlabTimeField t ht).restrict
    (D.criticalSliceExteriorCore_subset_chronologicalExteriorSlabCore t ht)

/-- The saddle critical field on the half-radius exterior.  It is restricted
directly from the same common slab field as the definite full-radius field,
so its base flow, bound, collar radius, and safe time agree definitionally. -/
def chronologicalSaddleCriticalExteriorTimeField
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    CompactTimeTamedField D.signedOutput.cobordism.toLevelCobordismData
      (criticalSliceExteriorCore
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventCenter t ht)
        (tcoord (D.position.eventCenter t ht))
        ((D.position.eventModel t ht).fiberCoverRadius / 2)) :=
  (D.chronologicalHalfExteriorSlabTimeField t ht).restrict
    (D.criticalSliceHalfExteriorCore_subset_chronologicalHalfExteriorSlabCore
      t ht)

@[simp] theorem chronologicalSaddleCriticalExteriorTimeField_base
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    (D.chronologicalSaddleCriticalExteriorTimeField t ht).base =
      (D.chronologicalCriticalExteriorTimeField t ht).base := rfl

@[simp] theorem chronologicalSaddleCriticalExteriorTimeField_safeTime
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    (D.chronologicalSaddleCriticalExteriorTimeField t ht).safeTime =
      (D.chronologicalCriticalExteriorTimeField t ht).safeTime := rfl

/-- The time scale on which the bounded exterior flow moves by less than the
ambient cover radius (with a strict `bound + 1` margin). -/
def chronologicalExteriorFlowSeparationTime
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : ℝ :=
  (D.position.eventModel t ht).fiberCoverRadius /
    (((D.chronologicalCriticalExteriorTimeField t ht).base.bound : ℝ) + 1)

theorem chronologicalExteriorFlowSeparationTime_pos
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    0 < D.chronologicalExteriorFlowSeparationTime t ht := by
  exact div_pos (D.position.eventModel t ht).fiberCoverRadius_pos
    (by
      have hb : 0 ≤
          ((D.chronologicalCriticalExteriorTimeField t ht).base.bound : ℝ) :=
        (D.chronologicalCriticalExteriorTimeField t ht).base.bound.coe_nonneg
      linarith)

/-- A positive standard-Morse radius strictly smaller than the cover-contained
embedded chart and symmetric chronological bracket radii, small enough both
for the canonical critical-exterior flow and for quantitative separation of
that flow from the born/dying local circle. -/
def chronologicalWindowRadius
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : ℝ :=
  min
      (min
        (min (D.chronologicalEventEmbeddedShrink t ht).radius
          (D.position.eventBracket t ht).modelRadius)
        (Real.sqrt
          (D.chronologicalCriticalExteriorTimeField t ht).safeTime))
      (Real.sqrt (D.chronologicalExteriorFlowSeparationTime t ht)) / 2

theorem chronologicalWindowRadius_pos
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    0 < D.chronologicalWindowRadius t ht := by
  apply div_pos
  · exact lt_min
      (lt_min
        (lt_min
          (D.chronologicalEventEmbeddedShrink t ht).radius_pos
          (D.position.eventBracket t ht).modelRadius_pos)
        (Real.sqrt_pos.2
          (D.chronologicalCriticalExteriorTimeField t ht).safeTime_pos))
      (Real.sqrt_pos.2
        (D.chronologicalExteriorFlowSeparationTime_pos t ht))
  · norm_num

theorem chronologicalWindowRadius_lt_embedded
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalWindowRadius t ht <
      (D.chronologicalEventEmbeddedShrink t ht).radius := by
  let m := min
    (min
      (min (D.chronologicalEventEmbeddedShrink t ht).radius
        (D.position.eventBracket t ht).modelRadius)
      (Real.sqrt
        (D.chronologicalCriticalExteriorTimeField t ht).safeTime))
    (Real.sqrt (D.chronologicalExteriorFlowSeparationTime t ht))
  have hm : 0 < m := lt_min
    (lt_min
      (lt_min
        (D.chronologicalEventEmbeddedShrink t ht).radius_pos
        (D.position.eventBracket t ht).modelRadius_pos)
      (Real.sqrt_pos.2
        (D.chronologicalCriticalExteriorTimeField t ht).safeTime_pos))
    (Real.sqrt_pos.2
      (D.chronologicalExteriorFlowSeparationTime_pos t ht))
  change m / 2 < (D.chronologicalEventEmbeddedShrink t ht).radius
  exact (by linarith : m / 2 < m).trans_le
    ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _)))

theorem chronologicalWindowRadius_lt_bracket
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalWindowRadius t ht <
      (D.position.eventBracket t ht).modelRadius := by
  let m := min
    (min
      (min (D.chronologicalEventEmbeddedShrink t ht).radius
        (D.position.eventBracket t ht).modelRadius)
      (Real.sqrt
        (D.chronologicalCriticalExteriorTimeField t ht).safeTime))
    (Real.sqrt (D.chronologicalExteriorFlowSeparationTime t ht))
  have hm : 0 < m := lt_min
    (lt_min
      (lt_min
        (D.chronologicalEventEmbeddedShrink t ht).radius_pos
        (D.position.eventBracket t ht).modelRadius_pos)
      (Real.sqrt_pos.2
        (D.chronologicalCriticalExteriorTimeField t ht).safeTime_pos))
    (Real.sqrt_pos.2
      (D.chronologicalExteriorFlowSeparationTime_pos t ht))
  change m / 2 < (D.position.eventBracket t ht).modelRadius
  exact (by linarith : m / 2 < m).trans_le
    ((min_le_left _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _)))

/-- The chosen chronological time displacement lies inside the canonical
critical-exterior flow's uniform safe interval. -/
theorem chronologicalWindowRadius_sq_le_safeTime
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    |D.chronologicalWindowRadius t ht ^ 2| ≤
      (D.chronologicalCriticalExteriorTimeField t ht).safeTime := by
  let s := (D.chronologicalCriticalExteriorTimeField t ht).safeTime
  let m := min
    (min
      (min (D.chronologicalEventEmbeddedShrink t ht).radius
        (D.position.eventBracket t ht).modelRadius)
      (Real.sqrt s))
    (Real.sqrt (D.chronologicalExteriorFlowSeparationTime t ht))
  have hs : 0 < s :=
    (D.chronologicalCriticalExteriorTimeField t ht).safeTime_pos
  have hm : 0 < m := lt_min
    (lt_min
      (lt_min
        (D.chronologicalEventEmbeddedShrink t ht).radius_pos
        (D.position.eventBracket t ht).modelRadius_pos)
      (Real.sqrt_pos.2 hs))
    (Real.sqrt_pos.2
      (D.chronologicalExteriorFlowSeparationTime_pos t ht))
  have hmsqrt : m ≤ Real.sqrt s :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hm_sq : m ^ 2 ≤ (Real.sqrt s) ^ 2 :=
    (sq_le_sq₀ hm.le (Real.sqrt_nonneg s)).2 hmsqrt
  have hhalf : (m / 2) ^ 2 ≤ m ^ 2 := by
    nlinarith [sq_nonneg m]
  change |(m / 2) ^ 2| ≤ s
  rw [abs_of_nonneg (sq_nonneg _)]
  calc
    (m / 2) ^ 2 ≤ m ^ 2 := hhalf
    _ ≤ (Real.sqrt s) ^ 2 := hm_sq
    _ = s := Real.sq_sqrt hs.le

/-- During one half-crossing the bounded exterior flow moves by strictly less
than half of the complete-cover radius. -/
theorem chronologicalWindowRadius_flowDistance_lt_half_cover
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    ((D.chronologicalCriticalExteriorTimeField t ht).base.bound : ℝ) *
        D.chronologicalWindowRadius t ht ^ 2 <
      (D.position.eventModel t ht).fiberCoverRadius / 2 := by
  let b : ℝ :=
    ((D.chronologicalCriticalExteriorTimeField t ht).base.bound : ℝ)
  let rho := (D.position.eventModel t ht).fiberCoverRadius
  let q := D.chronologicalExteriorFlowSeparationTime t ht
  let m := min
    (min
      (min (D.chronologicalEventEmbeddedShrink t ht).radius
        (D.position.eventBracket t ht).modelRadius)
      (Real.sqrt
        (D.chronologicalCriticalExteriorTimeField t ht).safeTime))
    (Real.sqrt q)
  have hb : 0 ≤ b :=
    (D.chronologicalCriticalExteriorTimeField t ht).base.bound.coe_nonneg
  have hrho : 0 < rho :=
    (D.position.eventModel t ht).fiberCoverRadius_pos
  have hq : 0 < q := D.chronologicalExteriorFlowSeparationTime_pos t ht
  have hmsqrt : m ≤ Real.sqrt q := min_le_right _ _
  have hm : 0 < m := lt_min
    (lt_min
      (lt_min
        (D.chronologicalEventEmbeddedShrink t ht).radius_pos
        (D.position.eventBracket t ht).modelRadius_pos)
      (Real.sqrt_pos.2
        (D.chronologicalCriticalExteriorTimeField t ht).safeTime_pos))
    (Real.sqrt_pos.2 hq)
  have hmnonneg : 0 ≤ m := hm.le
  have hmsq : m ^ 2 ≤ q := by
    calc
      m ^ 2 ≤ (Real.sqrt q) ^ 2 :=
        (sq_le_sq₀ hmnonneg (Real.sqrt_nonneg q)).2 hmsqrt
      _ = q := Real.sq_sqrt hq.le
  have hhalf : (m / 2) ^ 2 ≤ q / 4 := by
    nlinarith
  have hqeq : q * (b + 1) = rho := by
    dsimp [q, chronologicalExteriorFlowSeparationTime, b, rho]
    exact div_mul_cancel₀ _ (by nlinarith)
  have hbq : b * q < rho := by
    nlinarith
  have hbhalf : b * (m / 2) ^ 2 ≤ b * (q / 4) :=
    mul_le_mul_of_nonneg_left hhalf hb
  change b * (m / 2) ^ 2 < rho / 2
  nlinarith

/-- Every point of the distinguished definite circle lies in the inner half
of the complete-cover ball at the chosen chronological radius. -/
theorem chronologicalDefiniteCircle_dist_lt_half_cover
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) (theta : ℝ) :
    dist ((D.position.eventModel t ht).definiteCircle
        (D.chronologicalWindowRadius t ht) theta)
        (D.position.eventCenter t ht) <
      (D.position.eventModel t ht).fiberCoverRadius / 2 := by
  apply D.chronologicalEventEmbeddedShrink_param_dist_lt_half_cover t ht
  rw [norm_definiteCircleParam
    (D.chronologicalWindowRadius_pos t ht).le]
  exact D.chronologicalWindowRadius_lt_embedded t ht

/-- The earlier standard-Morse level at the chosen chronological radius. -/
def chronologicalBeforeTime
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : ℝ :=
  tcoord (D.position.eventCenter t ht) -
    D.chronologicalWindowRadius t ht ^ 2

/-- The later standard-Morse level at the chosen chronological radius. -/
def chronologicalAfterTime
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : ℝ :=
  tcoord (D.position.eventCenter t ht) +
    D.chronologicalWindowRadius t ht ^ 2

theorem chronologicalBeforeTime_mem_beforeCenter
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalBeforeTime t ht ∈
      Ioo (D.position.eventBracket t ht).before
        (tcoord (D.position.eventCenter t ht)) := by
  let a := D.chronologicalWindowRadius t ht
  let B := D.position.eventBracket t ht
  have ha : 0 < a := D.chronologicalWindowRadius_pos t ht
  have haB : a < B.modelRadius :=
    D.chronologicalWindowRadius_lt_bracket t ht
  have hsq : a ^ 2 < B.modelRadius ^ 2 :=
    (sq_lt_sq₀ ha.le B.modelRadius_pos.le).2 haB
  constructor
  · rw [chronologicalBeforeTime, B.before_eq_center_sub_modelRadius_sq]
    exact sub_lt_sub_left hsq _
  · dsimp [chronologicalBeforeTime]
    exact sub_lt_self _ (sq_pos_of_pos ha)

theorem chronologicalAfterTime_mem_afterCenter
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalAfterTime t ht ∈
      Ioo (tcoord (D.position.eventCenter t ht))
        (D.position.eventBracket t ht).after := by
  let a := D.chronologicalWindowRadius t ht
  let B := D.position.eventBracket t ht
  have ha : 0 < a := D.chronologicalWindowRadius_pos t ht
  have haB : a < B.modelRadius :=
    D.chronologicalWindowRadius_lt_bracket t ht
  have hsq : a ^ 2 < B.modelRadius ^ 2 :=
    (sq_lt_sq₀ ha.le B.modelRadius_pos.le).2 haB
  constructor
  · dsimp [chronologicalAfterTime]
    exact lt_add_of_pos_right _ (sq_pos_of_pos ha)
  · rw [chronologicalAfterTime, B.after_eq_center_add_modelRadius_sq]
    simpa [a] using add_lt_add_left hsq
      (tcoord (D.position.eventCenter t ht))

theorem chronologicalBeforeTime_mem_bracket
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalBeforeTime t ht ∈
      Ioo (D.position.eventBracket t ht).before
        (D.position.eventBracket t ht).after := by
  have h := D.chronologicalBeforeTime_mem_beforeCenter t ht
  exact ⟨h.1, h.2.trans (D.position.eventBracket t ht).lt_after⟩

theorem chronologicalAfterTime_mem_bracket
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalAfterTime t ht ∈
      Ioo (D.position.eventBracket t ht).before
        (D.position.eventBracket t ht).after := by
  have h := D.chronologicalAfterTime_mem_afterCenter t ht
  exact ⟨(D.position.eventBracket t ht).before_lt.trans h.1, h.2⟩

theorem chronologicalBeforeTime_ne_eventTime
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalBeforeTime t ht ≠ t := by
  exact ne_of_lt ((D.chronologicalBeforeTime_mem_beforeCenter t ht).2.trans_eq
    (D.position.eventCenter_time t ht))

theorem chronologicalAfterTime_ne_eventTime
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalAfterTime t ht ≠ t := by
  apply ne_of_gt
  calc
    t = tcoord (D.position.eventCenter t ht) :=
      (D.position.eventCenter_time t ht).symm
    _ < D.chronologicalAfterTime t ht :=
      (D.chronologicalAfterTime_mem_afterCenter t ht).1

private theorem chronologicalInteriorTime_not_mem_eventTimes
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (s : ℝ)
    (hs : s ∈ Ioo (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after)
    (hne : s ≠ t) :
    s ∉ D.position.eventTimes := by
  intro hsEvent
  let v := D.position.eventCenter s hsEvent
  have hvCritical : v ∈ timeCritical D.signedOutput.cobordism.G :=
    (D.position.eventCenter_mem_coreCriticalPoints s hsEvent).1
  have hvInterval : tcoord v ∈ Icc
      (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after := by
    rw [D.position.eventCenter_time s hsEvent]
    exact ⟨hs.1.le, hs.2.le⟩
  have hvEq : v = D.position.eventCenter t ht :=
    (D.position.eventBracket t ht).isolates v hvCritical hvInterval
  have hvEq' : D.position.eventCenter s hsEvent =
      D.position.eventCenter t ht := by
    simpa [v] using hvEq
  apply hne
  calc
    s = tcoord (D.position.eventCenter s hsEvent) :=
      (D.position.eventCenter_time s hsEvent).symm
    _ = tcoord (D.position.eventCenter t ht) := congrArg tcoord hvEq'
    _ = t := D.position.eventCenter_time t ht

theorem chronologicalBeforeTime_regular
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    sliceRegular D.signedOutput.cobordism.G
      (D.chronologicalBeforeTime t ht) := by
  apply (D.position.sliceRegular_iff_not_mem_eventTimes _).2
  exact D.chronologicalInteriorTime_not_mem_eventTimes t ht _
    (D.chronologicalBeforeTime_mem_bracket t ht)
    (D.chronologicalBeforeTime_ne_eventTime t ht)

theorem chronologicalAfterTime_regular
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    sliceRegular D.signedOutput.cobordism.G
      (D.chronologicalAfterTime t ht) := by
  apply (D.position.sliceRegular_iff_not_mem_eventTimes _).2
  exact D.chronologicalInteriorTime_not_mem_eventTimes t ht _
    (D.chronologicalAfterTime_mem_bracket t ht)
    (D.chronologicalAfterTime_ne_eventTime t ht)

/-- The actual regular slice on the negative side of the production event. -/
def chronologicalBeforeSlice
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : FramedLevelSet n :=
  SlabTamedField.sliceFLSAt D.signedOutput.cobordism.toLevelCobordismData
    (D.chronologicalBeforeTime t ht)
    (D.chronologicalBeforeTime_regular t ht)

/-- The actual regular slice on the positive side of the production event. -/
def chronologicalAfterSlice
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) : FramedLevelSet n :=
  SlabTamedField.sliceFLSAt D.signedOutput.cobordism.toLevelCobordismData
    (D.chronologicalAfterTime t ht)
    (D.chronologicalAfterTime_regular t ht)

/-- For a minimum, the chronological after-slice is exactly the standard
positive local slice attached to the embedded event chart. -/
theorem chronologicalAfterSlice_eq_minimumPositiveSlice
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalAfterSlice t ht =
      (D.chronologicalEventEmbeddedShrink t ht).minimumPositiveSlice
        (D.chronologicalWindowRadius t ht)
        (D.chronologicalAfterTime_regular t ht) := by
  rfl

/-- For a maximum, the chronological before-slice is exactly the standard
negative local slice attached to the embedded event chart. -/
theorem chronologicalBeforeSlice_eq_maximumNegativeSlice
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes) :
    D.chronologicalBeforeSlice t ht =
      (D.chronologicalEventEmbeddedShrink t ht).maximumNegativeSlice
        (D.chronologicalWindowRadius t ht)
        (D.chronologicalBeforeTime_regular t ht) := by
  rfl

end ValueSeparatedSignedMorsePackage
end Submission
