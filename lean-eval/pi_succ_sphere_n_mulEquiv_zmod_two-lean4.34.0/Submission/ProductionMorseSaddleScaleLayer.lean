import Submission.ProductionMorseSaddleBeforeArcSatisfiability

/-!
# The saddle scale layer: changing the chart-boundary radius

Every object of the saddle band construction carries a *chart-boundary radius*
`ρ`, and the whole downstream chain is instantiated at the single value
`chronologicalSaddleBoundaryRadius`.  This file supplies the three tools which
let a proof move between two radii at a *fixed* level scale `a`:

* `range_saddleNegativeSpatialSegment_mono` / `…Positive…` — the local branch
  segments grow with the radius;
* `saddleNegativeBranchOrbitIndex_radius_eq` / `…Positive…` — **the branch
  orbit indices do not depend on the radius at all**.  Two radii give two
  different base points on the *same* local branch, hence the same component of
  the regular slice.  This is what makes a band built at one radius usable at
  another: the `SaddleFlowBandMarking` type only sees the orbit indices;
* `exists_smallRadius_cover` — the **cover descends to a smaller chart
  radius**: from
  `fiber ∩ ball center eps ⊆ M.param '' ball 0 ρ` and any `0 < ρ' < ρ` one gets
  an `eps' ∈ (0, eps]` with `fiber ∩ ball center eps' ⊆ M.param '' ball 0 ρ'`.
  The proof is the compactness of the closed parameter annulus
  `ρ' ≤ ‖u‖ ≤ ρ`, on which `M.param` stays a positive distance from the centre.

`exists_paramRadius_of_lt` records the companion fact that the chart image of a
small enough closed parameter ball is inside any prescribed ball around the
centre.

## The scale obstruction these tools expose

Together, the last two lemmas make the tension of the band construction
explicit and *quantitative*.  Write `d ρ'` for the minimum of
`dist (M.param u) center` over the annulus, so that `exists_smallRadius_cover`
returns `eps' ≤ d ρ'`, and write `Msup ρ'` for the maximum of
`dist (M.param u) center` over `‖u‖ ≤ ρ'`.  Since the sphere `‖u‖ = ρ'` lies in
both sets,

```
eps' ≤ d ρ' ≤ (min over ‖u‖ = ρ') ≤ (max over ‖u‖ = ρ') ≤ Msup ρ'
```

so `M.param '' closedBall 0 ρ' ⊆ ball center eps'` is **never** available for
the radius `ρ'` at which the cover holds.  `le_dist_boundaryEnd_of_cover` below
is the same statement in the form the band construction uses it: a cover at
chart radius `ρ` forces every chart-boundary end of parameter norm `ρ` on the
level to sit at distance `≥ eps` from the centre.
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

/-! ## Growth of the local branch segments in the radius -/

theorem range_saddleNegativeSpatialSegment_mono (T : M.EmbeddedShrink)
    (b : SaddleBranch) {ρ₁ ρ₂ a : ℝ} (hs0 : a ≠ 0)
    (hρ₁ : 0 < ρ₁) (ha₁ : a ^ 2 < ρ₁ ^ 2) (hρ₁rad : ρ₁ < T.radius)
    (hρ₂ : 0 < ρ₂) (ha₂ : a ^ 2 < ρ₂ ^ 2) (hρ₂rad : ρ₂ < T.radius)
    (hle : ρ₁ ≤ ρ₂) :
    Set.range (T.saddleNegativeSpatialSegment b ρ₁ a hρ₁ ha₁ hρ₁rad) ⊆
      Set.range (T.saddleNegativeSpatialSegment b ρ₂ a hρ₂ ha₂ hρ₂rad) := by
  rintro x ⟨u, rfl⟩
  have hx : T.saddleNegativeSpatialSegment b ρ₁ a hρ₁ ha₁ hρ₁rad u =
      spacePart (M.param (saddleNegativeSegmentParam b ρ₁ a u)) := rfl
  rw [hx]
  refine T.spacePart_param_mem_range_saddleNegativeSpatialSegment_of_norm_le b
    ρ₂ a hρ₂ ha₂ hρ₂rad _ ?_ ?_ ?_
  · exact morseQuadratic_pairToMorseParam_saddleNegativeArc b a _
  · exact signedBranch_saddleNegativeSegmentParam_apply_one_pos b hs0 u
  · exact (norm_saddleNegativeSegmentParam_le b hρ₁ ha₁ u).trans hle

theorem range_saddlePositiveSpatialSegment_mono (T : M.EmbeddedShrink)
    (b : SaddleBranch) {ρ₁ ρ₂ a : ℝ} (hs0 : a ≠ 0)
    (hρ₁ : 0 < ρ₁) (ha₁ : a ^ 2 < ρ₁ ^ 2) (hρ₁rad : ρ₁ < T.radius)
    (hρ₂ : 0 < ρ₂) (ha₂ : a ^ 2 < ρ₂ ^ 2) (hρ₂rad : ρ₂ < T.radius)
    (hle : ρ₁ ≤ ρ₂) :
    Set.range (T.saddlePositiveSpatialSegment b ρ₁ a hρ₁ ha₁ hρ₁rad) ⊆
      Set.range (T.saddlePositiveSpatialSegment b ρ₂ a hρ₂ ha₂ hρ₂rad) := by
  rintro x ⟨u, rfl⟩
  have hx : T.saddlePositiveSpatialSegment b ρ₁ a hρ₁ ha₁ hρ₁rad u =
      spacePart (M.param (saddlePositiveSegmentParam b ρ₁ a u)) := rfl
  rw [hx]
  refine T.spacePart_param_mem_range_saddlePositiveSpatialSegment_of_norm_le b
    ρ₂ a hρ₂ ha₂ hρ₂rad _ ?_ ?_ ?_
  · exact morseQuadratic_pairToMorseParam_saddlePositiveArc b a _
  · exact signedBranch_saddlePositiveSegmentParam_apply_zero_pos b hs0 u
  · exact (norm_saddlePositiveSegmentParam_le b hρ₁ ha₁ u).trans hle

/-! ## The branch orbit indices are radius independent -/

theorem saddleNegativeBranchBase_mem_range_segment (T : M.EmbeddedShrink)
    (b : SaddleBranch) {ρ₁ ρ₂ a : ℝ} (hs0 : a ≠ 0)
    (hρ₁ : 0 < ρ₁) (ha₁ : a ^ 2 < ρ₁ ^ 2)
    (hρ₂ : 0 < ρ₂) (ha₂ : a ^ 2 < ρ₂ ^ 2) (hρ₂rad : ρ₂ < T.radius)
    (hle : ρ₁ ≤ ρ₂) :
    spacePart (T.saddleNegativeBranchBase b ρ₁ a) ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ₂ a hρ₂ ha₂ hρ₂rad) := by
  have hx : T.saddleNegativeBranchBase b ρ₁ a =
      M.param (saddleNegativeBoundaryEndParam b .negative ρ₁ a) := rfl
  rw [hx]
  refine T.spacePart_param_mem_range_saddleNegativeSpatialSegment_of_norm_le b
    ρ₂ a hρ₂ ha₂ hρ₂rad _ ?_ ?_ ?_
  · exact morseQuadratic_pairToMorseParam_saddleNegativeArc b a _
  · exact (saddleNegativeBoundaryEndParam_quadrant b .negative hs0 ha₁).2
  · rw [norm_saddleNegativeBoundaryEndParam b .negative hρ₁ ha₁]
    exact hle

theorem saddlePositiveBranchBase_mem_range_segment (T : M.EmbeddedShrink)
    (b : SaddleBranch) {ρ₁ ρ₂ a : ℝ} (hs0 : a ≠ 0)
    (hρ₁ : 0 < ρ₁) (ha₁ : a ^ 2 < ρ₁ ^ 2)
    (hρ₂ : 0 < ρ₂) (ha₂ : a ^ 2 < ρ₂ ^ 2) (hρ₂rad : ρ₂ < T.radius)
    (hle : ρ₁ ≤ ρ₂) :
    spacePart (T.saddlePositiveBranchBase b ρ₁ a) ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ₂ a hρ₂ ha₂ hρ₂rad) := by
  have hx : T.saddlePositiveBranchBase b ρ₁ a =
      M.param (saddlePositiveBoundaryEndParam b .negative ρ₁ a) := rfl
  rw [hx]
  refine T.spacePart_param_mem_range_saddlePositiveSpatialSegment_of_norm_le b
    ρ₂ a hρ₂ ha₂ hρ₂rad _ ?_ ?_ ?_
  · exact morseQuadratic_pairToMorseParam_saddlePositiveArc b a _
  · exact (saddlePositiveBoundaryEndParam_quadrant b .negative hs0 ha₁).1
  · rw [norm_saddlePositiveBoundaryEndParam b .negative hρ₁ ha₁]
    exact hle

/-- **The negative branch orbit index does not depend on the chart-boundary
radius.**  Increasing the radius moves the base point along the *same* local
branch, so it stays in the same component of the regular slice. -/
theorem saddleNegativeBranchOrbitIndex_radius_le
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ₁ ρ₂ a : ℝ} (hs0 : a ≠ 0)
    (hρ₁ : 0 < ρ₁) (ha₁ : a ^ 2 < ρ₁ ^ 2) (hρ₁rad : ρ₁ < T.radius)
    (hρ₂ : 0 < ρ₂) (ha₂ : a ^ 2 < ρ₂ ^ 2) (hρ₂rad : ρ₂ < T.radius)
    (hle : ρ₁ ≤ ρ₂)
    (hreg : sliceRegular C.G (tcoord center - a ^ 2))
    (V : TamedField (T.saddleNegativeSlice a hreg)) :
    T.saddleNegativeBranchOrbitIndex hindex b ρ₁ a hρ₁ ha₁ hρ₁rad hreg V =
      T.saddleNegativeBranchOrbitIndex hindex b ρ₂ a hρ₂ ha₂ hρ₂rad hreg V := by
  obtain ⟨u, hu⟩ := T.saddleNegativeBranchBase_mem_range_segment b hs0 hρ₁ ha₁
    hρ₂ ha₂ hρ₂rad hle
  have hmem := T.saddleNegativeSpatialSegment_mem_branchOrbit hindex b ρ₂ a
    hρ₂ ha₂ hρ₂rad hreg V u
  rw [← V.orbitPoint_orbit
    (T.saddleNegativeBranchOrbitIndex hindex b ρ₂ a hρ₂ ha₂ hρ₂rad hreg V),
    hu] at hmem
  have hmem' : spacePart (T.saddleNegativeBranchBase b ρ₁ a) ∈
      V.orbit (spacePart (T.saddleNegativeBranchBase b ρ₂ a)) := hmem
  exact Subtype.ext (V.orbit_eq_of_mem hmem')

/-- **The positive branch orbit index does not depend on the chart-boundary
radius.** -/
theorem saddlePositiveBranchOrbitIndex_radius_le
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ₁ ρ₂ a : ℝ} (hs0 : a ≠ 0)
    (hρ₁ : 0 < ρ₁) (ha₁ : a ^ 2 < ρ₁ ^ 2) (hρ₁rad : ρ₁ < T.radius)
    (hρ₂ : 0 < ρ₂) (ha₂ : a ^ 2 < ρ₂ ^ 2) (hρ₂rad : ρ₂ < T.radius)
    (hle : ρ₁ ≤ ρ₂)
    (hreg : sliceRegular C.G (tcoord center + a ^ 2))
    (V : TamedField (T.saddlePositiveSlice a hreg)) :
    T.saddlePositiveBranchOrbitIndex hindex b ρ₁ a hρ₁ ha₁ hρ₁rad hreg V =
      T.saddlePositiveBranchOrbitIndex hindex b ρ₂ a hρ₂ ha₂ hρ₂rad hreg V := by
  obtain ⟨u, hu⟩ := T.saddlePositiveBranchBase_mem_range_segment b hs0 hρ₁ ha₁
    hρ₂ ha₂ hρ₂rad hle
  have hmem := T.saddlePositiveSpatialSegment_mem_branchOrbit hindex b ρ₂ a
    hρ₂ ha₂ hρ₂rad hreg V u
  rw [← V.orbitPoint_orbit
    (T.saddlePositiveBranchOrbitIndex hindex b ρ₂ a hρ₂ ha₂ hρ₂rad hreg V),
    hu] at hmem
  have hmem' : spacePart (T.saddlePositiveBranchBase b ρ₁ a) ∈
      V.orbit (spacePart (T.saddlePositiveBranchBase b ρ₂ a)) := hmem
  exact Subtype.ext (V.orbit_eq_of_mem hmem')

/-! ## The chart image of a small parameter ball -/

/-- **The chart image of a small enough closed parameter ball is inside any
prescribed ball around the centre.**  This is the continuity half of the scale
layer: `M.param 0 = center`, so the image shrinks to `{center}`. -/
theorem exists_paramRadius_ball (T : M.EmbeddedShrink) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < T.radius ∧
      ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ r →
        dist (M.param u) center < δ := by
  have hcont : ContinuousAt M.param 0 :=
    (T.param_differentiableAt 0 (by simpa using T.radius_pos)).continuousAt
  have hmet := Metric.continuousAt_iff.mp hcont δ hδ
  obtain ⟨δ', hδ', hball⟩ := hmet
  have hrp : 0 < T.radius := T.radius_pos
  refine ⟨min (δ' / 2) (T.radius / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
  intro u hu
  have hu' : dist u 0 < δ' := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt (hu.trans (min_le_left _ _)) (by linarith)
  have h := hball hu'
  rwa [M.param_zero] at h

/-! ## The cover descends to a smaller chart radius -/

/-- **A fiber cover at chart radius `ρ` descends to any smaller chart radius,
at the cost of a smaller ambient radius.**

The proof is the compactness of the closed parameter annulus
`ρ' ≤ ‖u‖ ≤ ρ`: on it the injective chart stays a positive distance `d` from
the centre, so a fiber point within `min eps d` of the centre cannot be a chart
point of the annulus. -/
theorem exists_smallRadius_cover (T : M.EmbeddedShrink) {ρ' ρ eps : ℝ}
    (hρ' : 0 < ρ') (hlt : ρ' < ρ) (hρrad : ρ < T.radius) (heps : 0 < eps)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v) :
    ∃ eps' : ℝ, 0 < eps' ∧ eps' ≤ eps ∧
      ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
        dist v center < eps' → C.G v = 0 →
        ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ' ∧ M.param u = v := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {u : EuclideanSpace ℝ (Fin 2) | ρ' ≤ ‖u‖} ∩
      {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ≤ ρ} with hK
  have hKclosed : IsClosed K :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hKcomp : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ).of_isClosed_subset
      hKclosed (fun u hu => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hu.2)
  have hKne : K.Nonempty := by
    refine ⟨EuclideanSpace.single (0 : Fin 2) ρ', ?_, ?_⟩
    · show ρ' ≤ ‖EuclideanSpace.single (0 : Fin 2) ρ'‖
      rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hρ']
    · show ‖EuclideanSpace.single (0 : Fin 2) ρ'‖ ≤ ρ
      rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hρ']
      exact hlt.le
  have hcontOn : ContinuousOn
      (fun u : EuclideanSpace ℝ (Fin 2) => dist (M.param u) center) K := by
    intro u hu
    have hnorm : ‖u‖ ≤ ρ := hu.2
    have h1 : ContinuousAt
        (fun z : EuclideanSpace ℝ (Fin 2) => dist (M.param z) center) u :=
      Filter.Tendsto.dist
        (T.param_differentiableAt u (lt_of_le_of_lt hnorm hρrad)).continuousAt
        tendsto_const_nhds
    exact h1.continuousWithinAt
  obtain ⟨u₀, hu₀K, hu₀min⟩ := hKcomp.exists_isMinOn hKne hcontOn
  have hball : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ ρ →
      w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt hρrad
  have hzeroball : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    rw [Metric.mem_ball, dist_self]
    exact T.radius_pos
  have hu₀ne : u₀ ≠ 0 := by
    intro h
    have : ρ' ≤ ‖u₀‖ := hu₀K.1
    rw [h, norm_zero] at this
    linarith
  have hdpos : 0 < dist (M.param u₀) center := by
    rw [dist_pos]
    intro hEq
    apply hu₀ne
    apply T.param_injOn (hball _ hu₀K.2) hzeroball
    rw [hEq, M.param_zero]
  refine ⟨min eps (dist (M.param u₀) center), lt_min heps hdpos,
    min_le_left _ _, ?_⟩
  intro v hv hfib
  obtain ⟨u, hu, hup⟩ := hcover v (lt_of_lt_of_le hv (min_le_left _ _)) hfib
  refine ⟨u, ?_, hup⟩
  by_contra hnot
  rw [not_lt] at hnot
  have huK : u ∈ K := ⟨hnot, hu.le⟩
  have hmin : dist (M.param u₀) center ≤ dist (M.param u) center :=
    hu₀min huK
  rw [hup] at hmin
  have := lt_of_lt_of_le hv (min_le_right eps (dist (M.param u₀) center))
  linarith

/-! ## Why the converse containment is unavailable at the cover radius -/

/-- **A cover at chart radius `ρ` forces every chart-boundary end of parameter
norm `ρ` to lie at distance at least `eps` from the centre.**

This is the precise obstruction to the metric input
`M.param '' closedBall 0 ρ ⊆ ball center eps` that every route to the before-arc
covering statement asks for: the two ends of each local branch segment at radius
`ρ` are chart points of parameter norm exactly `ρ` on the level, and they are
*outside* the ball of radius `eps`.  So the chart image of the closed parameter
ball of radius `ρ` is never contained in `ball center eps`, for **any** `eps`
for which the cover holds. -/
theorem le_dist_of_cover_of_norm_eq (T : M.EmbeddedShrink) {ρ eps : ℝ}
    (hρrad : ρ < T.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = ρ)
    (hfib : C.G (M.param w) = 0) :
    eps ≤ dist (M.param w) center := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨u, hu, hup⟩ := hcover (M.param w) hlt hfib
  have hball : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ ρ →
      z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt hρrad
  have : u = w := T.param_injOn (hball _ hu.le) (hball _ hw.le) hup
  rw [this, hw] at hu
  exact lt_irrefl _ hu

/-- **The boundary-end form.**  The four negative chart-boundary ends at radius
`ρ` are outside the ball of radius `eps` whenever the cover holds at `(ρ, eps)`.
-/
theorem le_dist_saddleNegativeBoundaryEnd_of_cover (T : M.EmbeddedShrink)
    (b e : SaddleBranch) {ρ a eps : ℝ} (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v) :
    eps ≤ dist (M.saddleNegativeBoundaryEnd b e ρ a) center := by
  have hfib : C.G (M.saddleNegativeBoundaryEnd b e ρ a) = 0 :=
    M.saddleNegativeBoundaryEnd_fiber b e hρ ha (hρrad.trans_le T.radius_le)
  exact T.le_dist_of_cover_of_norm_eq hρrad hcover
    (norm_saddleNegativeBoundaryEndParam b e hρ ha) hfib

/-- **The positive counterpart.** -/
theorem le_dist_saddlePositiveBoundaryEnd_of_cover (T : M.EmbeddedShrink)
    (b e : SaddleBranch) {ρ a eps : ℝ} (hρ : 0 < ρ) (ha : a ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v) :
    eps ≤ dist (M.saddlePositiveBoundaryEnd b e ρ a) center := by
  have hfib : C.G (M.saddlePositiveBoundaryEnd b e ρ a) = 0 :=
    M.saddlePositiveBoundaryEnd_fiber b e hρ ha (hρrad.trans_le T.radius_le)
  exact T.le_dist_of_cover_of_norm_eq hρrad hcover
    (norm_saddlePositiveBoundaryEndParam b e hρ ha) hfib

/-! ## The parameter-localized cover -/

/-- **A local fiber cover at chart radius `R` around a chart point can be
localized in the parameter as well.**

If every fiber point within `margin` of `M.param u₀` is a chart point of
parameter norm below `R`, then for every prescribed parameter accuracy `r₀`
there is a smaller ambient `margin'` for which the parameter is moreover within
`r₀` of `u₀`.  Same annulus-compactness proof as `exists_smallRadius_cover`.

This is the sharp form of the endpoint capture the band construction needs: it
says the backward slab flow of a chart-boundary end of parameter norm `ρ` is a
chart point of parameter norm at most `ρ + r₀` — for the flow displacement small
enough — and hence lies on the local branch segment of *any* radius strictly
above `ρ`. -/
theorem exists_localRadius_cover (T : M.EmbeddedShrink)
    {u₀ : EuclideanSpace ℝ (Fin 2)} {R r₀ margin : ℝ}
    (hR : R < T.radius) (hu₀ : ‖u₀‖ ≤ R) (hr₀ : 0 < r₀) (hmargin : 0 < margin)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v (M.param u₀) < margin → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < R ∧ M.param u = v) :
    ∃ margin' : ℝ, 0 < margin' ∧ margin' ≤ margin ∧
      ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
        dist v (M.param u₀) < margin' → C.G v = 0 →
        ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < R ∧ dist u u₀ < r₀ ∧
          M.param u = v := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {u : EuclideanSpace ℝ (Fin 2) | ‖u‖ ≤ R} ∩
      {u : EuclideanSpace ℝ (Fin 2) | r₀ ≤ dist u u₀} with hK
  have hKclosed : IsClosed K :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hKcomp : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).of_isClosed_subset
      hKclosed (fun u hu => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hu.1)
  have hball : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ R →
      w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt hR
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨margin, hmargin, le_rfl, ?_⟩
    intro v hv hfib
    obtain ⟨u, hu, hup⟩ := hcover v hv hfib
    refine ⟨u, hu, ?_, hup⟩
    by_contra hnot
    rw [not_lt] at hnot
    have : u ∈ K := ⟨hu.le, hnot⟩
    rw [hKe] at this
    exact this
  · have hcontOn : ContinuousOn
        (fun u : EuclideanSpace ℝ (Fin 2) =>
          dist (M.param u) (M.param u₀)) K := by
      intro u hu
      have hnorm : ‖u‖ ≤ R := hu.1
      have h1 : ContinuousAt
          (fun z : EuclideanSpace ℝ (Fin 2) =>
            dist (M.param z) (M.param u₀)) u :=
        Filter.Tendsto.dist
          (T.param_differentiableAt u (lt_of_le_of_lt hnorm hR)).continuousAt
          tendsto_const_nhds
      exact h1.continuousWithinAt
    obtain ⟨w₀, hw₀K, hw₀min⟩ := hKcomp.exists_isMinOn hKne hcontOn
    have hw₀ne : w₀ ≠ u₀ := by
      intro h
      have h2 : r₀ ≤ dist w₀ u₀ := hw₀K.2
      rw [h, dist_self] at h2
      linarith
    have hdpos : 0 < dist (M.param w₀) (M.param u₀) := by
      rw [dist_pos]
      intro hEq
      exact hw₀ne (T.param_injOn (hball _ hw₀K.1) (hball _ hu₀) hEq)
    refine ⟨min margin (dist (M.param w₀) (M.param u₀)),
      lt_min hmargin hdpos, min_le_left _ _, ?_⟩
    intro v hv hfib
    obtain ⟨u, hu, hup⟩ :=
      hcover v (lt_of_lt_of_le hv (min_le_left _ _)) hfib
    refine ⟨u, hu, ?_, hup⟩
    by_contra hnot
    rw [not_lt] at hnot
    have huK : u ∈ K := ⟨hu.le, hnot⟩
    have hmin : dist (M.param w₀) (M.param u₀) ≤
        dist (M.param u) (M.param u₀) := hw₀min huK
    rw [hup] at hmin
    have := lt_of_lt_of_le hv
      (min_le_right margin (dist (M.param w₀) (M.param u₀)))
    linarith

/-! ## Points of a branch orbit off the local segment are far -/

/-- **Every point of a negative branch orbit which is not on that branch's own
local segment is at distance at least the cover radius from the centre.**

This is the first half of the before-arc covering argument, in its final form:
the complement of the local segment in the before component is entirely outside
the ball of radius `eps`, hence entirely inside the region where the exterior
slab flow has unit time speed. -/
theorem le_dist_of_saddleNegativeBranchOrbit_not_mem_segment
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hs0 : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center - s ^ 2))
    (V : TamedField (T.saddleNegativeSlice s hreg))
    (hne : T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hreg V ≠
      T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hreg V)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hfib : C.G x = 0)
    (htime : tcoord x = tcoord center - s ^ 2)
    (horb : spacePart x ∈
      ((T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V :
        V.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hseg : spacePart x ∉
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad)) :
    eps ≤ dist x center := by
  refine le_dist_center_of_saddleNegative_chart_avoid hindex
    (hρrad.trans_le T.radius_le) hcover hfib htime ?_
  intro u hquad hnorm hEq
  apply hseg
  rw [← hEq]
  refine T.spacePart_param_mem_own_saddleNegativeSpatialSegment hindex b ρ s
    hρ hs0 hs hρrad hreg V hne u hquad hnorm.le ?_
  rw [hEq]
  exact horb

/-- **The positive-slice counterpart.** -/
theorem le_dist_of_saddlePositiveBranchOrbit_not_mem_segment
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle) (b : SaddleBranch)
    {ρ eps s : ℝ} (hρ : 0 < ρ) (hs0 : 0 < s) (hs : s ^ 2 < ρ ^ 2)
    (hρrad : ρ < T.radius)
    (hreg : sliceRegular C.G (tcoord center + s ^ 2))
    (V : TamedField (T.saddlePositiveSlice s hreg))
    (hne : T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
        hreg V ≠
      T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
        hreg V)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hfib : C.G x = 0)
    (htime : tcoord x = tcoord center + s ^ 2)
    (horb : spacePart x ∈
      ((T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V :
        V.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hseg : spacePart x ∉
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad)) :
    eps ≤ dist x center := by
  refine le_dist_center_of_saddlePositive_chart_avoid hindex
    (hρrad.trans_le T.radius_le) hcover hfib htime ?_
  intro u hquad hnorm hEq
  apply hseg
  rw [← hEq]
  refine T.spacePart_param_mem_own_saddlePositiveSpatialSegment hindex b ρ s
    hρ hs0 hs hρrad hreg V hne u hquad hnorm.le ?_
  rw [hEq]
  exact horb

end StandardMorseEventAt.EmbeddedShrink

end Submission
