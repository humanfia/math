import Submission.ProductionMorseSaddleConnectorReading

/-!
# Quadrant confinement of the eight band arcs

The winding of `SaddleFlowBandMarking.ambientBandCurve` in the event chart is
decided by which coordinate half-axes its eight arcs cross.  This file proves
the two half of that bookkeeping which are pure local geometry:

* **The four local segments each cross exactly one half-axis.**
  `saddlePositiveSegmentParam b ρ s u = (signedBranch b √(s² + c²), c)` with
  `c = saddleSegmentCoordinate ρ s u = (2u - 1) · saddleBoundaryParameter ρ s`.
  So the first coordinate keeps the sign of `b` throughout
  (`signedBranch_saddlePositiveSegmentParam_apply_zero_pos`) while the second
  runs strictly monotonically from `-β` to `+β`
  (`saddleSegmentCoordinate_strictMono`), vanishing exactly at the midpoint.
  The negative level is the mirror image: it keeps the sign of `b` in its
  *second* coordinate and sweeps its first.

  In particular the two levels sweep in *opposite* angular senses.  On the
  positive level the branch `b = .negative` runs `(-α, -β) → (-α, β)`, i.e.
  third quadrant to second — clockwise; on the negative level the same label
  runs `(-β, -α) → (β, -α)`, third quadrant to fourth — counterclockwise.  This
  is the origin of the sign asymmetry recorded in
  `ProductionMorseSaddleRebasedSignedCapstone`.

* **The four connectors cross none.**  `exists_saddleEndpointLevelParamCapture`
  already produces, for every point of a connector flow line, a chart parameter
  in the *open* quadrant `(p.1, p.2)` of the marked end it issues from.
  `exists_chartMap_flowLine_quadrant` upgrades that to the continuous chart map,
  by the same injectivity argument that
  `exists_continuous_chartParam_of_param_image_ne_zero` uses: the continuously
  chosen parameter *is* the pointwise one.

Together: the band circuit meets each of the four half-axes exactly once, so its
chart winding is `± 1`, with the sign of the crossing of the negative `x`-axis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric Filter
open scoped Topology unitInterval

namespace Submission

/-! ## Signs -/

@[simp] theorem signedBranch_signedBranch (b : SaddleBranch) (x : ℝ) :
    signedBranch b (signedBranch b x) = x := by
  cases b <;> simp [signedBranch]

@[simp] theorem signedBranch_zero (b : SaddleBranch) :
    signedBranch b (0 : ℝ) = 0 := by
  cases b <;> simp [signedBranch]

/-! ## The local segments in coordinates -/

@[simp] theorem saddlePositiveSegmentParam_apply_zero
    (b : SaddleBranch) (ρ s : ℝ) (u : I) :
    saddlePositiveSegmentParam b ρ s u 0 =
      signedBranch b (Real.sqrt (s ^ 2 + saddleSegmentCoordinate ρ s u ^ 2)) :=
  pairToMorseParam_apply_zero _

@[simp] theorem saddlePositiveSegmentParam_apply_one
    (b : SaddleBranch) (ρ s : ℝ) (u : I) :
    saddlePositiveSegmentParam b ρ s u 1 = saddleSegmentCoordinate ρ s u :=
  pairToMorseParam_apply_one _

@[simp] theorem saddleNegativeSegmentParam_apply_zero
    (b : SaddleBranch) (ρ s : ℝ) (u : I) :
    saddleNegativeSegmentParam b ρ s u 0 = saddleSegmentCoordinate ρ s u :=
  pairToMorseParam_apply_zero _

@[simp] theorem saddleNegativeSegmentParam_apply_one
    (b : SaddleBranch) (ρ s : ℝ) (u : I) :
    saddleNegativeSegmentParam b ρ s u 1 =
      signedBranch b (Real.sqrt (s ^ 2 + saddleSegmentCoordinate ρ s u ^ 2)) :=
  pairToMorseParam_apply_one _

/-- **A positive local branch segment never crosses the `y`-axis**: its first
coordinate keeps the sign of its branch label throughout. -/
theorem signedBranch_saddlePositiveSegmentParam_apply_zero_pos
    (b : SaddleBranch) {ρ s : ℝ} (hs : s ≠ 0) (u : I) :
    0 < signedBranch b (saddlePositiveSegmentParam b ρ s u 0) := by
  rw [saddlePositiveSegmentParam_apply_zero, signedBranch_signedBranch]
  apply Real.sqrt_pos.mpr
  have : 0 < s ^ 2 := by positivity
  nlinarith [sq_nonneg (saddleSegmentCoordinate ρ s u)]

/-- **A negative local branch segment never crosses the `x`-axis.** -/
theorem signedBranch_saddleNegativeSegmentParam_apply_one_pos
    (b : SaddleBranch) {ρ s : ℝ} (hs : s ≠ 0) (u : I) :
    0 < signedBranch b (saddleNegativeSegmentParam b ρ s u 1) := by
  rw [saddleNegativeSegmentParam_apply_one, signedBranch_signedBranch]
  apply Real.sqrt_pos.mpr
  have : 0 < s ^ 2 := by positivity
  nlinarith [sq_nonneg (saddleSegmentCoordinate ρ s u)]

/-- **The transverse coordinate of a local segment is strictly monotone**, so
the segment crosses its own transverse axis exactly once. -/
theorem saddleSegmentCoordinate_strictMono {ρ s : ℝ}
    (hβ : 0 < saddleBoundaryParameter ρ s) :
    StrictMono (saddleSegmentCoordinate ρ s) := by
  intro u v huv
  have h : (u : ℝ) < (v : ℝ) := huv
  unfold saddleSegmentCoordinate
  have h2 : 2 * (u : ℝ) - 1 < 2 * (v : ℝ) - 1 := by linarith
  nlinarith [h2, hβ]

theorem saddleBoundaryParameter_pos {ρ s : ℝ} (hs : s ^ 2 < ρ ^ 2) :
    0 < saddleBoundaryParameter ρ s := by
  apply Real.sqrt_pos.mpr
  have : 0 < ρ ^ 2 - s ^ 2 := by linarith
  positivity

/-- The segment starts on the negative side of its transverse axis. -/
theorem saddleSegmentCoordinate_zero_neg {ρ s : ℝ} (hs : s ^ 2 < ρ ^ 2) :
    saddleSegmentCoordinate ρ s 0 < 0 := by
  rw [saddleSegmentCoordinate_zero]
  have := saddleBoundaryParameter_pos hs
  simp only [signedBranch]
  linarith

/-- The segment ends on the positive side of its transverse axis. -/
theorem saddleSegmentCoordinate_one_pos {ρ s : ℝ} (hs : s ^ 2 < ρ ^ 2) :
    0 < saddleSegmentCoordinate ρ s 1 := by
  rw [saddleSegmentCoordinate_one]
  have := saddleBoundaryParameter_pos hs
  simpa [signedBranch] using this

/-! ## The two levels sweep opposite angular senses -/

/-- The planar cross product, whose sign is the angular sense in which a
half-plane-confined chord is traversed. -/
def paramCross (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

/-- **The chord of a positive local branch segment.**  Its sign is the sign of
the branch label. -/
theorem paramCross_saddlePositiveSegmentParam_endpoints
    (b : SaddleBranch) (ρ s : ℝ) :
    paramCross (saddlePositiveSegmentParam b ρ s 0)
        (saddlePositiveSegmentParam b ρ s 1) =
      2 * saddleBoundaryParameter ρ s *
        signedBranch b
          (Real.sqrt (s ^ 2 + saddleBoundaryParameter ρ s ^ 2)) := by
  unfold paramCross
  simp only [saddlePositiveSegmentParam_apply_zero,
    saddlePositiveSegmentParam_apply_one, saddleSegmentCoordinate_zero,
    saddleSegmentCoordinate_one, signedBranch_sq]
  cases b <;> simp only [signedBranch] <;> ring

/-- **The chord of a negative local branch segment.**  Its sign is the
*opposite* of the branch label's.  This single sign flip — a consequence of
`saddlePositiveArc` being parametrized by `y` and `saddleNegativeArc` by `x` —
is why the pinned merge band and the pinned split band wind around the saddle
centre in opposite directions. -/
theorem paramCross_saddleNegativeSegmentParam_endpoints
    (b : SaddleBranch) (ρ s : ℝ) :
    paramCross (saddleNegativeSegmentParam b ρ s 0)
        (saddleNegativeSegmentParam b ρ s 1) =
      -(2 * saddleBoundaryParameter ρ s *
        signedBranch b
          (Real.sqrt (s ^ 2 + saddleBoundaryParameter ρ s ^ 2))) := by
  unfold paramCross
  simp only [saddleNegativeSegmentParam_apply_zero,
    saddleNegativeSegmentParam_apply_one, saddleSegmentCoordinate_zero,
    saddleSegmentCoordinate_one, signedBranch_sq]
  cases b <;> simp only [signedBranch] <;> ring

/-- **The asymmetry, in one line.**  The two local segments carrying the same
branch label sweep opposite angular senses. -/
theorem paramCross_saddleSegmentParam_endpoints_opposite
    (b : SaddleBranch) (ρ s : ℝ) :
    paramCross (saddleNegativeSegmentParam b ρ s 0)
        (saddleNegativeSegmentParam b ρ s 1) =
      -paramCross (saddlePositiveSegmentParam b ρ s 0)
        (saddlePositiveSegmentParam b ρ s 1) := by
  rw [paramCross_saddleNegativeSegmentParam_endpoints,
    paramCross_saddlePositiveSegmentParam_endpoints]

/-- **The rebased base label sweeps clockwise on the positive level.**  Both
rebased parametrizations are based at the `.negative` segment, and on the
positive level that segment's chord has negative cross product: it runs from
the third quadrant to the second. -/
theorem paramCross_saddlePositiveSegmentParam_negative_neg
    {ρ s : ℝ} (hs0 : s ≠ 0) (hs : s ^ 2 < ρ ^ 2) :
    paramCross (saddlePositiveSegmentParam .negative ρ s 0)
      (saddlePositiveSegmentParam .negative ρ s 1) < 0 := by
  rw [paramCross_saddlePositiveSegmentParam_endpoints]
  have hβ : 0 < saddleBoundaryParameter ρ s := saddleBoundaryParameter_pos hs
  have hA : 0 < Real.sqrt (s ^ 2 + saddleBoundaryParameter ρ s ^ 2) := by
    apply Real.sqrt_pos.mpr
    have : 0 < s ^ 2 := by positivity
    nlinarith [sq_nonneg (saddleBoundaryParameter ρ s)]
  simp only [signedBranch]
  nlinarith [hβ, hA]

/-- **The rebased base label sweeps counterclockwise on the negative level.** -/
theorem paramCross_saddleNegativeSegmentParam_negative_pos
    {ρ s : ℝ} (hs0 : s ≠ 0) (hs : s ^ 2 < ρ ^ 2) :
    0 < paramCross (saddleNegativeSegmentParam .negative ρ s 0)
      (saddleNegativeSegmentParam .negative ρ s 1) := by
  rw [paramCross_saddleSegmentParam_endpoints_opposite]
  have := paramCross_saddlePositiveSegmentParam_negative_neg hs0 hs
  linarith

/-! ## Quadrant of the marked chart-boundary ends -/

@[simp] theorem saddlePositiveBoundaryEndParam_apply_zero
    (b e : SaddleBranch) (ρ s : ℝ) :
    saddlePositiveBoundaryEndParam b e ρ s 0 =
      signedBranch b (Real.sqrt (s ^ 2 +
        signedBranch e (saddleBoundaryParameter ρ s) ^ 2)) :=
  pairToMorseParam_apply_zero _

@[simp] theorem saddlePositiveBoundaryEndParam_apply_one
    (b e : SaddleBranch) (ρ s : ℝ) :
    saddlePositiveBoundaryEndParam b e ρ s 1 =
      signedBranch e (saddleBoundaryParameter ρ s) :=
  pairToMorseParam_apply_one _

@[simp] theorem saddleNegativeBoundaryEndParam_apply_zero
    (b e : SaddleBranch) (ρ s : ℝ) :
    saddleNegativeBoundaryEndParam b e ρ s 0 =
      signedBranch e (saddleBoundaryParameter ρ s) :=
  pairToMorseParam_apply_zero _

@[simp] theorem saddleNegativeBoundaryEndParam_apply_one
    (b e : SaddleBranch) (ρ s : ℝ) :
    saddleNegativeBoundaryEndParam b e ρ s 1 =
      signedBranch b (Real.sqrt (s ^ 2 +
        signedBranch e (saddleBoundaryParameter ρ s) ^ 2)) :=
  pairToMorseParam_apply_one _

/-- **Each of the four positive chart-boundary ends lies in the open quadrant
named by its two labels.** -/
theorem saddlePositiveBoundaryEndParam_quadrant
    (b e : SaddleBranch) {ρ s : ℝ} (hs0 : s ≠ 0) (hs : s ^ 2 < ρ ^ 2) :
    0 < signedBranch b (saddlePositiveBoundaryEndParam b e ρ s 0) ∧
      0 < signedBranch e (saddlePositiveBoundaryEndParam b e ρ s 1) := by
  constructor
  · rw [saddlePositiveBoundaryEndParam_apply_zero, signedBranch_signedBranch]
    apply Real.sqrt_pos.mpr
    have : 0 < s ^ 2 := by positivity
    nlinarith [sq_nonneg (signedBranch e (saddleBoundaryParameter ρ s))]
  · rw [saddlePositiveBoundaryEndParam_apply_one, signedBranch_signedBranch]
    exact saddleBoundaryParameter_pos hs

/-- **Each of the four negative chart-boundary ends lies in the open quadrant
named by its two labels.** -/
theorem saddleNegativeBoundaryEndParam_quadrant
    (b e : SaddleBranch) {ρ s : ℝ} (hs0 : s ≠ 0) (hs : s ^ 2 < ρ ^ 2) :
    0 < signedBranch e (saddleNegativeBoundaryEndParam b e ρ s 0) ∧
      0 < signedBranch b (saddleNegativeBoundaryEndParam b e ρ s 1) := by
  constructor
  · rw [saddleNegativeBoundaryEndParam_apply_zero, signedBranch_signedBranch]
    exact saddleBoundaryParameter_pos hs
  · rw [saddleNegativeBoundaryEndParam_apply_one, signedBranch_signedBranch]
    apply Real.sqrt_pos.mpr
    have : 0 < s ^ 2 := by positivity
    nlinarith [sq_nonneg (signedBranch e (saddleBoundaryParameter ρ s))]

/-! ## Continuous chart parameters carrying a pointwise property -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **Any pointwise property of the chart parameters transfers to the
continuous choice.**  Because the chart is injective on the ball of radius
`T.radius`, the continuously chosen parameter *is* the pointwise one.

This is `exists_continuous_chartParam_of_param_image_ne_zero` with the
non-vanishing hypothesis replaced by an arbitrary predicate. -/
theorem exists_continuous_chartParam_of_param_image_prop
    (T : M.EmbeddedShrink) {r : ℝ} (hr : r < T.radius)
    (ζ : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (P : EuclideanSpace ℝ (Fin 2) → Prop)
    (hmem : ∀ u : I, ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ r ∧ P v ∧
      M.param v = ζ u) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ r) ∧
      (∀ u : I, P (η u)) ∧ (∀ u : I, M.localPoint (η u) = ζ u) := by
  obtain ⟨η, hle, hchart⟩ :=
    T.exists_continuous_chartParam_of_param_image hr ζ
      (fun u => by obtain ⟨v, hv, _, hpv⟩ := hmem u; exact ⟨v, hv, hpv⟩)
  refine ⟨η, hle, fun u => ?_, hchart⟩
  obtain ⟨v, hv, hvP, hpv⟩ := hmem u
  have hball : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ≤ r →
      w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt hr
  have heq : η u = v :=
    T.param_injOn (hball _ (hle u)) (hball _ hv) ((hchart u).trans hpv.symm)
  rw [heq]
  exact hvP

end StandardMorseEventAt.EmbeddedShrink

/-! ## The connectors stay inside one open quadrant -/

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- **A band connector reads in one open quadrant of the event chart.**

This is `exists_chartMap_flowLine` keeping the two sign conclusions of
`exists_saddleEndpointLevelParamCapture`.  Since the connector's chart
parameter never meets either coordinate axis, the connector crosses no
coordinate half-axis, and therefore contributes no half-axis crossing to the
winding of the band circuit. -/
theorem exists_chartMap_flowLine_quadrant
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (L : ChronologicalSaddleEndpointLocalFiberCover
      (D := D) (t := t) (ht := ht))
    {K : Set (EuclideanSpace ℝ (Fin (n + 2)))}
    (R : CompactTimeTamedField
      D.signedOutput.cobordism.toLevelCobordismData K)
    (p : SaddleBranch × SaddleBranch)
    {x₀ : EuclideanSpace ℝ (Fin (n + 2))} (hx₀K : x₀ ∈ K)
    (hx₀fiber : D.signedOutput.cobordism.G x₀ = 0)
    (dt : C(I, ℝ)) (hd : ∀ w : I, |dt w| ≤ R.safeTime)
    (hclose : ∀ w : I, dist x₀
        ((D.position.eventModel t ht).saddleCriticalBoundaryEnd p
          (D.chronologicalSaddleBoundaryRadius t ht)) +
        (R.base.bound : ℝ) * |dt w| <
      D.chronologicalSaddleRecoveryMargin t ht L p)
    (ζ : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hζ : ∀ w : I, ζ w = R.base.flow x₀ (dt w)) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)),
      (∀ w : I, ‖η w‖ ≤ D.chronologicalSaddleEndpointParamRadius t ht) ∧
      (∀ w : I, 0 < signedBranch p.1 (η w 0)) ∧
      (∀ w : I, 0 < signedBranch p.2 (η w 1)) ∧
      (∀ w : I, η w ≠ 0) ∧
      (∀ w : I, (D.position.eventModel t ht).localPoint (η w) = ζ w) := by
  have hcap : ∀ w : I, ∃ v : EuclideanSpace ℝ (Fin 2),
      ‖v‖ ≤ D.chronologicalSaddleEndpointParamRadius t ht ∧
      (0 < signedBranch p.1 (v 0) ∧ 0 < signedBranch p.2 (v 1)) ∧
      (D.position.eventModel t ht).param v = ζ w := by
    intro w
    obtain ⟨u, hu, hup, hs1, hs2⟩ :=
      D.exists_saddleEndpointLevelParamCapture t ht hindex L R p hx₀K hx₀fiber
        (hd w) (hclose w)
    exact ⟨u, hu.le, ⟨hs1, hs2⟩, by rw [hup, hζ w]⟩
  obtain ⟨η, hle, hquad, hchart⟩ :=
    (D.chronologicalEventEmbeddedShrink t
        ht).exists_continuous_chartParam_of_param_image_prop
      (D.chronologicalSaddleEndpointParamRadius_lt_embedded t ht) ζ
      (fun v => 0 < signedBranch p.1 (v 0) ∧ 0 < signedBranch p.2 (v 1)) hcap
  refine ⟨η, hle, fun w => (hquad w).1, fun w => (hquad w).2, fun w => ?_,
    hchart⟩
  intro hzero
  have h1 : (0 : ℝ) < signedBranch p.1 (η w 0) := (hquad w).1
  rw [hzero, show ((0 : EuclideanSpace ℝ (Fin 2)) 0) = (0 : ℝ) from rfl,
    signedBranch_zero] at h1
  exact lt_irrefl _ h1

end ValueSeparatedSignedMorsePackage

/-! ## The interface the two before arcs have to hit -/

section BeforeArcs

variable {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **A band arc which stays inside the complete-cover ball carries a chart
reading.**

This is the exact shape in which the two *before* complementary arcs become
readable, and it reduces their chart locality to a pure distance statement:
the closing half of `TamedField.arcClosedOrbitParam` on a transported exterior
cut stays within `eps` of the event centre.

The set-level containment in `Set.range (saddleNegativeSpatialSegment b …)`
that earlier plans asked for is *false*: the transported cut's endpoints are
slab-flow images of the after chart-boundary ends, so they sit within
`R.base.bound * 2 s ^ 2` of — not on — the before segment's endpoints.  What is
true, and what this lemma consumes, is only that the complementary arc does not
leave the chart. -/
theorem exists_chartReads_of_near_center (T : M.EmbeddedShrink)
    {ρ eps : ℝ} (hρrad : ρ < T.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.toLevelCobordismData.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    {x y : ↥C.toLevelCobordismData.regularPoints} (z : Path x y)
    (hfib : ∀ u : I,
      C.toLevelCobordismData.G (ambientOfRegularPath z u) = 0)
    (hnear : ∀ u : I, dist (ambientOfRegularPath z u) center < eps)
    (hcentre : ∀ u : I, ambientOfRegularPath z u ≠ center) :
    ∃ (p q : ℝ × ℝ) (w : Path p q), ChartReads M z w := by
  refine exists_chartReads_of_param_image T hρrad z (fun u => ?_) hcentre
  obtain ⟨v, hv, hpv⟩ := hcover _ (hnear u) (hfib u)
  exact ⟨v, hv.le, hpv⟩

end BeforeArcs

end Submission
