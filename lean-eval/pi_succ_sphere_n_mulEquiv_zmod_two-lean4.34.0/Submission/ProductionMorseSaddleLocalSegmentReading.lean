import Submission.ProductionMorseSaddleBandChartAssembly

/-!
# Chart readings of arcs which lie on a local branch segment

Four of the eight arcs of `SaddleFlowBandMarking.ambientBandLoop` are supposed
to be *chart local*: two of them — the complementary arcs of the after orbit at
the capture scale — are, by the band provenance, contained in the ranges of the
two local branch spatial segments
`StandardMorseEventAt.EmbeddedShrink.saddlePositiveSpatialSegment`, which are
literal `M.param` images of parameter norm `≤ ρ < T.radius ≤ M.radius`.

This file turns that set-level containment into an honest *continuous* chart
reading, which is what `BandChartPolar` asks for:

* `exists_continuous_preimage_of_injective_range` — an ambient family contained
  in the range of an injective continuous map out of the compact interval
  factors continuously through it.  (Injective continuous maps out of a compact
  space into a Hausdorff space are closed, hence embeddings; the factorisation
  is the inverse of the corestriction.)

* `exists_chartMap_of_saddlePositiveSpatialSegment` and its negative
  counterpart — from `spacePart (ζ u) ∈ Set.range (local segment)` and the
  level identity `tcoord (ζ u) = tcoord center ± s ^ 2` one gets a continuous
  nonvanishing chart map `η` of parameter norm `≤ ρ` with
  `M.localPoint ∘ η = ζ`.

* `chartReads_of_saddlePositiveSpatialSegment` and its negative counterpart —
  the resulting `ChartReads`, ready to be used as one of the eight fields of
  `BandChartPolar`.

Nothing here is specific to which arc of the band is being read: the input is
exactly "this arc lies on that local branch segment, at that level".
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## Continuous factorisation through an injective compact-domain map -/

/-- **Continuous factorisation.**  A continuous family whose values all lie in
the range of an injective continuous map out of the unit interval factors
through it continuously. -/
theorem exists_continuous_preimage_of_injective_range {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (seg : C(X, Y)) (hinj : Injective seg)
    (γ : C(I, Y)) (hmem : ∀ u : I, γ u ∈ Set.range seg) :
    ∃ φ : C(I, X), ∀ u : I, seg (φ u) = γ u := by
  classical
  set f : I → X := fun u => (hmem u).choose with hf
  have hfspec : ∀ u : I, seg (f u) = γ u := fun u => (hmem u).choose_spec
  have hcont : Continuous f := by
    rw [continuous_iff_isClosed]
    intro S hS
    have himg : IsClosed (seg '' S) :=
      ((hS.isCompact.image seg.continuous)).isClosed
    have hpre : f ⁻¹' S = γ ⁻¹' (seg '' S) := by
      ext u
      constructor
      · intro hu
        exact ⟨f u, hu, hfspec u⟩
      · rintro ⟨t, htS, hts⟩
        have : t = f u := hinj (hts.trans (hfspec u).symm)
        rwa [this] at htS
    rw [hpre]
    exact himg.preimage γ.continuous
  exact ⟨⟨f, hcont⟩, hfspec⟩

/-! ## Chart maps from the local branch segments -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- The truncated branch parameter of a positive saddle level never vanishes,
because its squared norm is at least the squared level. -/
theorem saddlePositiveSegmentParam_ne_zero (b : SaddleBranch) {ρ s : ℝ}
    (hs0 : s ≠ 0) (u : I) : saddlePositiveSegmentParam b ρ s u ≠ 0 := by
  intro hzero
  have hsq : ‖saddlePositiveSegmentParam b ρ s u‖ ^ 2 =
      s ^ 2 + 2 * saddleSegmentCoordinate ρ s u ^ 2 :=
    norm_pairToMorseParam_saddlePositiveArc_sq b s _
  rw [hzero, norm_zero] at hsq
  have hs2 : 0 < s ^ 2 := by positivity
  nlinarith [sq_nonneg (saddleSegmentCoordinate ρ s u)]

/-- The negative-level counterpart. -/
theorem saddleNegativeSegmentParam_ne_zero (b : SaddleBranch) {ρ s : ℝ}
    (hs0 : s ≠ 0) (u : I) : saddleNegativeSegmentParam b ρ s u ≠ 0 := by
  intro hzero
  have hsq : ‖saddleNegativeSegmentParam b ρ s u‖ ^ 2 =
      s ^ 2 + 2 * saddleSegmentCoordinate ρ s u ^ 2 :=
    norm_pairToMorseParam_saddleNegativeArc_sq b s _
  rw [hzero, norm_zero] at hsq
  have hs2 : 0 < s ^ 2 := by positivity
  nlinarith [sq_nonneg (saddleSegmentCoordinate ρ s u)]

/-- **A chart reading of an arc lying on an upper local branch segment.** -/
theorem exists_chartMap_of_saddlePositiveSpatialSegment (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) (b : SaddleBranch) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs0 : s ≠ 0) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (ζ : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hmem : ∀ u : I, spacePart (ζ u) ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad))
    (htime : ∀ u : I, tcoord (ζ u) = tcoord center + s ^ 2) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, η u ≠ 0) ∧
      (∀ u : I, ‖η u‖ ≤ ρ) ∧ (∀ u : I, M.localPoint (η u) = ζ u) := by
  obtain ⟨φ, hφ⟩ := exists_continuous_preimage_of_injective_range
    (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad)
    (T.saddlePositiveSpatialSegment_injective hindex b ρ s hρ hs hρrad)
    ⟨fun u => spacePart (ζ u), continuous_spacePart.comp ζ.continuous⟩ hmem
  refine ⟨(saddlePositiveSegmentParam b ρ s).comp φ, fun u => ?_, fun u => ?_,
    fun u => ?_⟩
  · change saddlePositiveSegmentParam b ρ s (φ u) ≠ 0
    exact saddlePositiveSegmentParam_ne_zero b hs0 (φ u)
  · change ‖saddlePositiveSegmentParam b ρ s (φ u)‖ ≤ ρ
    exact norm_saddlePositiveSegmentParam_le b hρ hs (φ u)
  · change M.localPoint (saddlePositiveSegmentParam b ρ s (φ u)) = ζ u
    have hspace : spacePart (M.localPoint
        (saddlePositiveSegmentParam b ρ s (φ u))) = spacePart (ζ u) := hφ u
    have htimeseg : tcoord (M.localPoint
        (saddlePositiveSegmentParam b ρ s (φ u))) = tcoord center + s ^ 2 :=
      T.saddlePositiveSegment_time hindex b ρ s hρ hs hρrad (φ u)
    calc M.localPoint (saddlePositiveSegmentParam b ρ s (φ u))
        = cobSpaceTime
            (spacePart (M.localPoint (saddlePositiveSegmentParam b ρ s (φ u))))
            (tcoord (M.localPoint
              (saddlePositiveSegmentParam b ρ s (φ u)))) :=
          (spaceTime_spacePart _).symm
      _ = cobSpaceTime (spacePart (ζ u)) (tcoord (ζ u)) := by
          rw [hspace, htimeseg, htime u]
      _ = ζ u := spaceTime_spacePart _

/-- **A chart reading of an arc lying on a lower local branch segment.** -/
theorem exists_chartMap_of_saddleNegativeSpatialSegment (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) (b : SaddleBranch) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs0 : s ≠ 0) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (ζ : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hmem : ∀ u : I, spacePart (ζ u) ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad))
    (htime : ∀ u : I, tcoord (ζ u) = tcoord center - s ^ 2) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, η u ≠ 0) ∧
      (∀ u : I, ‖η u‖ ≤ ρ) ∧ (∀ u : I, M.localPoint (η u) = ζ u) := by
  obtain ⟨φ, hφ⟩ := exists_continuous_preimage_of_injective_range
    (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad)
    (T.saddleNegativeSpatialSegment_injective hindex b ρ s hρ hs hρrad)
    ⟨fun u => spacePart (ζ u), continuous_spacePart.comp ζ.continuous⟩ hmem
  refine ⟨(saddleNegativeSegmentParam b ρ s).comp φ, fun u => ?_, fun u => ?_,
    fun u => ?_⟩
  · change saddleNegativeSegmentParam b ρ s (φ u) ≠ 0
    exact saddleNegativeSegmentParam_ne_zero b hs0 (φ u)
  · change ‖saddleNegativeSegmentParam b ρ s (φ u)‖ ≤ ρ
    exact norm_saddleNegativeSegmentParam_le b hρ hs (φ u)
  · change M.localPoint (saddleNegativeSegmentParam b ρ s (φ u)) = ζ u
    have hspace : spacePart (M.localPoint
        (saddleNegativeSegmentParam b ρ s (φ u))) = spacePart (ζ u) := hφ u
    have htimeseg : tcoord (M.localPoint
        (saddleNegativeSegmentParam b ρ s (φ u))) = tcoord center - s ^ 2 :=
      T.saddleNegativeSegment_time hindex b ρ s hρ hs hρrad (φ u)
    calc M.localPoint (saddleNegativeSegmentParam b ρ s (φ u))
        = cobSpaceTime
            (spacePart (M.localPoint (saddleNegativeSegmentParam b ρ s (φ u))))
            (tcoord (M.localPoint
              (saddleNegativeSegmentParam b ρ s (φ u)))) :=
          (spaceTime_spacePart _).symm
      _ = cobSpaceTime (spacePart (ζ u)) (tcoord (ζ u)) := by
          rw [hspace, htimeseg, htime u]
      _ = ζ u := spaceTime_spacePart _

/-- **A uniformly captured family has a *continuous* chart parameter.**

If every point of a continuous ambient family is the chart image of some
parameter of norm at most `r < T.radius`, then the parameters can be chosen
continuously: `M.param` is injective on the ball of radius `T.radius`, so its
restriction to the compact ball of radius `r` is a topological embedding and
the pointwise choice is automatically continuous.

This is the tool for the four band connectors: at the capture scale
`exists_saddleEndpointLevelCapture` produces, for every point of a connector
flow line, a chart parameter of norm below
`chronologicalSaddleEndpointParamRadius`, and nothing but continuity of the
choice is missing. -/
theorem exists_continuous_chartParam_of_param_image (T : M.EmbeddedShrink)
    {r : ℝ} (hr : r < T.radius)
    (ζ : C(I, EuclideanSpace ℝ (Fin (n + 2))))
    (hmem : ∀ u : I, ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ r ∧
      M.param v = ζ u) :
    ∃ η : C(I, EuclideanSpace ℝ (Fin 2)), (∀ u : I, ‖η u‖ ≤ r) ∧
      (∀ u : I, M.localPoint (η u) = ζ u) := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 r with hS
  have hSball : S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) T.radius := by
    intro v hv
    rw [hS, Metric.mem_closedBall, dist_zero_right] at hv
    rw [Metric.mem_ball, dist_zero_right]
    exact hv.trans_lt hr
  have hcompact : IsCompact S := isCompact_closedBall _ _
  haveI : CompactSpace ↥S := isCompact_iff_compactSpace.mp hcompact
  have hcontOn : ContinuousOn M.param S := by
    intro v hv
    have hvb : ‖v‖ < T.radius := by
      have := hSball hv
      rwa [Metric.mem_ball, dist_zero_right] at this
    exact ((T.param_differentiableAt v hvb).continuousAt).continuousWithinAt
  set seg : C(↥S, EuclideanSpace ℝ (Fin (n + 2))) :=
    ⟨S.restrict M.param, hcontOn.restrict⟩ with hsegdef
  have hinj : Function.Injective seg := by
    intro a b hab
    exact Subtype.ext (T.param_injOn (hSball a.2) (hSball b.2) hab)
  have hrange : ∀ u : I, ζ u ∈ Set.range seg := by
    intro u
    obtain ⟨v, hv, hpv⟩ := hmem u
    refine ⟨⟨v, ?_⟩, hpv⟩
    rw [hS, Metric.mem_closedBall, dist_zero_right]
    exact hv
  obtain ⟨φ, hφ⟩ :=
    exists_continuous_preimage_of_injective_range seg hinj ζ hrange
  refine ⟨⟨fun u => ((φ u : ↥S) : EuclideanSpace ℝ (Fin 2)),
    continuous_subtype_val.comp φ.continuous⟩, fun u => ?_, fun u => ?_⟩
  · have hmem' : ((φ u : ↥S) : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := (φ u).2
    rw [Metric.mem_closedBall, dist_zero_right] at hmem'
    exact hmem'
  · exact hφ u

end StandardMorseEventAt.EmbeddedShrink

/-! ## The resulting chart readings of band arcs -/

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- The ambient curve underlying a path of spatially regular points. -/
def ambientOfRegularPath {x y : ↥C.toLevelCobordismData.regularPoints}
    (z : Path x y) : C(I, EuclideanSpace ℝ (Fin (n + 2))) where
  toFun u := ((z u : ↥C.toLevelCobordismData.regularPoints) :
    EuclideanSpace ℝ (Fin (n + 2)))
  continuous_toFun := continuous_subtype_val.comp z.continuous

@[simp] theorem ambientOfRegularPath_apply
    {x y : ↥C.toLevelCobordismData.regularPoints} (z : Path x y) (u : I) :
    ambientOfRegularPath z u =
      ((z u : ↥C.toLevelCobordismData.regularPoints) :
        EuclideanSpace ℝ (Fin (n + 2))) := rfl

/-- **A band arc which is captured in the chart carries a chart reading.**

The generic form: every point of the arc is a chart point of parameter norm at
most `r < T.radius`, and no point of the arc is the event centre.  This is the
shape in which the four band connectors become readable. -/
theorem exists_chartReads_of_param_image (T : M.EmbeddedShrink) {r : ℝ}
    (hr : r < T.radius) {x y : ↥C.toLevelCobordismData.regularPoints}
    (z : Path x y)
    (hmem : ∀ u : I, ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ r ∧
      M.param v = ambientOfRegularPath z u)
    (hcentre : ∀ u : I, ambientOfRegularPath z u ≠ center) :
    ∃ (p q : ℝ × ℝ) (w : Path p q), ChartReads M z w := by
  obtain ⟨η, hle, hchart⟩ :=
    T.exists_continuous_chartParam_of_param_image hr (ambientOfRegularPath z)
      hmem
  have hne : ∀ u : I, η u ≠ 0 := by
    intro u hzero
    apply hcentre u
    rw [← hchart u, hzero, M.localPoint_zero]
  exact ⟨_, _, polarPath η hne,
    chartReads_polarPath z η hne
      (fun u => (hle u).trans_lt (hr.trans_le T.radius_le)) hchart⟩

/-- **A band arc lying on an upper local branch segment carries a chart
reading.** -/
theorem exists_chartReads_of_saddlePositiveSpatialSegment (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) (b : SaddleBranch) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs0 : s ≠ 0) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    {x y : ↥C.toLevelCobordismData.regularPoints} (z : Path x y)
    (hmem : ∀ u : I, spacePart (ambientOfRegularPath z u) ∈
      Set.range (T.saddlePositiveSpatialSegment b ρ s hρ hs hρrad))
    (htime : ∀ u : I,
      tcoord (ambientOfRegularPath z u) = tcoord center + s ^ 2) :
    ∃ (p q : ℝ × ℝ) (w : Path p q), ChartReads M z w := by
  obtain ⟨η, hne, hle, hchart⟩ :=
    T.exists_chartMap_of_saddlePositiveSpatialSegment hindex b hρ hs0 hs hρrad
      (ambientOfRegularPath z) hmem htime
  exact ⟨_, _, polarPath η hne,
    chartReads_polarPath z η hne
      (fun u => (hle u).trans_lt (hρrad.trans_le T.radius_le)) hchart⟩

/-- **A band arc lying on a lower local branch segment carries a chart
reading.** -/
theorem exists_chartReads_of_saddleNegativeSpatialSegment (T : M.EmbeddedShrink)
    (hindex : M.index = .saddle) (b : SaddleBranch) {ρ s : ℝ} (hρ : 0 < ρ)
    (hs0 : s ≠ 0) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    {x y : ↥C.toLevelCobordismData.regularPoints} (z : Path x y)
    (hmem : ∀ u : I, spacePart (ambientOfRegularPath z u) ∈
      Set.range (T.saddleNegativeSpatialSegment b ρ s hρ hs hρrad))
    (htime : ∀ u : I,
      tcoord (ambientOfRegularPath z u) = tcoord center - s ^ 2) :
    ∃ (p q : ℝ × ℝ) (w : Path p q), ChartReads M z w := by
  obtain ⟨η, hne, hle, hchart⟩ :=
    T.exists_chartMap_of_saddleNegativeSpatialSegment hindex b hρ hs0 hs hρrad
      (ambientOfRegularPath z) hmem htime
  exact ⟨_, _, polarPath η hne,
    chartReads_polarPath z η hne
      (fun u => (hle u).trans_lt (hρrad.trans_le T.radius_le)) hchart⟩

end Submission
