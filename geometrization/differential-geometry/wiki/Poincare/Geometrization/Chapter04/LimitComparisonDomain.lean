module

public import Poincare.Geometrization.Chapter04.BufferedFourPointComparison
public import Poincare.Geometrization.Chapter04.GeneralExtraction
public import Poincare.Geometrization.Chapter04.LocalRoughDimension

@[expose] public section

/-!
# GC blueprint, Chapter 4: the AC37 source-domain bridge

This file performs the domain translation immediately before AC36 is used in
the pointed-limit argument.  On every fixed ball, AC07 is invoked at the two
larger scales needed for local compactness and a compact ambient buffer.  The
compact buffer makes the controlled ball separable.  AC13's homeomorphism then
transfers second countability to the intrinsic metric, so the source's local
Hausdorff bound globalizes by a countable subcover.

The comparison conclusion is eventual at each fixed radius.  No one source
tail is asserted to work simultaneously for all radii.
-/

open Filter Set Topology
open scoped ENNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- A local Hausdorff-dimension bound globalizes on a second-countable metric
space.  This is the countable-subcover step used in AC37; it does not use any
dimension statement about the pointed limit. -/
theorem dimH_univ_le_of_localHausdorffDimensionAtMost
    {Z : Type*} [MetricSpace Z] [SecondCountableTopology Z] {n : ℕ}
    (hlocal : HasLocalHausdorffDimensionAtMost Z n) :
    dimH (Set.univ : Set Z) ≤ (n : ℝ≥0∞) := by
  choose W hW hdim using hlocal
  obtain ⟨s, hsCountable, hsCover⟩ :=
    TopologicalSpace.countable_cover_nhds hW
  rw [← hsCover, dimH_bUnion hsCountable]
  refine iSup_le fun z ↦ iSup_le fun _hz ↦ ?_
  exact hdim z

/-- Source data on controlled intrinsic balls needed by AC37 after AC07 has
supplied ambient local compactness.  The fields are hypotheses from the source
Alexandrov regions: the actual intrinsic length metric, local dimension and
local curvature interpretations, and the source-qualified local Toponogov
theorem.  Compactness and the global finite-dimensional bound are deliberately
not fields; they are proved below. -/
structure AlexandrovLimitComparisonSequenceInput
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)]
    (p : ∀ i, X i) (c r : ℕ → ℝ) (n : ℕ) where
  lengthSpace : ∀ i, IsMetricLengthSpace (X i)
  intrinsicMetric : ∀ i L, 0 < L → c i ≤ 1 → L < r i →
    MetricSpace (Metric.ball (p i) L)
  intrinsicLength : ∀ i L (hL : 0 < L) (hc : c i ≤ 1) (hr : L < r i),
    letI := intrinsicRegionMetricSpace (intrinsicMetric i L hL hc hr)
    IntrinsicLengthMetricInput (Metric.ball (p i) L)
  localDimension : ∀ i L (hL : 0 < L) (hc : c i ≤ 1) (hr : L < r i),
    letI := intrinsicRegionMetricSpace (intrinsicMetric i L hL hc hr)
    HasLocalHausdorffDimensionAtMost
      (IntrinsicRegion (Metric.ball (p i) L)) n
  localComparison : ∀ i L (hL : 0 < L) (hc : c i ≤ 1) (hr : L < r i),
    letI := intrinsicRegionMetricSpace (intrinsicMetric i L hL hc hr)
    HasLocalFourPointLowerComparisonAtCurvature
      (IntrinsicRegion (Metric.ball (p i) L)) (-c i)
  localToponogov : ∀ i L (hL : 0 < L) (hc : c i ≤ 1) (hr : L < r i),
    letI := intrinsicRegionMetricSpace (intrinsicMetric i L hL hc hr)
    LocalToponogovNonpositiveCurvature
      (Z := IntrinsicRegion (Metric.ball (p i) L)) (c i)

/-- **AC37, source-domain translation for AC36.**

For a fixed positive radius, the curvature and controlled-radius limits give
a tail on which the `16R` intrinsic comparison region is available.  AC07 at
scales `2R` and `4R` supplies local compactness on the open `16R` and `32R`
balls.  AC01 makes the ambient closed `16R`-ball compact.  Consequently the
open `16R`-ball is separable; AC13 transfers second countability to its
intrinsic metric, and the local dimension bound becomes a global finite bound.
All hypotheses of AC36 are then proved on that same source index. -/
theorem eventually_fourPointComparison_on_fixed_ball
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    (p : ∀ i, X i) {n : ℕ} (c r : ℕ → ℝ)
    (hcNonneg : ∀ i, 0 ≤ c i)
    (hc : Tendsto c atTop (𝓝 0)) (hr : Tendsto r atTop atTop)
    (H : AlexandrovLimitComparisonSequenceInput X p c r n)
    (P : LocalStructureProducer X p r n)
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in atTop,
      HasFourPointLowerComparisonAtCurvatureOn
        (-c i) (Metric.ball (p i) R) := by
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.1
    (eventually_curvature_le_one_and_eight_mul_lt hc hr (R := 4 * R))
  obtain ⟨I₂, hI₂⟩ := P.eventually_at_scale (2 * R) (by positivity)
  obtain ⟨I₄, hI₄⟩ := P.eventually_at_scale (4 * R) (by positivity)
  refine eventually_atTop.2 ⟨max I₀ (max I₂ I₄), ?_⟩
  intro i hi
  have hi₀ : I₀ ≤ i := (le_max_left I₀ (max I₂ I₄)).trans hi
  have hi₂ : I₂ ≤ i :=
    (le_max_left I₂ I₄).trans
      ((le_max_right I₀ (max I₂ I₄)).trans hi)
  have hi₄ : I₄ ≤ i :=
    (le_max_right I₂ I₄).trans
      ((le_max_right I₀ (max I₂ I₄)).trans hi)
  obtain ⟨hci, hri₃₂⟩ := hI₀ i hi₀
  have hri₁₆ : 16 * R < r i := by
    have : 8 * (4 * R) = 32 * R := by ring
    rw [this] at hri₃₂
    linarith
  obtain ⟨S₂⟩ := hI₂ i hi₂ (by
    have : 8 * (2 * R) = 16 * R := by ring
    rw [this]
    exact hri₁₆)
  obtain ⟨S₄⟩ := hI₄ i hi₄ hri₃₂
  have hball₁₆ :
      Metric.ball (p i) (8 * (2 * R)) = Metric.ball (p i) (16 * R) := by
    congr 1
    ring
  have hball₃₂ :
      Metric.ball (p i) (8 * (4 * R)) = Metric.ball (p i) (32 * R) := by
    congr 1
    ring
  letI : LocallyCompactSpace (Metric.ball (p i) (16 * R)) :=
    hball₁₆ ▸ S₂.localCompact
  letI : LocallyCompactSpace (Metric.ball (p i) (32 * R)) :=
    hball₃₂ ▸ S₄.localCompact
  have hcompact₁₆ : IsCompact (Metric.closedBall (p i) (16 * R)) :=
    isCompact_closedBall_of_locallyCompact_ball
      (H.lengthSpace i) (p i) (L := 32 * R) (r := 16 * R)
        (by positivity) (by positivity) (by linarith)
  let dU : MetricSpace (Metric.ball (p i) (16 * R)) :=
    H.intrinsicMetric i (16 * R) (by positivity) hci hri₁₆
  letI : MetricSpace (IntrinsicRegion (Metric.ball (p i) (16 * R))) :=
    intrinsicRegionMetricSpace dU
  have hIntrinsic : IntrinsicLengthMetricInput (Metric.ball (p i) (16 * R)) :=
    H.intrinsicLength i (16 * R) (by positivity) hci hri₁₆
  letI : SecondCountableTopology (Metric.ball (p i) (16 * R)) :=
    (hcompact₁₆.isSeparable.mono Metric.ball_subset_closedBall).secondCountableTopology
  letI : SecondCountableTopology
      (IntrinsicRegion (Metric.ball (p i) (16 * R))) :=
    (intrinsicRegionHomeomorphSubtype hIntrinsic.intrinsic).secondCountableTopology
  have hdimLe : dimH
      (Set.univ : Set (IntrinsicRegion (Metric.ball (p i) (16 * R)))) ≤
        (n : ℝ≥0∞) :=
    dimH_univ_le_of_localHausdorffDimensionAtMost
      (H.localDimension i (16 * R) (by positivity) hci hri₁₆)
  have hdim : dimH
      (Set.univ : Set (IntrinsicRegion (Metric.ball (p i) (16 * R)))) < ⊤ :=
    hdimLe.trans_lt ENNReal.coe_lt_top
  exact four_point_comparison_on_interior_ball
    (H.lengthSpace i) hR (hcNonneg i) hIntrinsic hdim
      (H.localComparison i (16 * R) (by positivity) hci hri₁₆)
      (H.localToponogov i (16 * R) (by positivity) hci hri₁₆)

end

end Poincare.Geometrization.Chapter04
