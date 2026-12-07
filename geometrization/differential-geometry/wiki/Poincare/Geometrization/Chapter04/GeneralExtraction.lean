module

public import Poincare.Geometrization.Chapter04.LocalStructure

@[expose] public section

/-!
# GC blueprint, Chapter 4: extraction from the local-structure producer

This file proves AC08.  Once AC07 supplies local compactness and one uniformly
bilipschitz chart in every late controlled ball, AC04 gives the printed
cardinality bound.  Singleton sources are handled by their one-point nets,
and Chapter 3's MC13 then constructs the pointed limit.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- The comparison data used by AC08 after the curvature lower bound has been
weakened from `-cᵢ` to `-1`.  Local compactness is deliberately absent: AC07's
producer supplies it, avoiding any circular use of AC01--AC04. -/
structure AlexandrovComparisonSequenceInput
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)]
    (p : ∀ i, X i) (c r : ℕ → ℝ) where
  lengthSpace : ∀ i, IsMetricLengthSpace (X i)
  intrinsicMetric : ∀ i R, 0 < R → c i ≤ 1 → 8 * R < r i →
    MetricSpace (Metric.ball (p i) (8 * R))
  intrinsicAgreement : ∀ i R (hR : 0 < R) (hc : c i ≤ 1) (hr : 8 * R < r i),
    letI := intrinsicRegionMetricSpace (intrinsicMetric i R hR hc hr)
    IsIntrinsicMetricOn (Metric.ball (p i) (8 * R))
  localComparison : ∀ i R (hR : 0 < R) (hc : c i ≤ 1) (hr : 8 * R < r i),
    letI := intrinsicRegionMetricSpace (intrinsicMetric i R hR hc hr)
    LocalToponogovMinusOne
      (Z := IntrinsicRegion (Metric.ball (p i) (8 * R)))

/-- A singleton metric space has an internal one-point net on every nonempty
closed ball, at every accuracy. -/
theorem exists_singleton_closedBall_witnessedFiniteNet
    {X : Type*} [MetricSpace X] [Subsingleton X]
    (p : X) {R : ℝ} (hR : 0 ≤ R) (η : ℝ≥0) :
    ∃ N : WitnessedFiniteNet η (Metric.closedBall p R),
      N.centers.ncard ≤ 1 := by
  let N : WitnessedFiniteNet η (Metric.closedBall p R) :=
    { centers := {p}
      centers_subset := by
        intro x hx
        have hxp : x = p := Set.mem_singleton_iff.mp hx
        subst x
        exact Metric.mem_closedBall_self hR
      finite_centers := Set.finite_singleton p
      isCover := by
        intro x _hx
        refine ⟨p, Set.mem_singleton p, ?_⟩
        have hxp : x = p := Subsingleton.elim x p
        subst x
        simp }
  exact ⟨N, by simp [N]⟩

/-- The explicit AC04 bound is at least one, so it also covers the singleton
branch of AC08. -/
theorem one_le_chartCoveringBound
    (n : ℕ) (L R ε : ℝ) : 1 ≤ chartCoveringBound n L R ε := by
  apply Nat.one_le_pow
  omega

/-- **AC08, general extraction conditional on local structure.**

For every fixed scale and accuracy, the AC07 producer and the scalar tail
conditions give a uniform internal finite net with exactly AC04's displayed
bound. -/
theorem general_eventual_uniform_local_witnessed_nets
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    (p : ∀ i, X i) {n : ℕ} (hn : 1 ≤ n)
    (c r : ℕ → ℝ) (_hcNonneg : ∀ i, 0 ≤ c i)
    (hc : Tendsto c atTop (𝓝 0)) (hr : Tendsto r atTop atTop)
    (H : AlexandrovComparisonSequenceInput X p c r)
    (P : LocalStructureProducer X p r n) :
    HasEventuallyUniformLocalWitnessedNets X p := by
  intro R hR η hη
  have hηreal : 0 < (η : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hη)
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.1
    (eventually_curvature_le_one_and_eight_mul_lt hc hr (R := R))
  obtain ⟨I₁, hI₁⟩ := P.eventually_at_scale R hR
  refine ⟨chartCoveringBound n P.distortion R (η : ℝ), max I₀ I₁, ?_⟩
  intro i hi
  have hi₀ : I₀ ≤ i := (le_max_left I₀ I₁).trans hi
  have hi₁ : I₁ ≤ i := (le_max_right I₀ I₁).trans hi
  obtain ⟨hci, hri⟩ := hI₀ i hi₀
  obtain ⟨S⟩ := hI₁ i hi₁ hri
  letI : LocallyCompactSpace (Metric.ball (p i) (8 * R)) := S.localCompact
  let dU : MetricSpace (Metric.ball (p i) (8 * R)) :=
    H.intrinsicMetric i R hR hci hri
  have hU : letI := intrinsicRegionMetricSpace dU;
      IsIntrinsicMetricOn (Metric.ball (p i) (8 * R)) :=
    H.intrinsicAgreement i R hR hci hri
  have hTop : letI := intrinsicRegionMetricSpace dU;
      LocalToponogovMinusOne
        (Z := IntrinsicRegion (Metric.ball (p i) (8 * R))) :=
    H.localComparison i R hR hci hri
  by_cases hnontrivial : Nontrivial (X i)
  · obtain ⟨q, hq, ⟨C⟩⟩ := S.chart_of_nontrivial hnontrivial
    exact exists_chartCovering_finiteNet
      (H.lengthSpace i) hR hq dU hU hTop hn
      P.distortion_one_le C.radius_pos C.toFun C.map_basepoint
      C.lower C.upper hηreal
  · letI : Subsingleton (X i) := not_nontrivial_iff_subsingleton.mp hnontrivial
    obtain ⟨N, hN⟩ := exists_singleton_closedBall_witnessedFiniteNet
      (p i) hR.le η
    exact ⟨N, hN.trans (one_le_chartCoveringBound n P.distortion R (η : ℝ))⟩

/-- AC08's pointed-compactness conclusion: MC13 turns the eventual uniform
nets into a subsequential pointed limit carrying a `ProperSpace` instance
(and therefore completeness). -/
theorem general_eventual_nets_and_pointed_limit
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    (p : ∀ i, X i) {n : ℕ} (hn : 1 ≤ n)
    (c r : ℕ → ℝ) (hcNonneg : ∀ i, 0 ≤ c i)
    (hc : Tendsto c atTop (𝓝 0)) (hr : Tendsto r atTop atTop)
    (H : AlexandrovComparisonSequenceInput X p c r)
    (P : LocalStructureProducer X p r n) :
    ∃ hnets : HasEventuallyUniformLocalWitnessedNets X p,
      Nonempty (PointedPrecompactnessResult p hnets.toIndexed) := by
  let hnets := general_eventual_uniform_local_witnessed_nets
    X p hn c r hcNonneg hc hr H P
  exact ⟨hnets, eventual_local_witnessed_nets_pointed_precompactness p hnets⟩

end

end Poincare.Geometrization.Chapter04
