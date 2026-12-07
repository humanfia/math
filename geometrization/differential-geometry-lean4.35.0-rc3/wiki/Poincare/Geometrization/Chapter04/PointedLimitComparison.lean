module

public import Poincare.Geometrization.Chapter03.PointedConvergence
public import Poincare.Geometrization.Chapter04.FiniteConfigurationLifting
public import Poincare.Geometrization.Chapter04.LimitComparisonDomain
public import Poincare.Geometrization.Chapter04.NonpositiveCurvatureComparison

@[expose] public section

/-!
# GC blueprint, Chapter 4: passage of four-point comparison to a pointed limit

This is the finite-configuration limit step of AC37.  A recursively
selected increasing sequence of source indices retains actual pointed
approximation maps, AC34 covering witnesses, and any prescribed eventual
source-domain condition.  All finite distances converge, and AC35 passes
the three model angles to their Euclidean limits.

The eventual source comparison premise is the output of AC36 after the
source-domain translation.  No comparison property of the limit is assumed.
-/

open Filter Set
open scoped ENNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- The errors printed in AC37. -/
def comparisonLiftingError (j : ℕ) : ℝ := 1 / (100 * ((j : ℝ) + 1))

theorem comparisonLiftingError_pos (j : ℕ) : 0 < comparisonLiftingError j := by
  unfold comparisonLiftingError
  positivity

theorem comparisonLiftingError_lt_quarter (j : ℕ) : comparisonLiftingError j < 1 / 4 := by
  have hden : 0 < 100 * ((j : ℝ) + 1) := by positivity
  unfold comparisonLiftingError
  apply (div_lt_iff₀ hden).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem tendsto_comparisonLiftingError : Tendsto comparisonLiftingError atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 100 : ℝ)
  apply (show Tendsto (fun j : ℕ ↦ (1 / 100 : ℝ) * (1 / ((j : ℝ) + 1)))
    atTop (𝓝 0) from by simpa only [mul_zero] using h).congr'
  exact Eventually.of_forall fun j ↦ by
    simp [comparisonLiftingError, div_eq_mul_inv, mul_inv_rev, mul_comm]

/-- Actual AC34 lifts along increasing source indices.  The predicate `P`
records the source-domain requirements retained at every selected index. -/
structure PointedConfigurationLiftSequence
    {ι : Type*} [Fintype ι]
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] (p : ∀ i, X i)
    (Y : Type*) [MetricSpace Y] (q : Y) (y : ι → Y) (P : ℕ → Prop) where
  index : ℕ → ℕ
  index_strictMono : StrictMono index
  index_property : ∀ j, P (index j)
  approximation : ∀ j, ClosedBallApproximation (p (index j)) q
    (finiteConfigurationRadius q y) (comparisonLiftingError j)
  point : ∀ j, ι → Metric.closedBall (p (index j)) (finiteConfigurationRadius q y)
  coverage : ∀ j a, dist ((approximation j).map (point j a)) (y a) < comparisonLiftingError j
  radial : ∀ j a, dist (p (index j)) (point j a : X (index j)) <
    dist q (y a) + 2 * comparisonLiftingError j
  radial_lt_radius : ∀ j a, dist q (y a) + 2 * comparisonLiftingError j <
    finiteConfigurationRadius q y
  distance_error : ∀ j a b,
    |dist (point j a : X (index j)) (point j b : X (index j)) - dist (y a) (y b)| <
      3 * comparisonLiftingError j

/-- The recursive diagonal selection required by AC37.  It works inside
the already convergent sequence and does not construct a new target limit. -/
theorem exists_pointedConfigurationLiftSequence
    {ι : Type*} [Fintype ι]
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] (p : ∀ i, X i)
    (Y : Type*) [MetricSpace Y] [CompleteSpace Y] (q : Y)
    (hconv : PointedGHConverges X p Y q) (y : ι → Y)
    {P : ℕ → Prop} (hP : ∀ᶠ i in atTop, P i) :
    Nonempty (PointedConfigurationLiftSequence X p Y q y P) := by
  classical
  have hR : 0 < finiteConfigurationRadius q y := finiteConfigurationRadius_pos q y
  have herrorRadius (j : ℕ) : comparisonLiftingError j < finiteConfigurationRadius q y := by
    have hM := one_le_finiteConfigurationScale q y
    have hquarter := comparisonLiftingError_lt_quarter j
    unfold finiteConfigurationRadius
    linarith
  have htail (j : ℕ) : ∀ᶠ i in atTop,
      Nonempty (ClosedBallApproximation (p i) q
        (finiteConfigurationRadius q y) (comparisonLiftingError j)) ∧ P i :=
    (hconv _ hR _ (comparisonLiftingError_pos j) (herrorRadius j)).and hP
  obtain ⟨φ, hφ, hφdata⟩ := extraction_forall_of_eventually htail
  let A (j : ℕ) : ClosedBallApproximation (p (φ j)) q
      (finiteConfigurationRadius q y) (comparisonLiftingError j) :=
    Classical.choice (hφdata j).1
  choose z hzpoint hzerror using fun j ↦
    finite_configuration_lifting y (comparisonLiftingError_lt_quarter j) (A j)
  exact ⟨{
    index := φ
    index_strictMono := hφ
    index_property := fun j ↦ (hφdata j).2
    approximation := A
    point := z
    coverage := fun j a ↦ (hzpoint j a).1
    radial := fun j a ↦ (hzpoint j a).2.1
    radial_lt_radius := fun j a ↦ (hzpoint j a).2.2
    distance_error := hzerror }⟩

namespace PointedConfigurationLiftSequence

variable {ι : Type*} [Fintype ι]
  {X : ℕ → Type*} [∀ i, MetricSpace (X i)] {p : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] {q : Y} {y : ι → Y} {P : ℕ → Prop}
  (C : PointedConfigurationLiftSequence X p Y q y P)

theorem point_mem_ball (j : ℕ) (a : ι) :
    (C.point j a : X (C.index j)) ∈ Metric.ball (p (C.index j)) (finiteConfigurationRadius q y) := by
  rw [Metric.mem_ball, dist_comm]
  exact (C.radial j a).trans (C.radial_lt_radius j a)

/-- Every distance of the lifted finite configuration has the prescribed
target limit, with the actual source metrics at the selected indices. -/
theorem distance_tendsto (a b : ι) :
    Tendsto (fun j ↦ dist (C.point j a : X (C.index j)) (C.point j b : X (C.index j)))
      atTop (𝓝 (dist (y a) (y b))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun j ↦ dist_nonneg) ?_
    (show Tendsto (fun j ↦ 3 * comparisonLiftingError j) atTop (𝓝 0) from
      by simpa only [mul_zero] using tendsto_comparisonLiftingError.const_mul (3 : ℝ))
  intro j
  simpa only [Real.dist_eq] using (C.distance_error j a b).le

/-- Distinct finite target labels have distinct actual source lifts on a
tail.  This is the source's positive-minimum-separation conclusion without
having to choose an additional named minimum. -/
theorem eventually_injective (hy : Function.Injective y) :
    ∀ᶠ j in atTop, Function.Injective (fun a ↦ (C.point j a : X (C.index j))) := by
  have hpair : ∀ᶠ j in atTop, ∀ a b : ι,
      a ≠ b → (C.point j a : X (C.index j)) ≠ (C.point j b : X (C.index j)) := by
    apply Filter.eventually_all.mpr
    intro a
    apply Filter.eventually_all.mpr
    intro b
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ hne ↦ (hne hab).elim
    · have hpos : 0 < dist (y a) (y b) := dist_pos.mpr (hy.ne hab)
      filter_upwards [(C.distance_tendsto a b).eventually (Ioi_mem_nhds hpos)] with j hj
      intro _hab
      exact dist_pos.mp hj
  filter_upwards [hpair] with j hj
  intro a b hab
  by_contra hne
  exact hj a b hne hab

end PointedConfigurationLiftSequence

/-- AC35 passes the three angles in an actual convergent four-point
configuration to their Euclidean values.  Only the three limiting distances
from the central vertex need to be positive; collinear triangles are allowed. -/
theorem euclidean_four_point_of_converging_configurations
    (X : ℕ → Type*) [∀ j, MetricSpace (X j)]
    (κ : ℕ → ℝ) (hκnonneg : ∀ j, 0 ≤ κ j)
    (hκ : Tendsto κ atTop (𝓝 0))
    {Y : Type*} [MetricSpace Y] (y : Fin 4 → Y) (z : ∀ j, Fin 4 → X j)
    (hdist : ∀ a b, Tendsto (fun j ↦ dist (z j a) (z j b))
      atTop (𝓝 (dist (y a) (y b))))
    (hcomparison : ∀ j,
      nonpositiveCurvatureComparisonAngle (-κ j) (z j 0) (z j 1) (z j 2) +
        nonpositiveCurvatureComparisonAngle (-κ j) (z j 0) (z j 2) (z j 3) +
        nonpositiveCurvatureComparisonAngle (-κ j) (z j 0) (z j 3) (z j 1) ≤
          2 * Real.pi)
    (h01 : y 0 ≠ y 1) (h02 : y 0 ≠ y 2) (h03 : y 0 ≠ y 3) :
    euclideanComparisonAngle (y 0) (y 1) (y 2) +
      euclideanComparisonAngle (y 0) (y 2) (y 3) +
      euclideanComparisonAngle (y 0) (y 3) (y 1) ≤ 2 * Real.pi := by
  have hangle (a b : Fin 4) (ha : y 0 ≠ y a) (hb : y 0 ≠ y b) :
      Tendsto (fun j ↦ nonpositiveCurvatureComparisonAngle (-κ j) (z j 0) (z j a) (z j b))
        atTop (𝓝 (euclideanComparisonAngle (y 0) (y a) (y b))) :=
    tendsto_nonpositiveCurvatureComparisonAngle_zero
      (Eventually.of_forall hκnonneg) hκ (hdist 0 a) (hdist 0 b) (hdist a b)
        (dist_pos.mpr ha) (dist_pos.mpr hb)
  exact le_of_tendsto' (((hangle 1 2 h01 h02).add (hangle 2 3 h02 h03)).add
    (hangle 3 1 h03 h01)) hcomparison

/-- Four-point comparison passes to the pointed limit when, at every fixed
positive radius, the actual source ambient balls eventually satisfy comparison
at curvatures tending to zero.  All finite configurations and actual lifting
maps are constructed from `PointedGHConverges`; there is no comparison premise
on the target space. -/
theorem pointed_limit_zero_four_point
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] (p : ∀ i, X i)
    (Y : Type*) [MetricSpace Y] [CompleteSpace Y] (q : Y)
    (c : ℕ → ℝ) (hcNonneg : ∀ i, 0 ≤ c i)
    (hc : Tendsto c atTop (𝓝 0))
    (hconv : PointedGHConverges X p Y q)
    (hfour : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      HasFourPointLowerComparisonAtCurvatureOn (-c i) (Metric.ball (p i) R)) :
    HasFourPointLowerComparisonAtCurvatureOn 0 (Set.univ : Set Y) := by
  apply hasFourPointLowerComparisonAtCurvatureOn_of_distinct
  intro y₀ _hy₀ y₁ _hy₁ y₂ _hy₂ y₃ _hy₃ h01 h02 h03 _h12 _h23 _h31
  let y : Fin 4 → Y := ![y₀, y₁, y₂, y₃]
  let P (i : ℕ) := HasFourPointLowerComparisonAtCurvatureOn (-c i)
    (Metric.ball (p i) (finiteConfigurationRadius q y))
  obtain ⟨C⟩ := exists_pointedConfigurationLiftSequence X p Y q hconv y
    (P := P) (hfour _ (finiteConfigurationRadius_pos q y))
  let z (j : ℕ) : Fin 4 → X (C.index j) := fun a ↦ (C.point j a : X (C.index j))
  have hcomparison (j : ℕ) :
      nonpositiveCurvatureComparisonAngle (-c (C.index j)) (z j 0) (z j 1) (z j 2) +
        nonpositiveCurvatureComparisonAngle (-c (C.index j)) (z j 0) (z j 2) (z j 3) +
        nonpositiveCurvatureComparisonAngle (-c (C.index j)) (z j 0) (z j 3) (z j 1) ≤
          2 * Real.pi :=
    C.index_property j (z j 0) (C.point_mem_ball j 0)
      (z j 1) (C.point_mem_ball j 1) (z j 2) (C.point_mem_ball j 2)
      (z j 3) (C.point_mem_ball j 3)
  have hresult := euclidean_four_point_of_converging_configurations
    (fun j ↦ X (C.index j)) (fun j ↦ c (C.index j))
    (fun j ↦ hcNonneg (C.index j)) (hc.comp C.index_strictMono.tendsto_atTop)
    y z C.distance_tendsto hcomparison h01 h02 h03
  simpa [y] using hresult

/-- The closure theorem applies to an already extracted subsequence, without
constructing another target or changing its metric. -/
theorem pointed_subsequence_limit_zero_four_point
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] (p : ∀ i, X i)
    (Y : Type*) [MetricSpace Y] [CompleteSpace Y] (q : Y)
    (c : ℕ → ℝ) (hcNonneg : ∀ i, 0 ≤ c i)
    (hc : Tendsto c atTop (𝓝 0))
    (hfour : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      HasFourPointLowerComparisonAtCurvatureOn (-c i) (Metric.ball (p i) R))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hconv : PointedGHConverges (fun j ↦ X (φ j)) (fun j ↦ p (φ j)) Y q) :
    HasFourPointLowerComparisonAtCurvatureOn 0 (Set.univ : Set Y) := by
  exact pointed_limit_zero_four_point
    (fun j ↦ X (φ j)) (fun j ↦ p (φ j)) Y q
    (fun j ↦ c (φ j)) (fun j ↦ hcNonneg (φ j)) (hc.comp hφ.tendsto_atTop)
    hconv (fun R hR ↦ hφ.tendsto_atTop.eventually (hfour R hR))

/-- **AC37, global curvature-zero comparison on the extracted limit.**

AC07 and the source's local intrinsic curvature/dimension/Toponogov data
produce the eventual ambient comparisons through the proved domain bridge.
AC34, the increasing-index selection, and AC35 then pass every four-point
configuration to the same pointed subsequential limit.  No Hausdorff-dimension
bound for the limit is required or concluded here. -/
theorem extracted_limit_zero_four_point
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    (p : ∀ i, X i) {n : ℕ} (c r : ℕ → ℝ)
    (hcNonneg : ∀ i, 0 ≤ c i)
    (hc : Tendsto c atTop (𝓝 0)) (hr : Tendsto r atTop atTop)
    (H : AlexandrovLimitComparisonSequenceInput X p c r n)
    (P : LocalStructureProducer X p r n)
    (Y : Type*) [MetricSpace Y] [CompleteSpace Y] (q : Y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hconv : PointedGHConverges (fun j ↦ X (φ j)) (fun j ↦ p (φ j)) Y q) :
    HasFourPointLowerComparisonAtCurvatureOn 0 (Set.univ : Set Y) := by
  exact pointed_subsequence_limit_zero_four_point X p Y q c hcNonneg hc
    (fun _R hR ↦ eventually_fourPointComparison_on_fixed_ball
      X p c r hcNonneg hc hr H P hR) hφ hconv

end

end Poincare.Geometrization.Chapter04
