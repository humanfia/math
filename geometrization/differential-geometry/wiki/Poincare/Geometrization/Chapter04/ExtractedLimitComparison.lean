module

public import Poincare.Geometrization.Chapter03.LimitStructure
public import Poincare.Geometrization.Chapter04.PointedLimitComparison
public import Poincare.Geometrization.Chapter04.EuclideanGeodesicComparison

@[expose] public section

/-!
# GC blueprint, Chapter 4: AC37 assembled

This file assembles the source-domain bridge, finite-configuration stability,
MC14 length/geodesic closure, and the Euclidean point-on-side calculation into
the complete conclusion of AC37 for an already extracted proper pointed limit.
The separate Hausdorff-dimension bound on the limit is intentionally absent;
that is the subject of AC38--AC40.
-/

open Filter Set
open scoped Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- **AC37, the extracted limit has nonnegative comparison.**

The same already-extracted subsequence is used throughout.  The conclusion
contains MC14's length and geodesic properties, the global curvature-zero
four-point inequality, and its squared-distance consequence along every
constant-speed minimizing geodesic. -/
theorem extracted_limit_nonnegative_comparison
    (X : ℕ → Type*) [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
    (p : ∀ i, X i) {n : ℕ} (c r : ℕ → ℝ)
    (hcNonneg : ∀ i, 0 ≤ c i)
    (hc : Tendsto c atTop (𝓝 0)) (hr : Tendsto r atTop atTop)
    (H : AlexandrovLimitComparisonSequenceInput X p c r n)
    (P : LocalStructureProducer X p r n)
    (Y : Type*) [MetricSpace Y] [ProperSpace Y] (q : Y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hconv : PointedGHConverges (fun j ↦ X (φ j)) (fun j ↦ p (φ j)) Y q) :
    IsMetricLengthSpace Y ∧
      IsMetricGeodesicSpace Y ∧
      HasFourPointLowerComparisonAtCurvatureOn 0 (Set.univ : Set Y) ∧
      ∀ {a b : Y} (γ : Curve 0 1 Y),
        IsConstantSpeedMinimizing γ a b →
        ∀ (v : Y) (t : Set.Icc (0 : ℝ) 1),
          dist v (γ t) ^ 2 ≥
            (1 - (t : ℝ)) * dist v a ^ 2 +
              (t : ℝ) * dist v b ^ 2 -
                (t : ℝ) * (1 - (t : ℝ)) * dist a b ^ 2 := by
  have hlength : IsMetricLengthSpace Y :=
    pointed_limit_lengthSpace
      (fun j ↦ X (φ j)) (fun j ↦ p (φ j)) Y q hconv
      (fun j ↦ H.lengthSpace (φ j))
  have hgeodesic : IsMetricGeodesicSpace Y :=
    proper_pointed_limit_geodesic
      (fun j ↦ X (φ j)) (fun j ↦ p (φ j)) Y q hconv
      (fun j ↦ H.lengthSpace (φ j))
  have hfour : HasFourPointLowerComparisonAtCurvatureOn
      0 (Set.univ : Set Y) :=
    extracted_limit_zero_four_point
      X p c r hcNonneg hc hr H P Y q hφ hconv
  refine ⟨hlength, hgeodesic, hfour, ?_⟩
  intro a b γ hγ v t
  exact squared_distance_geodesic_lower_of_fourPoint hfour γ hγ v t

end

end Poincare.Geometrization.Chapter04
