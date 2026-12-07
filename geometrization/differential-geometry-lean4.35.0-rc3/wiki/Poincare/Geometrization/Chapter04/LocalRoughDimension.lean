module

public import Poincare.Geometrization.Chapter04.OpenImageRank

@[expose] public section

/-!
# GC blueprint, Chapter 4: local rough-dimension producer

This file formalizes the packing number, rough volume, rough dimension, and
the AC16 producer contract.  The separation relation is deliberately
non-strict, matching the source rather than AC04's strict packing convention.
-/

open Filter Set
open scoped ENNReal NNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03 MeasureTheory

/-- The supremum of cardinalities of finite, non-strictly
`ε`-separated subsets of `A`, valued in `ℝ≥0∞` so an unbounded supremum is
represented by `∞`. -/
def roughPackingNumber
    {X : Type*} [PseudoMetricSpace X] (A : Set X) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (s : Finset X) (_hs : (s : Set X) ⊆ A)
      (_hsep : (s : Set X).Pairwise fun x y ↦ ε ≤ dist x y),
    (s.card : ℝ≥0∞)

/-- BGP's rough `a`-volume, with scales tending to zero through positive
real numbers. -/
def roughVolume
    {X : Type*} [PseudoMetricSpace X] (A : Set X) (a : ℝ≥0) : ℝ≥0∞ :=
  limsup (fun ε : ℝ ↦
    (ENNReal.ofReal ε).rpow (a : ℝ) * roughPackingNumber A ε)
    (𝓝[>] (0 : ℝ))

/-- Rough dimension as the infimum of nonnegative exponents with vanishing
rough volume.  The dependent infimum is `∞` when no such exponent exists. -/
def roughDimension
    {X : Type*} [PseudoMetricSpace X] (A : Set X) : ℝ≥0∞ :=
  ⨅ (a : ℝ≥0) (_ha : roughVolume A a = 0), (a : ℝ≥0∞)

/-- Local completeness in the precise closed-ball form consumed by AC14 and
AC17; no compactness is included. -/
def IsLocallyCompleteMetricSpace
    (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r : ℝ, 0 < r ∧ IsComplete (Metric.closedBall x r)

/-- The four-point lower-curvature comparison at `-1` on one region.  It is
expressed by the standard sum of the three hyperbolic comparison angles at a
common vertex. -/
def HasFourPointLowerComparisonAtMinusOneOn
    {X : Type*} [MetricSpace X] (W : Set X) : Prop :=
  ∀ p ∈ W, ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
    hyperbolicComparisonAngle p x y +
        hyperbolicComparisonAngle p y z +
        hyperbolicComparisonAngle p z x ≤ 2 * Real.pi

/-- Every point has a neighborhood on which the curvature `-1` four-point
comparison holds. -/
def HasLocalFourPointLowerComparisonAtMinusOne
    (X : Type*) [MetricSpace X] : Prop :=
  ∀ p : X, ∃ W : Set X, W ∈ 𝓝 p ∧
    HasFourPointLowerComparisonAtMinusOneOn W

/-- Every point has a neighborhood whose ambient Hausdorff dimension is at
most the fixed natural number `n`. -/
def HasLocalHausdorffDimensionAtMost
    (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ p : X, ∃ W : Set X, W ∈ 𝓝 p ∧
    dimH W ≤ (n : ℝ≥0∞)

/-- **AC16, local rough-dimension producer.**

This is the exact downstream contract that AC33 must supply.  Its hypotheses
contain local completeness, the length-space property, local curvature
comparison, and the local Hausdorff bound, but deliberately no local
compactness and no minimizing-geodesic assumption. -/
def LocalRoughDimensionProducer
    (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  IsLocallyCompleteMetricSpace X →
  IsMetricLengthSpace X →
  HasLocalFourPointLowerComparisonAtMinusOne X →
  HasLocalHausdorffDimensionAtMost X n →
  ∀ x : X, ∃ W : Set X,
    W ∈ 𝓝 x ∧ Bornology.IsBounded W ∧ roughDimension W < ⊤

/-- Elimination form of the AC16 contract, used by its local-compactness
consumer AC17. -/
theorem LocalRoughDimensionProducer.exists_bounded_neighborhood
    {X : Type*} [MetricSpace X] {n : ℕ}
    (P : LocalRoughDimensionProducer X n)
    (hcomplete : IsLocallyCompleteMetricSpace X)
    (hlength : IsMetricLengthSpace X)
    (hcurv : HasLocalFourPointLowerComparisonAtMinusOne X)
    (hdim : HasLocalHausdorffDimensionAtMost X n)
    (x : X) :
    ∃ W : Set X, W ∈ 𝓝 x ∧
      Bornology.IsBounded W ∧ roughDimension W < ⊤ :=
  P hcomplete hlength hcurv hdim x

end

end Poincare.Geometrization.Chapter04
