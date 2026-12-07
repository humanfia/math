module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

/-!
# GC blueprint, Chapter 3: metric basics

This file starts the faithful, real-valued formalization of
`master207A.tex`, Chapter 3, in source order.  It binds the opening MC01
conventions to mathlib's metric API and proves the first lemma: lower
semicontinuity of the extended length of curves under pointwise convergence.

The old `Poincare.Master207A` natural-valued executable model is deliberately
not used here.  Distances are mathlib real-valued metric distances, while curve
length is represented canonically by `eVariationOn` and therefore takes values
in `ℝ≥0∞`, as required for curves of possibly infinite length.
-/

open Filter Set
open scoped ENNReal Topology

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-! ## MC01: metric objects and balls -/

/-- The blueprint's open-ball convention is exactly mathlib's metric ball. -/
theorem mem_openBall_iff {X : Type*} [PseudoMetricSpace X]
    (p x : X) (R : ℝ) :
    x ∈ Metric.ball p R ↔ dist p x < R := by
  simp [dist_comm]

/-- The blueprint's closed-ball notation means the metric closed ball, not the
topological closure of the corresponding open ball. -/
theorem mem_closedBall_iff {X : Type*} [PseudoMetricSpace X]
    (p x : X) (R : ℝ) :
    x ∈ Metric.closedBall p R ↔ dist p x ≤ R := by
  simp [dist_comm]

/-- The separation clause distinguishing a metric from a pseudometric. -/
theorem eq_of_dist_zero {X : Type*} [MetricSpace X] {x y : X}
    (h : dist x y = 0) : x = y :=
  dist_eq_zero.mp h

/-- A distance-preserving map between metric spaces is injective. -/
theorem isometry_injective {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Isometry f) : Function.Injective f :=
  hf.injective

/-- Mathlib's `ProperSpace` convention supplies the blueprint's implication
that every proper metric space is complete. -/
theorem completeSpace_of_proper (X : Type*) [MetricSpace X] [ProperSpace X] :
    CompleteSpace X :=
  inferInstance

/-- An onto distance-preserving map, matching the blueprint's use of the word
`isometry` (mathlib's bare `Isometry` means an isometric embedding). -/
def IsOntoIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  Isometry f ∧ Function.Surjective f

/-- A pointed isometry sends the selected source basepoint to the selected
target basepoint. -/
def IsPointedIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : X) (q : Y) (f : X → Y) : Prop :=
  IsOntoIsometry f ∧ f p = q

/-! ## MC01: length and its lower semicontinuity -/

/-- A curve on the closed real interval `[a,b]`. -/
abbrev Curve (a b : ℝ) (X : Type*) := Set.Icc a b → X

/-- Extended length of a curve, as the supremum of its finite ordered
partition sums.  This is the `ℝ≥0∞` form of `L_d` in MC01. -/
def curveLength {X : Type*} [PseudoEMetricSpace X] {a b : ℝ}
    (γ : Curve a b X) : ℝ≥0∞ :=
  eVariationOn γ Set.univ

/-- A curve on the unit interval joins `x` to `y`. -/
def Curve.Joins {X : Type*} (γ : Curve 0 1 X) (x y : X) : Prop :=
  γ ⟨0, by norm_num⟩ = x ∧ γ ⟨1, by norm_num⟩ = y

/-- The length-space convention from the second definition block of MC01.
The infimum is taken in `ℝ≥0∞`, so it is `∞` if there is no joining curve. -/
def IsMetricLengthSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X,
    ENNReal.ofReal (dist x y) = sInf {ℓ : ℝ≥0∞ |
      ∃ γ : Curve 0 1 X,
        Continuous γ ∧ γ.Joins x y ∧ curveLength γ = ℓ}

/-- A unit-interval curve parameterized at constant speed along a minimizing
geodesic from `x` to `y`. -/
def IsConstantSpeedMinimizing {X : Type*} [PseudoMetricSpace X]
    (γ : Curve 0 1 X) (x y : X) : Prop :=
  Continuous γ ∧ γ.Joins x y ∧
    ∀ s t, dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * dist x y

/-- The blueprint's geodesic-space convention, expressed on the unit interval
by constant-speed reparameterization. -/
def IsMetricGeodesicSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : Curve 0 1 X, IsConstantSpeedMinimizing γ x y

/-- **MC01, lower semicontinuity of length.**

If curves converge pointwise on a fixed closed interval, the extended length
of the limit is at most the liminf of their lengths.  Continuity of the curves
is not needed for this inequality, so this theorem is slightly stronger than
the statement printed in the blueprint.
-/
theorem curveLength_le_liminf_of_pointwise
    {X : Type*} [PseudoEMetricSpace X] {a b : ℝ}
    {γ : ℕ → Curve a b X} {γlim : Curve a b X}
    (hγ : ∀ t, Tendsto (fun n ↦ γ n t) atTop (𝓝 (γlim t))) :
    curveLength γlim ≤ liminf (fun n ↦ curveLength (γ n)) atTop := by
  unfold curveLength
  rw [eVariationOn]
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hu_mem⟩⟩
  have hsum : Tendsto
      (fun k ↦ ∑ i ∈ Finset.range n,
        edist (γ k (u (i + 1))) (γ k (u i))) atTop
      (𝓝 (∑ i ∈ Finset.range n,
        edist (γlim (u (i + 1))) (γlim (u i)))) := by
    apply tendsto_finsetSum
    intro i hi
    exact (hγ (u (i + 1))).edist (hγ (u i))
  calc
    (∑ i ∈ Finset.range n,
        edist (γlim (u (i + 1))) (γlim (u i))) =
        liminf (fun k ↦ ∑ i ∈ Finset.range n,
          edist (γ k (u (i + 1))) (γ k (u i))) atTop :=
      hsum.liminf_eq.symm
    _ ≤ liminf (fun k ↦ eVariationOn (γ k) Set.univ) atTop :=
      Filter.liminf_le_liminf <| Filter.Eventually.of_forall fun k ↦
        eVariationOn.sum_le hu fun i ↦ Set.mem_univ (u i)

end

end Poincare.Geometrization.Chapter03
