module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Poincare.Geometrization.Chapter04.CurvatureZeroComparison

@[expose] public section

/-!
# GC blueprint, Chapter 4: variable-curvature comparison interfaces

This file supplies the comparison predicates and source-qualified local
Toponogov contract consumed by AC36.  The signed angle parameter remains
`-κ`, including `κ = 0`; it is never replaced by curvature `-1`.

The Toponogov contract explicitly consumes the intrinsic length-space,
local compactness, finite-dimensionality, and local four-point hypotheses.
It separately requires the three strict side bounds and completeness of
the closed `2D`-balls at every possible radial-subtriangle vertex.  No
global completeness of the intrinsic space is assumed or inferred.

Repeated-point four-point inequalities are proved directly from the angle
convention and the universal `[0,π]` bounds.  Thus distinct-point local
comparison remains usable when radial paths have colliding points.
-/

open Filter Set
open scoped ENNReal Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

theorem nonpositiveCurvatureComparisonAngle_nonneg
    {X : Type*} [PseudoMetricSpace X] (k : ℝ) (p x y : X) :
    0 ≤ nonpositiveCurvatureComparisonAngle k p x y :=
  (nonpositiveCurvatureComparisonAngleOfSides_mem_Icc _ _ _ _).1

theorem nonpositiveCurvatureComparisonAngle_le_pi
    {X : Type*} [PseudoMetricSpace X] (k : ℝ) (p x y : X) :
    nonpositiveCurvatureComparisonAngle k p x y ≤ Real.pi :=
  (nonpositiveCurvatureComparisonAngleOfSides_mem_Icc _ _ _ _).2

/-- Equal noncentral endpoints give cosine one in both model geometries,
also when the common radial side is zero. -/
theorem nonpositiveCurvatureComparisonCosine_self_zero (k a : ℝ) :
    nonpositiveCurvatureComparisonCosine k a a 0 = 1 := by
  by_cases hk : k = 0
  · rw [hk, nonpositiveCurvatureComparisonCosine_zero]
    by_cases ha : a = 0
    · simp [ha]
    rw [euclideanComparisonCosine_of_ne_zero ha ha]
    field_simp
    ring
  · rw [nonpositiveCurvatureComparisonCosine, ite_eq_right hk, mul_zero]
    let u := Real.sqrt (-k) * a
    change hyperbolicComparisonCosine u u 0 = 1
    by_cases hu : u = 0
    · simp [hyperbolicComparisonCosine, hu]
    have hs : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
    rw [hyperbolicComparisonCosine, ite_eq_right (not_or_intro hu hu), Real.cosh_zero]
    apply (div_eq_one_iff_eq (mul_ne_zero hs hs)).2
    nlinarith [Real.cosh_sq_sub_sinh_sq u]

@[simp] theorem nonpositiveCurvatureComparisonAngle_same_endpoint
    {X : Type*} [PseudoMetricSpace X] (k : ℝ) (p x : X) :
    nonpositiveCurvatureComparisonAngle k p x x = 0 := by
  simp only [nonpositiveCurvatureComparisonAngle, dist_self,
    nonpositiveCurvatureComparisonAngleOfSides,
    nonpositiveCurvatureComparisonCosine_self_zero, Real.arccos_one]

@[simp] theorem nonpositiveCurvatureComparisonAngle_self_left
    {X : Type*} [PseudoMetricSpace X] (k : ℝ) (p y : X) :
    nonpositiveCurvatureComparisonAngle k p p y = 0 := by
  simp [nonpositiveCurvatureComparisonAngle, nonpositiveCurvatureComparisonAngleOfSides,
    nonpositiveCurvatureComparisonCosine, hyperbolicComparisonCosine,
    euclideanComparisonCosine]

@[simp] theorem nonpositiveCurvatureComparisonAngle_self_right
    {X : Type*} [PseudoMetricSpace X] (k : ℝ) (p x : X) :
    nonpositiveCurvatureComparisonAngle k p x p = 0 := by
  simp [nonpositiveCurvatureComparisonAngle, nonpositiveCurvatureComparisonAngleOfSides,
    nonpositiveCurvatureComparisonCosine, hyperbolicComparisonCosine,
    euclideanComparisonCosine]

/-- Comparison angles transport whenever their three defining distances
agree, in particular between intrinsic and ambient metrics. -/
theorem nonpositiveCurvatureComparisonAngle_eq_of_dist_eq
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (k : ℝ) {p x y : X} {p' x' y' : Y}
    (hpx : dist p x = dist p' x') (hpy : dist p y = dist p' y')
    (hxy : dist x y = dist x' y') :
    nonpositiveCurvatureComparisonAngle k p x y =
      nonpositiveCurvatureComparisonAngle k p' x' y' := by
  simp only [nonpositiveCurvatureComparisonAngle, hpx, hpy, hxy]

/-- The four-point inequality on a region, with a signed curvature
parameter.  AC36 uses this predicate at `k = -κ`. -/
def HasFourPointLowerComparisonAtCurvatureOn
    {X : Type*} [PseudoMetricSpace X] (k : ℝ) (W : Set X) : Prop :=
  ∀ p ∈ W, ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
    nonpositiveCurvatureComparisonAngle k p x y +
        nonpositiveCurvatureComparisonAngle k p y z +
        nonpositiveCurvatureComparisonAngle k p z x ≤ 2 * Real.pi

/-- Every point has a neighborhood with the signed-curvature four-point
inequality.  The neighborhood need not be complete. -/
def HasLocalFourPointLowerComparisonAtCurvature
    (X : Type*) [PseudoMetricSpace X] (k : ℝ) : Prop :=
  ∀ p : X, ∃ W : Set X, W ∈ 𝓝 p ∧ HasFourPointLowerComparisonAtCurvatureOn k W

theorem HasFourPointLowerComparisonAtCurvatureOn.mono
    {X : Type*} [PseudoMetricSpace X] {k : ℝ} {V W : Set X}
    (hW : HasFourPointLowerComparisonAtCurvatureOn k W) (hVW : V ⊆ W) :
    HasFourPointLowerComparisonAtCurvatureOn k V := by
  intro p hp x hx y hy z hz
  exact hW p (hVW hp) x (hVW hx) y (hVW hy) z (hVW hz)

/-- A local four-point neighborhood can be chosen to be an actual
positive-radius ball. -/
theorem HasLocalFourPointLowerComparisonAtCurvature.exists_ball
    {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    (hlocal : HasLocalFourPointLowerComparisonAtCurvature X k) (p : X) :
    ∃ r : ℝ, 0 < r ∧
      HasFourPointLowerComparisonAtCurvatureOn k (Metric.ball p r) := by
  obtain ⟨W, hW, hfour⟩ := hlocal p
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  exact ⟨r, hr, hfour.mono hrW⟩

/-- Every collision in a quadruple satisfies the four-point sum bound
without a curvature assumption.  In particular radial geodesics need not
be proved disjoint before applying a local comparison neighborhood. -/
theorem nonpositiveCurvature_fourPoint_sum_le_of_collision
    {X : Type*} [PseudoMetricSpace X] (k : ℝ) (p x y z : X)
    (hcollision : p = x ∨ p = y ∨ p = z ∨ x = y ∨ y = z ∨ z = x) :
    nonpositiveCurvatureComparisonAngle k p x y +
        nonpositiveCurvatureComparisonAngle k p y z +
        nonpositiveCurvatureComparisonAngle k p z x ≤ 2 * Real.pi := by
  have hxy := nonpositiveCurvatureComparisonAngle_le_pi k p x y
  have hyz := nonpositiveCurvatureComparisonAngle_le_pi k p y z
  have hzx := nonpositiveCurvatureComparisonAngle_le_pi k p z x
  rcases hcollision with h | h | h | h | h | h <;> subst_vars <;>
    simp only [nonpositiveCurvatureComparisonAngle_same_endpoint,
      nonpositiveCurvatureComparisonAngle_self_left,
      nonpositiveCurvatureComparisonAngle_self_right, zero_add, add_zero] at * <;>
    linarith [Real.pi_pos]

/-- A distinct-quadruple comparison suffices for the full regional
predicate because all collision cases are automatic. -/
theorem hasFourPointLowerComparisonAtCurvatureOn_of_distinct
    {X : Type*} [PseudoMetricSpace X] {k : ℝ} {W : Set X}
    (hfour : ∀ p ∈ W, ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
      p ≠ x → p ≠ y → p ≠ z → x ≠ y → y ≠ z → z ≠ x →
      nonpositiveCurvatureComparisonAngle k p x y +
          nonpositiveCurvatureComparisonAngle k p y z +
          nonpositiveCurvatureComparisonAngle k p z x ≤ 2 * Real.pi) :
    HasFourPointLowerComparisonAtCurvatureOn k W := by
  intro p hp x hx y hy z hz
  by_cases hcollision : p = x ∨ p = y ∨ p = z ∨ x = y ∨ y = z ∨ z = x
  · exact nonpositiveCurvature_fourPoint_sum_le_of_collision k p x y z hcollision
  · push Not at hcollision
    exact hfour p hp x hx y hy z hz hcollision.1 hcollision.2.1
      hcollision.2.2.1 hcollision.2.2.2.1 hcollision.2.2.2.2.1 hcollision.2.2.2.2.2

/-- Included comparison angles do not decrease when both radial endpoints
are moved inward through positive path parameters.  Zero path parameters
are excluded because their comparison angles are defined to be zero. -/
def HasRadialAngleMonotonicityAtCurvature
    {Z : Type*} [MetricSpace Z] (k : ℝ) (q x y : Z)
    (γx γy : Curve 0 1 Z) : Prop :=
  ∀ s t : Set.Icc (0 : ℝ) 1, 0 < (s : ℝ) → 0 < (t : ℝ) →
    nonpositiveCurvatureComparisonAngle k q x y ≤
      nonpositiveCurvatureComparisonAngle k q (γx s) (γy t)

/-- Finitely many nonconstant minimizing radial paths meet a prescribed
neighborhood at one common positive radial distance.  Their meeting points
may coincide.  The parameters lie strictly between zero and one. -/
theorem exists_common_radial_parameters_in_nhds
    {ι X : Type*} [Fintype ι] [Nonempty ι] [MetricSpace X]
    (x : X) (y : ι → X) (γ : ι → Curve 0 1 X)
    (hmin : ∀ i, IsConstantSpeedMinimizing (γ i) x (y i))
    (hxy : ∀ i, x ≠ y i) {Ω : Set X} (hΩ : Ω ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∃ t : ι → Set.Icc (0 : ℝ) 1,
      (∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1) ∧
      (∀ i, dist x (γ i (t i)) = r) ∧
      (∀ i, γ i (t i) ∈ Ω) := by
  obtain ⟨η, hη, hηΩ⟩ := Metric.mem_nhds_iff.mp hΩ
  have hlength (i : ι) : 0 < dist x (y i) := dist_pos.mpr (hxy i)
  let L : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ dist x (y i))
  have hL : 0 < L := by
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _hi ↦ hlength i)
  have hLle (i : ι) : L ≤ dist x (y i) :=
    Finset.inf'_le (fun j ↦ dist x (y j)) (Finset.mem_univ i)
  let r : ℝ := min η L / 2
  have hr : 0 < r := div_pos (lt_min hη hL) (by norm_num)
  have hrη : r < η := by
    dsimp only [r]
    linarith [min_le_left η L]
  have hrlen (i : ι) : r < dist x (y i) := by
    have hLi := hLle i
    dsimp only [r]
    linarith [min_le_right η L]
  let t : ι → Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨r / dist x (y i), div_nonneg hr.le (hlength i).le,
      ((div_lt_one (hlength i)).mpr (hrlen i)).le⟩
  have ht (i : ι) : 0 < (t i : ℝ) ∧ (t i : ℝ) < 1 :=
    ⟨div_pos hr (hlength i), (div_lt_one (hlength i)).mpr (hrlen i)⟩
  have hdist (i : ι) : dist x (γ i (t i)) = r := by
    let zero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    have hzero : γ i zero = x := (hmin i).2.1.1
    calc
      dist x (γ i (t i)) = dist (γ i zero) (γ i (t i)) := by rw [hzero]
      _ = |(zero : ℝ) - (t i : ℝ)| * dist x (y i) := (hmin i).2.2 zero (t i)
      _ = r := by
        simp only [zero, zero_sub, abs_neg, abs_of_nonneg (t i).2.1]
        exact div_mul_cancel₀ r (hlength i).ne'
  refine ⟨r, hr, t, ht, hdist, fun i ↦ hηΩ ?_⟩
  rw [Metric.mem_ball, dist_comm, hdist i]
  exact hrη

/-- **Source-qualified local Toponogov input at curvature `-κ`.**

The length-space, local compactness, finite Hausdorff dimension, and local
curvature hypotheses are explicit premises of the input.  The remaining
conditions are the KL domain safeguard: both radial paths minimize, every
radial subtriangle has all sides shorter than `D`, and its vertices have
complete closed `2D`-balls.  The contract is not a proof of the cited local
Toponogov theorem; AC36 proves these domain premises before invoking it.
-/
def LocalToponogovNonpositiveCurvature
    {Z : Type*} [MetricSpace Z] (κ : ℝ) : Prop :=
  0 ≤ κ →
  IsMetricLengthSpace Z →
  LocallyCompactSpace Z →
  dimH (Set.univ : Set Z) < ⊤ →
  HasLocalFourPointLowerComparisonAtCurvature Z (-κ) →
  ∀ D : ℝ, 0 < D →
    ∀ {q x y : Z} {γx γy : Curve 0 1 Z},
      IsConstantSpeedMinimizing γx q x →
      IsConstantSpeedMinimizing γy q y →
      (∀ s, dist q (γx s) < D) →
      (∀ t, dist q (γy t) < D) →
      (∀ s t, dist (γx s) (γy t) < D) →
      (∀ z ∈ Set.range γx ∪ Set.range γy,
        IsComplete (Metric.closedBall z (2 * D))) →
      HasRadialAngleMonotonicityAtCurvature (-κ) q x y γx γy

end

end Poincare.Geometrization.Chapter04
