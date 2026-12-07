module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Poincare.Geometrization.Chapter04.BufferedCorrection

@[expose] public section

/-!
# GC blueprint, Chapter 4: open Lipschitz images bound coordinate rank

This file proves AC15 directly from mathlib's audited Hausdorff-dimension
interfaces: Lipschitz maps do not increase dimension, and a subset of a
finite-dimensional real normed space with nonempty interior has full
Hausdorff dimension.
-/

open Set
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open MeasureTheory

/-- The Hausdorff dimension of a metric subspace equals the dimension of its
underlying set in the ambient metric space. -/
theorem dimH_univ_subtype_eq
    {X : Type*} [MetricSpace X] (A : Set X) :
    dimH (Set.univ : Set A) = dimH A := by
  rw [← isometry_subtype_coe.dimH_image]
  simp only [image_univ, Subtype.range_coe]

/-- **AC15, an open distance image bounds coordinate rank.** -/
theorem coordinate_rank_le_of_lipschitz_open_image
    {X : Type*} [MetricSpace X] {A : Set X}
    {m n : ℕ} {K : ℝ≥0}
    (F : A → EuclideanSpace ℝ (Fin m))
    (hF : LipschitzWith K F)
    (hdim : dimH A ≤ (n : ℝ≥0∞))
    {z : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball z r ⊆ Set.range F) :
    m ≤ n := by
  have hopen : (interior (Set.range F)).Nonempty := by
    refine ⟨z, interior_maximal hball Metric.isOpen_ball ?_⟩
    exact Metric.mem_ball_self hr
  have himage : dimH (Set.range F) = (m : ℝ≥0∞) := by
    simpa using Real.dimH_of_nonempty_interior hopen
  have hrange : dimH (Set.range F) ≤ dimH (Set.univ : Set A) :=
    hF.dimH_range_le
  have hmn : (m : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
    calc
      (m : ℝ≥0∞) = dimH (Set.range F) := himage.symm
      _ ≤ dimH (Set.univ : Set A) := hrange
      _ = dimH A := dimH_univ_subtype_eq A
      _ ≤ (n : ℝ≥0∞) := hdim
  exact_mod_cast hmn

end

end Poincare.Geometrization.Chapter04
