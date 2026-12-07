module

public import Poincare.Geometrization.Chapter04.FiniteRankChart
public import Poincare.Geometrization.Chapter04.IntrinsicLocalCompleteness

@[expose] public section

/-!
# GC blueprint, Chapter 4: dimension transfer on a common metric region

AC29 uses AC13's equality of intrinsic and ambient distances on one small
region.  On that region the carrier coercion is an isometry, so its intrinsic
Hausdorff dimension is bounded by the ambient dimension of the original
region.
-/

open Set
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open MeasureTheory

/-- A subset on which the intrinsic and ambient distances agree has no larger
intrinsic Hausdorff dimension than the ambient carrier region. -/
theorem dimH_intrinsic_subset_le_ambient_region
    {X : Type*} [MetricSpace X] {U : Set X}
    [MetricSpace (IntrinsicRegion U)] (A : Set (IntrinsicRegion U))
    (hdist : ∀ y ∈ A, ∀ z ∈ A,
      dist y z = dist (y : X) (z : X)) :
    dimH A ≤ dimH U := by
  let f : A → X := fun y ↦ (y.1 : X)
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro y z
    change dist (y.1 : X) (z.1 : X) = dist y z
    exact (hdist y y.2 z z.2).symm
  have himage : f '' (Set.univ : Set A) ⊆ U := by
    rintro x ⟨y, _hy, rfl⟩
    exact y.1.property
  calc
    dimH A = dimH (Set.univ : Set A) := (dimH_univ_subtype_eq A).symm
    _ = dimH (f '' (Set.univ : Set A)) := (hf.dimH_image _).symm
    _ ≤ dimH U := dimH_mono himage

end

end Poincare.Geometrization.Chapter04
