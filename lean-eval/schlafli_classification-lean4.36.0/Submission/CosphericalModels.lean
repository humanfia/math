import Submission.SymmetryInvariants

noncomputable section

namespace Submission.CosphericalModels

open LeanEval.Geometry.SchlafliClassification
open Submission.SymmetryInvariants

/-- Every point of a finite set lying on a nondegenerate Euclidean sphere is
an extreme point of its convex hull. -/
theorem cospherical_vertices_eq_extremePoints {d : ℕ}
    (V : Finset (E d)) (r : ℝ) (hr : r ≠ 0)
    (hnorm : ∀ x ∈ V, ‖x‖ = r) :
    (V : Set (E d)) =
      Set.extremePoints ℝ (convexHull ℝ (V : Set (E d))) := by
  apply Set.Subset.antisymm
  · intro x hx
    let S : Set (E d) := (V : Set (E d))
    have hverticesBall :
        S ⊆ Metric.closedBall (0 : E d) r := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right, hnorm y hy]
    have hHullBall :
        convexHull ℝ S ⊆ Metric.closedBall (0 : E d) r :=
      convexHull_min hverticesBall (convex_closedBall (0 : E d) r)
    have hxSphere :
        x ∈ Metric.sphere (0 : E d) r := by
      rw [Metric.mem_sphere, dist_zero_right, hnorm x hx]
    have hxExtremeBall :
        x ∈ Set.extremePoints ℝ (Metric.closedBall (0 : E d) r) :=
      StrictConvexSpace.sphere_subset_extremePoints_closedBall
        (0 : E d) r hxSphere
    have hxHull : x ∈ convexHull ℝ S :=
      subset_convexHull ℝ S hx
    exact
      ((isExtreme_singleton.mpr hxExtremeBall).mono
        hHullBall (Set.singleton_subset_iff.mpr hxHull)).mem_extremePoints
  · exact extremePoints_convexHull_subset

/-- A finite nonempty cospherical point configuration as a challenge
polytope. -/
def ofCospherical {d : ℕ}
    (V : Finset (E d)) (hV : V.Nonempty)
    (r : ℝ) (hr : r ≠ 0)
    (hnorm : ∀ x ∈ V, ‖x‖ = r) :
    ConvexPolytope d where
  vertices := V
  vertices_nonempty := hV
  vertices_eq_extremePoints :=
    cospherical_vertices_eq_extremePoints V r hr hnorm

/-- A linear isometry that permutes the listed vertices is a symmetry of a
polytope constructed from those vertices. -/
theorem isSymmetry_of_image_vertices {d : ℕ}
    (P : ConvexPolytope d) (φ : E d ≃ₗᵢ[ℝ] E d)
    (hφ : φ '' (P.vertices : Set (E d)) =
      (P.vertices : Set (E d))) :
    P.isSymmetry φ.toAffineIsometryEquiv := by
  rw [ConvexPolytope.isSymmetry, ConvexPolytope.toSet]
  change
    φ '' convexHull ℝ (P.vertices : Set (E d)) =
      convexHull ℝ (P.vertices : Set (E d))
  calc
    φ '' convexHull ℝ (P.vertices : Set (E d)) =
        convexHull ℝ
          (φ '' (P.vertices : Set (E d))) := by
      simpa using
        φ.toLinearEquiv.toAffineMap.image_convexHull
          (P.vertices : Set (E d))
    _ = convexHull ℝ (P.vertices : Set (E d)) :=
      congrArg (convexHull ℝ) hφ

end Submission.CosphericalModels
