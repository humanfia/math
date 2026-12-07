import Submission.FaceFiniteness

noncomputable section

namespace Submission.FaceSections

open LeanEval.Geometry.SchlafliClassification
open Submission.PolytopeFaces

/-- The extreme points of an exposed face are precisely the original
polytope vertices contained in that face. -/
theorem extremePoints_face_eq_faceVertices {d : ℕ}
    (P : ConvexPolytope d) {F : Set (E d)}
    (hF : P.IsFace F) :
    Set.extremePoints ℝ F =
      (faceVertices P F : Set (E d)) := by
  have hvertices :
      (P.vertices : Set (E d)) =
        Set.extremePoints ℝ P.toSet :=
    P.vertices_eq_extremePoints
  calc
    Set.extremePoints ℝ F =
        F ∩ Set.extremePoints ℝ P.toSet :=
      hF.1.isExtreme.extremePoints_eq
    _ = F ∩ (P.vertices : Set (E d)) := by
      rw [← hvertices]
    _ = (faceVertices P F : Set (E d)) :=
      (coe_faceVertices P F).symm

/-- Regard a nonempty exposed face as a convex polytope in the same
ambient Euclidean space. Its listed vertices are inherited from the
original polytope. -/
noncomputable def asPolytope {d : ℕ}
    (P : ConvexPolytope d) {F : Set (E d)}
    (hF : P.IsFace F) :
    ConvexPolytope d where
  vertices := faceVertices P F
  vertices_nonempty :=
    faceVertices_nonempty P hF.1 hF.2
  vertices_eq_extremePoints := by
    rw [← exposedFace_eq_convexHull_faceVertices
      P hF.1 hF.2]
    exact (extremePoints_face_eq_faceVertices P hF).symm

@[simp]
theorem asPolytope_vertices {d : ℕ}
    (P : ConvexPolytope d) {F : Set (E d)}
    (hF : P.IsFace F) :
    (asPolytope P hF).vertices =
      faceVertices P F :=
  rfl

@[simp]
theorem asPolytope_toSet {d : ℕ}
    (P : ConvexPolytope d) {F : Set (E d)}
    (hF : P.IsFace F) :
    (asPolytope P hF).toSet = F := by
  change
    convexHull ℝ (faceVertices P F : Set (E d)) = F
  exact
    (exposedFace_eq_convexHull_faceVertices
      P hF.1 hF.2).symm

@[simp]
theorem asPolytope_dim {d : ℕ}
    (P : ConvexPolytope d) {F : Set (E d)}
    (hF : P.IsFace F) :
    (asPolytope P hF).dim =
      ConvexPolytope.faceDim F := by
  unfold ConvexPolytope.dim ConvexPolytope.faceDim
  rw [asPolytope_toSet]

theorem asPolytope_isFace_iff {d : ℕ}
    (P : ConvexPolytope d) {F H : Set (E d)}
    (hF : P.IsFace F) :
    (asPolytope P hF).IsFace H ↔
      IsExposed ℝ F H ∧ H.Nonempty := by
  unfold ConvexPolytope.IsFace
  rw [asPolytope_toSet]

end Submission.FaceSections
