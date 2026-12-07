import Mathlib
import ChallengeDeps

/-! Triangulated boundary values on compact polyhedral regions in three-space. -/

namespace Submission.Lib.PolyhedralBoundary

open LeanEval.KnotTheory Set

/-- A compact regular closed region whose frontier is a surface without boundary,
with a finite geometric triangulation on which the prescribed map is simplexwise affine. -/
def BoundaryMap (P : Set R3) (f : R3 → R3) : Prop :=
  IsCompact P ∧ closure (interior P) = P ∧
  Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (frontier P)) ∧
  ∃ T : Geometry.SimplicialComplex ℝ R3, T.faces.Finite ∧ T.space = frontier P ∧
    ∀ s ∈ T.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn f L (convexHull ℝ (s : Set R3))

end Submission.Lib.PolyhedralBoundary
