-- Adapted from: here:o014
import Mathlib
import ChallengeDeps

/-! Compactly supported piecewise affine changes of coordinates and elementary
triangle moves of polygonal knot images in Euclidean three-space. -/

namespace Submission.Lib.PolygonalMoves

open LeanEval.KnotTheory

/-- The homeomorphism is affine on each of finitely many closed tetrahedra
and fixes every point outside their union. -/
def FinitePL (f : R3 ≃ₜ R3) : Prop :=
  ∃ T : Finset (Fin 4 → R3),
    (∀ c ∈ T, AffineIndependent ℝ c ∧ ∃ A : R3 →ᵃ[ℝ] R3,
      Set.EqOn f A (convexHull ℝ (Set.range c))) ∧
    ∀ x, (∀ c ∈ T, x ∉ convexHull ℝ (Set.range c)) → f x = x

/-- Replace the first edge by the two other sides of a triangle whose closed
disk misses the complementary open arc of the original polygon. -/
def TriangleExpansion (P Q : PLKnot) : Prop :=
  ∃ (a b c : R3) (tail : List R3),
    P.vertices = a :: b :: tail ∧ Q.vertices = a :: c :: b :: tail ∧
    ∀ s ∈ Set.Ioo 1 (P.vertices.length : ℝ),
      plCurve P.vertices s ∉ convexHull ℝ ({a, b, c} : Set R3)

/-- An elementary expansion on unoriented images. Each move can choose its
own simple presentations, including a cyclic choice of the edge to expand. -/
def TriangleMove (S U : Set R3) : Prop :=
  ∃ P Q : PLKnot, P.IsSimple ∧ Q.IsSimple ∧ P.image = S ∧ Q.image = U ∧ TriangleExpansion P Q

end Submission.Lib.PolygonalMoves
