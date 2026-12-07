import Mathlib
import ChallengeDeps

/-! Facewise regular extensions and conical germs for a triangulated map of three-space. -/

namespace Submission.Lib.TriangulatedCones

open LeanEval.KnotTheory Set

/-- The restriction to each closed simplex has a smooth ambient extension with
injective derivative on a neighborhood of the whole simplex. -/
def RegularOnFaces (K : Geometry.SimplicialComplex ℝ R3) (f : R3 → R3) : Prop :=
  ∀ s ∈ K.faces, ∃ (u : R3 → R3) (V : Set R3), IsOpen V ∧
    convexHull ℝ (s : Set R3) ⊆ V ∧ EqOn f u (convexHull ℝ (s : Set R3)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) u V ∧ ∀ x ∈ V, Function.Injective (fderiv ℝ u x)

/-- On a ball about a, the map commutes with all radial contractions about a
in the source and about f a in the target. -/
def ConicalAt (f : R3 → R3) (a : R3) : Prop :=
  ∃ r > 0, ∀ x ∈ Metric.ball a r, ∀ t ∈ Icc (0 : ℝ) 1,
    f (a + t • (x - a)) = f a + t • (f x - f a)

end Submission.Lib.TriangulatedCones
