module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz

/-!
Public wrappers for the simplex-to-cube homeomorphism in the pinned
`LeanPool.HopfProblem.Hurewicz.SecondHurewicz`, together with the coordinate
conversion from `LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`.
-/

public section

noncomputable section

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open Mathoverflow1973
open scoped unitInterval

/-- Convert Mathlib's bundled simplex to the coordinate simplex used in the
pinned geometric construction. -/
def simplexCoordinatesHomeomorph (n : ℕ) :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ
      {v : Fin (n + 1) → ℝ // (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1} where
  toFun := FirstHurewicz.toSimplex n
  invFun := FirstHurewicz.ofSimplex n
  left_inv := FirstHurewicz.ofSimplex_toSimplex n
  right_inv := FirstHurewicz.toSimplex_ofSimplex n
  continuous_toFun := (FirstHurewicz.toSimplex n).continuous
  continuous_invFun := (FirstHurewicz.ofSimplex n).continuous

/-- The standard topological simplex is a cube, with its boundary preserved. -/
def simplexCubeHomeomorph (n : ℕ) :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ (Fin n → I) :=
  (simplexCoordinatesHomeomorph n).trans (HigherHurewicz.simplexCubeHomeomorph n)

theorem simplexCubeHomeomorph_boundary_iff (n : ℕ)
    (s : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    simplexCubeHomeomorph n s ∈ Cube.boundary (Fin n) ↔ ∃ i, s.weights i = 0 := by
  exact (HigherHurewicz.simplexCubeHomeomorph_boundary_iff n
    (FirstHurewicz.toSimplex n s)).trans Iff.rfl

end Submission.Obl.hs304_simply_connected_cw_comparison
