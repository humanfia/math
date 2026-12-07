module

public import Mathlib
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexHomeomorphism
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open Mathoverflow1973 FirstHurewicz
open scoped unitInterval

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

/-- The parameter pair of a singular simplex is homeomorphic to the cubical parameter pair. -/
public theorem simplex_cube_pair (n : ℕ) :
    ∃ e : Convexity.StdSimplex ℝ (Fin (n+1)) ≃ₜ (Fin n → I), ∀ s,
      e s ∈ Cube.boundary (Fin n) ↔ ∃ j, s.weights j = 0 := by
  let d : Convexity.StdSimplex ℝ (Fin (n+1)) ≃ₜ FirstHurewicz.Simplex n := {
    toFun := toSimplex n
    invFun := ofSimplex n
    left_inv := ofSimplex_toSimplex n
    right_inv := toSimplex_ofSimplex n
    continuous_toFun := (toSimplex n).continuous
    continuous_invFun := (ofSimplex n).continuous }
  exact ⟨d.trans (HigherHurewicz.simplexCubeHomeomorph n), fun s ↦
    HigherHurewicz.simplexCubeHomeomorph_boundary_iff n (d s)⟩

end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
