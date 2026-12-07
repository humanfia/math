import Submission.Candidates
import Submission.PolygonRegular

namespace Submission.LowerBounds

open LeanEval.Geometry.PlatonicClassification
open Submission.Candidates
open Submission.PolygonRegular

/-- The fully verified numerical lower-bound content: infinitely many
polygon classes and at least the simplex, cube, and cross-polytope
classes in every dimension at least three. -/
theorem platonic_lower_bounds :
    platonicCount 2 = ⊤ ∧
      ∀ d, 3 ≤ d → 3 ≤ platonicCount d := by
  refine ⟨platonicCount_two_eq_top, ?_⟩
  intro d hd
  have hdim : d - 1 + 1 = d :=
    Nat.sub_add_cancel (by omega)
  simpa only [hdim] using
    three_le_platonicCount (d - 1) (by omega)

end Submission.LowerBounds
