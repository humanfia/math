import Submission.Obl.hs304_semialgebraic_sphere_duality.FiniteComplex
import Submission.Obl.hs304_semialgebraic_sphere_duality.SimplexFrozen
import Submission.Obl.hs304_semialgebraic_sphere_duality.SourceReduction
import Submission.Obl.hs304_ball_dual_constant_envelope

/-!
# Assembly

The compact-ball dual normal form (accepted o187), the simplex transport
(`SimplexFrozen.simplex_frozen_statement`, x0629), the finite-complex
propagation (`FiniteComplex.finite_complex_dual_semialgebraic`, x0636) and the
reduction to pushed constant-source duals with the orientation membership
(`SourceReduction`, `ThickClosure`, `Orientation`, x0629) give the full
statement.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_sphere_duality

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance assemblyDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance assemblyTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

theorem semialgebraicDuality_assembled {j : ℕ} (T : Geometry j) : SemialgebraicDuality T := by
  apply semialgebraicDuality_of_literal_source_duals T
  intro N K hK f hf Q hQ
  have hsimplex := simplex_frozen_statement j T (Submission.hs304_ball_dual_constant_envelope j T)
  exact finite_complex_dual_semialgebraic T hsimplex N K hK (polyhedronTestSpace N K hK)
    (Homeomorph.refl _) f hf Q hQ

end
end Submission.Obl.hs304_semialgebraic_sphere_duality
