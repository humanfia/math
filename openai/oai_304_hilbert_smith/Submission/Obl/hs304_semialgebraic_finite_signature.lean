import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_semialgebraic_sphere_duality
import Submission.Obl.hs304_semialgebraic_generator_regular_ball
import Submission.Obl.hs304_semialgebraic_regular_thick_closure
import Submission.Obl.hs304_regular_ball_middle_duality
import Submission.Obl.hs304_semialgebraic_finite_signature.MiddleTests

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_semialgebraic_finite_signature

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance glueDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance glueTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- Generator regularity, thick closure, and the compatible local comparison
supply the exact actual-stalk input of the proved signature helpers. -/
theorem finiteStalkDuality_from_regular_balls (j : ℕ) (T : Geometry j) :
    FiniteStalkDuality T := by
  intro O hO
  obtain ⟨center, radius, hr, i, hi, hregular⟩ :=
    Submission.hs304_semialgebraic_regular_thick_closure (2 * j + 3)
      (Submission.hs304_semialgebraic_generator_regular_ball (2 * j + 3)) O hO
  obtain ⟨P, hP, hdual, hfinite, compare, hnatural, hcoherent⟩ :=
    Submission.hs304_regular_ball_middle_duality j T center radius hr i hi O hregular
  refine ⟨i ⟨center, Metric.mem_ball_self hr⟩, P, hP, ⟨?_⟩⟩
  exact
    { finite := hfinite
      dual_stable := hdual
      compare := compare
      natural := hnatural
      coherent := hcoherent }

end

end Submission.Obl.hs304_semialgebraic_finite_signature

/-- Every finite list is tested on its own regular ball, with the sign of the
specified constant-line orientation normalized by the checked helpers. -/
theorem Submission.hs304_semialgebraic_finite_signature : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) (h : Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T), Submission.Lib.HS304SphereWittInputs.FiniteSignatureTests T h := by
  intro j T h
  exact Submission.Obl.hs304_semialgebraic_finite_signature.finiteSignatureTests_of_finiteStalkDuality
    h (Submission.Obl.hs304_semialgebraic_finite_signature.finiteStalkDuality_from_regular_balls j T)
