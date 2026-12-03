import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_sphere_unit_degree.SplitGermDetection
import Submission.Obl.hs304_sphere_unit_degree.SupportedImage

set_option autoImplicit false

/-!
The integral support-additivity route uses actual clopen form splitting,
accepted germ roofs and point vanishing, concrete split-lagrangian surgery,
and actual supported-form descent. No unproved obligation is imported.
The endpoint gives the requested positive multiplier with n = 1.
-/

theorem Submission.hs304_sphere_unit_degree : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) (h : Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T), Submission.Lib.HS304SphereWittInputs.FiniteSignatureTests T h → Submission.Lib.HS304SphereWittInputs.SemialgebraicRationalLine T h → ∀ f : C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3), Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)), ∃ n : ℕ, 0 < n ∧ n • Submission.Lib.HS304SheafWitt.spherePush T f (Submission.Lib.HS304SheafWitt.sphereUnit T) = n • (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f • Submission.Lib.HS304SheafWitt.sphereUnit T) := by
  intro j T _h _ht _hl f
  exact Submission.Obl.hs304_sphere_unit_degree.unit_degree_torsion_of_supportedFormImage
    T (Submission.Obl.hs304_sphere_unit_degree.geometry_supportedFormImage T) f
