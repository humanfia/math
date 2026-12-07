import Submission.Lib.AbelDegreeSpecialization.GenericDegree
import Submission.Lib.AbelSum
/-! Adapted from: here:o037 (x0164, commit 8f1831a).
Separable dominance of an ordered Abel sum from a bound on its degree. -/
namespace Submission.Lib.AbelDegreeSpecialization
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.AbelSum
noncomputable section
universe u
variable {S : Scheme.{u}} (U : Over S)
abbrev tuple (n : ℕ) := piObj fun _ : Fin n ↦ U
abbrev coordinate {n : ℕ} (i : Fin n) : tuple U n ⟶ U := Pi.π _ i
end
end Submission.Lib.AbelDegreeSpecialization
