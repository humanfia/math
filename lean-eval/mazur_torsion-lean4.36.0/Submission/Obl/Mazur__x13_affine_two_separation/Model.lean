import Submission.Lib.LevelThirteenChartPairs
namespace Submission.Obl.Mazur__x13_affine_two_separation
open Polynomial QuadraticAlgebra Submission.Lib.LevelThirteenChartPairs
noncomputable section
variable (R : Type*) [CommRing R]
abbrev scalar := algebraMap R[X] (Chart R)
def overZero : Chart R := ⟨X^2, -(X^3+1)⟩
theorem norm_overZero : (overZero R).norm = -X := by
  rw [QuadraticAlgebra.norm_def]
  simp [overZero, hPoly, gPoly]
  ring
end
end Submission.Obl.Mazur__x13_affine_two_separation
