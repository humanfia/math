import Mathlib
namespace Submission.Lib.LevelTwentyFiveChart
open Polynomial
noncomputable section
def quintic : (RatFunc ℚ)[X] :=
  let h : (RatFunc ℚ)[X] := C (1 + (RatFunc.X : RatFunc ℚ)⁻¹)
  let n := X ^ 2 - (h ^ 3 + h + 1) * X + h
  let d := (h ^ 2 - h + 1) * X - h
  h ^ 3 * X * n ^ 2 + ((1 - h ^ 5) * X - h) * n * d - h * X * (X - h) * d ^ 2
abbrev AffineRing := ↥(integralClosure ℚ[X] (AdjoinRoot quintic))
abbrev Point := AffineRing →ₐ[ℚ] ℚ
end
end Submission.Lib.LevelTwentyFiveChart
