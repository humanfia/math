import Mathlib
import ChallengeDeps
import Submission.Lib.LevelTwentyFiveChart
import Submission.Obl.Mazur__x25_reduction_cusps_at_three.Reduction
namespace Submission.Obl.Mazur__x25_reduction_cusps_at_three
open Submission.Lib.LevelTwentyFiveChart
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : IsLinearTopology ℤ_[3] ℤ_[3] := Submission.Lib.CuspDiskDescent.padic_linearTopology 3
end
end Submission.Obl.Mazur__x25_reduction_cusps_at_three
