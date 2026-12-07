import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Geometry.Equichordal

def fanWordTrace : List Bool → List ℤ
  | [] => []
  | _ :: w => fanWordIndex 0 w :: fanWordTrace w

def fanWordActiveTrace (w : List Bool) : List ℤ :=
  (fanWordTrace w).filter (fun k => k ≠ 0)

noncomputable def fanAxialMultiplier (b : ℝ) (k : ℤ) : ℝ :=
  ((1 - 2 * b) / (1 + 2 * b)) *
    ((-1 / 2 + k - b) / (-1 / 2 + k + b))

noncomputable def fanWordCharacteristic (b : ℝ) (w : List Bool) : ℝ :=
  ((fanWordTrace w).map (fanAxialMultiplier b)).prod

def fanCharacteristicSet (b : ℝ) : Set ℝ :=
  {ν | ∃ w : List Bool, fanWordIndex 0 w = 0 ∧ fanWordCharacteristic b w = ν}

end Geometry.Equichordal
