import Mathlib
import Submission.Lib.TetrahedronDegree
import Submission.Lib.TetrahedronIntegral
import Submission.Obl.Configuration__existsPoweredPairDirection.CellFilling
import Submission.Obl.Configuration__existsPoweredPairDirection.Direction
import Submission.Obl.Configuration__existsPoweredPairDirection.SpherePower
set_option linter.unusedVariables false

/-!
# `Submission.Configuration.existsPoweredPairDirection`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Configuration__existsPoweredPairDirection`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Configuration__existsPoweredPairDirection/`
belong to this obligation.
-/

open Submission.Obl.Configuration__existsPoweredPairDirection

theorem Submission.Configuration.existsPoweredPairDirection : ∀ p : Submission.Lib.TetrahedronIntegral.SmoothLoop, Nonempty (Submission.Lib.TetrahedronDegree.DirectionMap p) :=
  exists_of_powerFilling (powerFilling_of_spherePowerNull sphere_power_null)
