import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordAngular
import Submission.Lib.CliffordEnergy
import Submission.Lib.CliffordSlice
import Submission.Lib.CliffordTriangle
import Submission.Lib.CliffordWindow
import Submission.Obl.Clifford__triangleSliceOuter.Checks

/-! # The multiplier on [39/50, 1]

The continuous multiplier consists of fourteen rational pieces.
Its differential inequality follows from the angular flux comparison
and the verified interior and endpoint signs. We use the general
comparison and rectangle checker from the inner interval with the outer
interval's coefficients and subdivision.
-/

open Submission.Obl.Clifford__triangleSliceOuter
open Submission.Obl.Clifford__triangleSliceInner.Road

theorem Submission.Clifford.triangleSliceOuter : ∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → Submission.Lib.CliffordSlice.Certificate A (39/50) 1 := by
  intro A ha hw
  have targets := targets_of_inside ha hw Road.outer_edges Taylor.all_inside
  exact sufficient Road.outer_checked (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) targets
