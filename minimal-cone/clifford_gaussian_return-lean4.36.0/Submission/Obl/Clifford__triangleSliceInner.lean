import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordAngular
import Submission.Lib.CliffordEnergy
import Submission.Lib.CliffordSlice
import Submission.Lib.CliffordTriangle
import Submission.Lib.CliffordWindow
import Submission.Obl.Clifford__triangleSliceInner.Checks

/-! # The inner multiplier for the constrained second variation

The rational multiplier and the edge tests are verified in Route and
Fields. Checks verifies strict interior positivity throughout the window.
-/

open Submission.Obl.Clifford__triangleSliceInner

theorem Submission.Clifford.triangleSliceInner : ∀ A : Submission.Lib.CliffordAngular.Angular.Function2, Submission.Lib.CliffordTriangle.Triangle.Data A → Submission.Lib.CliffordWindow.Window A → Submission.Lib.CliffordSlice.Certificate A 0 (79/200) := by
  intro A ha hw
  exact Road.inner_certificate ha hw all_inside
