import Submission.Lib.MonopoleCoulomb
import Submission.Lib.MonopoleProjection

/-! # Irreducible solutions in a parameterized Coulomb slice -/

namespace Submission.Lib.MonopoleSliceCover

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.MonopoleCurve Submission.Lib.MonopoleProjection
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] [CompactSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  {g : Background a c}

/-- A smooth irreducible representative in the family over perturbations and couplings. -/
structure Point (F : CurlFamily g) where
  parameter : Parameters
  coupling : ℝ
  config : Configuration I M
  above_one : 1 < coupling
  irreducible : IrreducibleAt g (F.form parameter) coupling config

/-- The product of parameter and coupling balls with the center's affine graph slice ball. -/
def Point.InSlice {F : CurlFamily g} (center z : Point F) (ε : ℝ) : Prop :=
  ‖z.parameter - center.parameter‖ < ε ∧ |z.coupling - center.coupling| < ε ∧
    MonopoleCoulomb.InGraphSlice g center.coupling center.config z.coupling z.config ε

end Submission.Lib.MonopoleSliceCover
