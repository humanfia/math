-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/External/CanonicalTopology/LinearAlgebra/Orientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Mathlib.LinearAlgebra.Orientation

set_option maxSynthPendingDepth 3


namespace DifferentialGeometry

theorem orientation_map_trans
    {R : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {E F G : Type*} [AddCommMonoid E] [Module R E]
    [AddCommMonoid F] [Module R F] [AddCommMonoid G] [Module R G]
    {ι : Type*} (A : E ≃ₗ[R] F) (B : F ≃ₗ[R] G) (o : Orientation R E ι) :
    Orientation.map ι (A.trans B) o = Orientation.map ι B (Orientation.map ι A o) := by
  induction o using Module.Ray.ind with
  | h f hf => rfl

end DifferentialGeometry
