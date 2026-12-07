import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_open_support_localization_kernel.Support
import Submission.Obl.hs304_localization_sublagrangian_reduction.Reduction
import Submission.Obl.hs304_localization_sublagrangian_reduction.NeutralLift.NeutralLift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_localization_sublagrangian_reduction

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

/-- Specialize the generic surgery construction to the actual compact-source
sheaf category and its literal open-support denominators. -/
theorem geometric_reduction {j : ℕ} (T : Geometry j)
    (X U : TestSpace) (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    [(testObjects X.top).IsTriangulated]
    {B : Type 1} [Category.{1} B] [Preadditive B] [HasShift B ℤ]
    [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
    [Pretriangulated B] [HasBinaryBiproducts B]
    {E : Duality B} (F : ExactDualityFunctor (T.duality X) E)
    (hF : F.functor.IsLocalization (openSupport X U i).trW)
    (A : (T.duality X).Form) (hA : (F.toDualityFunctor.mapForm A).IsNeutral) :
    ∃ K : (T.duality X).Form, IsZero (F.functor.obj K.obj) ∧
      wittClass (T.duality X) K = wittClass (T.duality X) A := by
  letI := hF
  letI : Linear ℝ (TestCategory X.top) := testLinear X.top
  letI : Linear ℚ (TestCategory X.top) := Linear.ofRingMorphism
    ((Linear.toCatCenter ℝ (TestCategory X.top)).comp (algebraMap ℚ ℝ))
  letI := Submission.Obl.hs304_open_support_localization_kernel.openSupport_triangulated
    X U i hi
  exact localization_reduction_of_neutral_lifting F (T.exact X)
    (openSupport X U i).trW
    (NeutralLift.neutral_form_lift F (T.exact X) (openSupport X U i).trW) A hA

end Submission.Obl.hs304_localization_sublagrangian_reduction
