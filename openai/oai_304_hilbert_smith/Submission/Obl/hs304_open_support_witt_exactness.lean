import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_compact_source_germ_calculus
import Submission.Obl.hs304_open_support_witt_exactness.KernelIntegration
import Submission.Obl.hs304_open_support_localization_kernel
import Submission.Obl.hs304_open_support_witt_image
import Submission.Obl.hs304_open_support_witt_exactness.LocalizationKernel
set_option linter.unusedVariables false

/-!
# `Submission.hs304_open_support_witt_exactness`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_open_support_witt_exactness`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_open_support_witt_exactness/`
belong to this obligation.
-/

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_open_support_witt_exactness

theorem Submission.hs304_open_support_witt_exactness : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.GermLocalization T → ∀ (X U : Submission.Lib.HS304SheafWitt.TestSpace) (i : ContinuousMap U.top X.top), Topology.IsOpenEmbedding i → ∀ [hX : (Submission.Lib.HS304SheafWitt.testObjects X.top).IsTriangulated] (C : Type 1) [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts C] (D : Submission.Lib.HS304SheafWitt.Duality C), D.IsExact → ∀ (F : Submission.Lib.HS304SheafWitt.ExactDualityFunctor (T.duality X) D), F.functor.IsLocalization (Submission.Lib.HS304SphereWittInputs.openSupport X U i).trW → ∀ q : Submission.Lib.HS304SheafWitt.WittGroup (T.duality X) →+ Submission.Lib.HS304SheafWitt.WittGroup D, (∀ A : (T.duality X).Form, q (Submission.Lib.HS304SheafWitt.wittClass _ A) = Submission.Lib.HS304SheafWitt.wittClass D (F.toDualityFunctor.mapForm A)) → Function.Exact (T.wittPush U X i) q := by
  intro j T hg X U i hi hX C _ _ _ _ _ _ _ D _hD F hF q hq
  let := hF
  let : Linear ℝ (TestCategory X.top) := testLinear X.top
  let : Linear ℚ (TestCategory X.top) := Linear.ofRingMorphism
    ((Linear.toCatCenter ℝ (TestCategory X.top)).comp (algebraMap ℚ ℝ))
  let := Submission.Obl.hs304_open_support_localization_kernel.openSupport_triangulated
    X U i hi
  have hzero := Submission.hs304_open_support_localization_kernel
    X U i hi C F.functor F.additive hF
  have hlift := localization_kernel_le_killed (T.duality X) D (T.exact X) F
    (openSupport X U i).trW q hq
  have hpush := Submission.hs304_open_support_witt_image j T hg X U i hi
  apply AddMonoidHom.exact_iff.mpr
  rw [hpush]
  apply le_antisymm
  · exact hlift.trans (AddSubgroup.closure_mono (by
      rintro x ⟨A, hA, rfl⟩
      exact ⟨A, (hzero A.obj).mp hA, rfl⟩))
  · exact supportedClasses_le_kernel (T.duality X) D (openSupport X U i) F
      (Localization.inverts F.functor _) q hq
