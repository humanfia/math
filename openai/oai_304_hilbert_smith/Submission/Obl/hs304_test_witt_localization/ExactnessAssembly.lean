-- Integrated from this obligation's session x0834, branch cc4c851.
import Submission.Obl.hs304_test_witt_localization.KernelAssembly
import Submission.Obl.hs304_open_support_localization_kernel
import Submission.Obl.hs304_open_support_witt_image

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_test_witt_localization.ExactnessAssembly

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_test_witt_localization.KernelAssembly

noncomputable section

local instance assemblyDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance assemblyTri (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X

/-- Exactness for the given actual geometry follows from the two remaining
native form operations, using the accepted support-image and kernel theorems. -/
theorem exact_of_neutral_lift_and_reduction {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i)
    {C : Type 1} [Category.{1} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasBinaryBiproducts C]
    (D : Duality C) (hD : D.IsExact) (F : ExactDualityFunctor (T.duality X) D)
    (hF : F.functor.IsLocalization (openSupport X U i).trW)
    (q : WittGroup (T.duality X) →+ WittGroup D)
    (hq : ∀ A : (T.duality X).Form,
      q (wittClass _ A) = wittClass D (F.toDualityFunctor.mapForm A))
    (hLift : ∀ N : D.Form, N.IsNeutral → ∃ M : (T.duality X).Form, M.IsNeutral ∧
      Nonempty ((F.toDualityFunctor.mapForm M).Isometry N))
    (hReduce : ∀ A : (T.duality X).Form, (F.toDualityFunctor.mapForm A).IsNeutral →
      ∃ K : (T.duality X).Form, IsZero (F.functor.obj K.obj) ∧
        wittClass (T.duality X) K = wittClass (T.duality X) A) :
    Function.Exact (T.wittPush U X i) q := by
  let P := AddSubgroup.closure {x : WittGroup (T.duality X) |
    ∃ A : (T.duality X).Form, openSupport X U i A.obj ∧ wittClass (T.duality X) A = x}
  have hImage : (T.wittPush U X i).range = P :=
    Submission.hs304_open_support_witt_image j T hT X U i hi
  have hKer : q.ker ≤ P := by
    apply le_trans (kernel_le_of_neutral_lift_and_reduction F hD q hq hLift hReduce)
    apply AddSubgroup.closure_mono
    rintro x ⟨A, hA, rfl⟩
    exact ⟨A, (Submission.hs304_open_support_localization_kernel X U i hi C F.functor
      F.additive hF A.obj).mp hA, rfl⟩
  have hP : P ≤ q.ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨A, hA, rfl⟩
    exact killed_class_maps_zero F.toDualityFunctor q hq A
      ((Submission.hs304_open_support_localization_kernel X U i hi C F.functor
        F.additive hF A.obj).mpr hA)
  intro x
  constructor
  · intro hx
    have hxP := hKer hx
    rw [← hImage] at hxP
    exact hxP
  · intro hx
    apply hP
    rw [← hImage]
    exact hx

end
end Submission.Obl.hs304_test_witt_localization.ExactnessAssembly
