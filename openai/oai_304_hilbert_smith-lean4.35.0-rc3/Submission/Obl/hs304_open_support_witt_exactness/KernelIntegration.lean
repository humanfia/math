import Submission.Obl.hs304_open_support_witt_exactness.NeutralLift
import Submission.Obl.hs304_open_support_witt_exactness.Residual.Reduction
import Submission.Obl.hs304_open_support_witt_exactness.StablePresentation.Presentation
import Submission.Obl.hs304_open_support_witt_exactness.KernelAssembly.StableNeutralGlue

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_support_witt_exactness

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] [Linear ℚ C]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasBinaryBiproducts B]
  (D : Duality C) (E : Duality B)

/-- Assemble stable neutrality, the actual neutral lift, and symmetric
surgery into the integral reverse kernel inclusion. -/
theorem localization_kernel_le_killed (hD : D.IsExact)
    (F : ExactDualityFunctor D E) (W : MorphismProperty C)
    [W.HasRightCalculusOfFractions] [F.functor.IsLocalization W]
    (q : WittGroup D →+ WittGroup E)
    (hq : ∀ A : D.Form, q (wittClass D A) =
      wittClass E (F.toDualityFunctor.mapForm A)) :
    q.ker ≤ AddSubgroup.closure
      {x : WittGroup D | ∃ A : D.Form,
        IsZero (F.functor.obj A.obj) ∧ wittClass D A = x} := by
  have hLift : ∀ N : E.Form, N.IsNeutral → ∃ M : D.Form,
      M.IsNeutral ∧ Nonempty ((F.toDualityFunctor.mapForm M).Isometry N) :=
    fun N hN => neutral_form_lift F hD W N hN
  apply KernelAssembly.kernel_le_of_stable_neutral_lifting F q hq
  · intro A hA
    obtain ⟨N, Z, hN, hZ, hsum⟩ :=
      StablePresentation.Stable.neutral_sum (StablePresentation.stable_of_witt_zero hA)
    exact ⟨N, Z, hN, hsum, hZ⟩
  · exact hLift
  · exact Residual.killed_representative_of_neutral_image F W hD hLift

end Submission.Obl.hs304_open_support_witt_exactness
