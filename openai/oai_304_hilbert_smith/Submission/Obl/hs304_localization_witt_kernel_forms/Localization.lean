import Submission.Obl.hs304_localization_witt_kernel_forms.StableNeutralGlue
import Submission.Obl.hs304_localization_witt_kernel_forms.StableNeutral.Presentation
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.NeutralLift
import Submission.Obl.hs304_localization_witt_kernel_forms.Surgery.Reduction

set_option autoImplicit false

namespace Submission.Obl.hs304_localization_witt_kernel_forms

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

universe v u v' u'

/-- Restrict the scalar multiplication on morphisms along the rational embedding. -/
@[instance_reducible] noncomputable def rationalLinear
    (A : Type u) [Category.{v} A] [Preadditive A] [Linear ℝ A] :
    Linear ℚ A where
  homModule X Y := Module.compHom (X ⟶ Y) (algebraMap ℚ ℝ)
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z (r : ℝ) f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f (r : ℝ) g

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated A] [HasBinaryBiproducts A] [Linear ℚ A]
  [CategoryTheory.IsTriangulated A]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasBinaryBiproducts B]
  {D : Duality A} {E : Duality B}

/-- Integral Witt kernel exactness for an exact duality localization of a
rational triangulated category. All representatives are actual forms. -/
theorem kernel_le_of_exact_localization (hD : D.IsExact)
    (F : ExactDualityFunctor D E) (P : ObjectProperty A)
    [F.functor.IsLocalization P.trW]
    (q : WittGroup D →+ WittGroup E)
    (hclass : ∀ a : D.Form,
      q (wittClass D a) = wittClass E (F.toDualityFunctor.mapForm a)) :
    q.ker ≤ AddSubgroup.closure
      {x : WittGroup D | ∃ a : D.Form,
        IsZero (F.functor.obj a.obj) ∧ wittClass D a = x} := by
  letI := F.additive
  letI := F.commShift
  letI : F.functor.IsTriangulated := ⟨F.distinguished⟩
  letI := Submission.Lib.HS304WittKernel.kernel_isTriangulated F.functor
  letI := Submission.Lib.HS304WittKernel.isLocalization_kernel F.functor P
  have liftNeutral := NeutralLift.neutral_form_lift F hD F.functor.kernel.trW
  apply kernel_le_of_stable_neutral_lifting F q hclass
  · intro a ha
    obtain ⟨n, z, hn, hz, hsum⟩ :=
      StableNeutral.Stable.neutral_sum (StableNeutral.stable_of_witt_zero ha)
    exact ⟨n, z, hn, hsum, hz⟩
  · exact liftNeutral
  · exact Surgery.localization_reduction_of_neutral_lifting F hD
      F.functor.kernel.trW liftNeutral

end Submission.Obl.hs304_localization_witt_kernel_forms
