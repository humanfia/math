import Submission.Obl.hs304_open_support_witt_exactness.WittPresentation
import Submission.Lib.HS304CategoricalForms.NeutralForms
import Submission.Lib.HS304CategoricalForms.SymmetricTriangle

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_support_witt_exactness

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  (D : Duality C)

/-- The fixed duality, viewed through the general categorical forms API. -/
abbrev categoricalDuality : Submission.Lib.HS304CategoricalForms.Duality C :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentDuality D

local instance formsBridgeLocalInstance1 : (categoricalDuality D).functor.Additive := D.additive
local instance formsBridgeLocalInstance2 : (categoricalDuality D).functor.CommShift ℤ := D.commShift

/-- Only the record packaging changes; objects and pairings are retained. -/
abbrev categoricalForm (A : D.Form) : (categoricalDuality D).Form :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentForm D A

abbrev sheafForm (A : (categoricalDuality D).Form) : D.Form :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedForm D A

theorem sheaf_categorical_form (A : D.Form) : sheafForm D (categoricalForm D A) = A := rfl

theorem categorical_sheaf_form (A : (categoricalDuality D).Form) :
    categoricalForm D (sheafForm D A) = A := rfl

abbrev categoricalIsometry {A B : D.Form} (e : A.Isometry B) :
    (categoricalForm D A).Isometry (categoricalForm D B) :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentIsometry D e

abbrev sheafIsometry {A B : (categoricalDuality D).Form} (e : A.Isometry B) :
    (sheafForm D A).Isometry (sheafForm D B) :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedIsometry D e

abbrev negativeForm (A : D.Form) : D.Form :=
  Submission.Lib.HS304WittKernel.negativeForm D A

theorem negativeForm_opposite (A : D.Form) : A.IsOpposite (negativeForm D A) :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedForm_isOpposite D (categoricalForm D A)

variable [HasBinaryBiproducts C]

noncomputable abbrev sumForm (A B : D.Form) : D.Form :=
  Submission.Lib.HS304WittKernel.sumForm D A B

theorem sumForm_orthogonal (A B : D.Form) : A.IsOrthogonalSum B (sumForm D A B) :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedForm_isOrthogonal D
    (categoricalForm D A) (categoricalForm D B)

noncomputable def categoricalSumIsometry {A B E : D.Form}
    (hE : A.IsOrthogonalSum B E) :
    (categoricalForm D E).Isometry
      ((categoricalForm D A).orthogonalSum (categoricalForm D B)) := by
  exact ⟨hE.choose, hE.choose_spec⟩

noncomputable def categoricalOppositeIsometry {A B : D.Form}
    (hB : A.IsOpposite B) :
    (categoricalForm D A).Isometry (categoricalForm D B).neg := by
  let e := hB.choose
  have he := hB.choose_spec
  refine ⟨e, ?_⟩
  change e.hom ≫ (-B.pairing.hom) ≫ D.map e.hom = A.pairing.hom
  simpa only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg] using congrArg Neg.neg he

section Triangulated

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

theorem categoricalExact (hD : D.IsExact) : (categoricalDuality D).Exact :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentDuality_exact D hD

abbrev categoricalLagrangian {A : D.Form} (L : A.Lagrangian) :
    (categoricalForm D A).Lagrangian :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.parentLagrangian D L

abbrev sheafLagrangian {A : (categoricalDuality D).Form} (L : A.Lagrangian) :
    (sheafForm D A).Lagrangian :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.sharedLagrangian D L

theorem categorical_neutral_iff (A : D.Form) :
    (categoricalForm D A).IsNeutral ↔ A.IsNeutral :=
  ⟨fun ⟨L⟩ => ⟨sheafLagrangian D L⟩, fun ⟨L⟩ => ⟨categoricalLagrangian D L⟩⟩

theorem sheaf_neutral_iff (A : (categoricalDuality D).Form) :
    (sheafForm D A).IsNeutral ↔ A.IsNeutral :=
  (categorical_neutral_iff D (sheafForm D A)).symm

theorem class_negative (A : D.Form) :
    wittClass D (negativeForm D A) = -wittClass D A :=
  class_opposite D (negativeForm_opposite D A)

theorem class_sum (A B : D.Form) :
    wittClass D (sumForm D A B) = wittClass D A + wittClass D B :=
  class_orthogonal D (sumForm_orthogonal D A B)

/-- A form on a zero object has the zero lagrangian. -/
theorem neutral_of_isZero (A : D.Form) (hA : IsZero A.obj) : A.IsNeutral := by
  letI := D.additive
  have hD0 : IsZero (D.obj (0 : C)) :=
    Functor.map_isZero D.functor (isZero_zero C).op
  refine ⟨{
    obj := 0
    inclusion := 0
    connecting := 0
    distinguished := ?_
    selfdual := ?_ }⟩
  · apply (Triangle.distinguished_iff_of_isZero₃ _ hD0).mpr
    exact (isZero_zero C).isIso hA _
  · have hz : (D.dualTriangle (A.lagrangianTriangle 0 0 0)).mor₃ = 0 := by
      exact (categoricalDuality D).dualTriangle_mor₃_zero
        ((categoricalForm D A).lagrangianTriangle 0 0 0) rfl
    exact zero_comp.trans hz.symm

theorem class_of_isZero (A : D.Form) (hA : IsZero A.obj) : wittClass D A = 0 :=
  class_neutral D A (neutral_of_isZero D A hA)

/-- Every class of the fixed presentation has a single actual form representative. -/
theorem exists_form (x : WittGroup D) : ∃ A : D.Form, wittClass D A = x :=
  Submission.Lib.HS304WittKernel.wittClass_surjective D x

theorem sum_negative_neutral (A : D.Form) :
    (sumForm D A (negativeForm D A)).IsNeutral := by
  apply (sheaf_neutral_iff D _).mpr
  exact (categoricalForm D A).orthogonal_negative_neutral

/-- Use the accepted integral bridge between the two presentations. -/
noncomputable def toCategoricalWitt (hD : D.IsExact) :
    WittGroup D →+ Submission.Lib.HS304CategoricalForms.WittGroup (categoricalDuality D) :=
  letI := categoricalExact D hD
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.toParent D

theorem toCategoricalWitt_class (hD : D.IsExact) (A : D.Form) :
    toCategoricalWitt D hD (wittClass D A) =
      Submission.Lib.HS304CategoricalForms.wittClass _ (categoricalForm D A) :=
  letI := categoricalExact D hD
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.toParent_wittClass D A

noncomputable def fromCategoricalWitt :
    Submission.Lib.HS304CategoricalForms.WittGroup (categoricalDuality D) →+ WittGroup D :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.toShared D

theorem fromCategoricalWitt_class (A : (categoricalDuality D).Form) :
    fromCategoricalWitt D (Submission.Lib.HS304CategoricalForms.wittClass _ A) =
      wittClass D (sheafForm D A) :=
  Submission.Lib.HS304WittBridge.Witt.SharedBridge.toShared_wittClass D A

noncomputable def categoricalWittEquiv (hD : D.IsExact) :
    WittGroup D ≃+ Submission.Lib.HS304CategoricalForms.WittGroup (categoricalDuality D) :=
  (Submission.Lib.HS304WittBridge.Witt.SharedBridge.wittEquiv D hD).symm

end Triangulated

end Submission.Obl.hs304_open_support_witt_exactness
