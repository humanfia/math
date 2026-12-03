-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/NeutralReflection.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor
import Submission.Obl.hs304_compactification_image_descent.ExactComposition
import Submission.Obl.hs304_compact_form_lift.FormLift
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Lib.HS304WittBridge

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Obl.hs304_compactification_image_descent

noncomputable section

universe u v u' v'

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ m : ℤ, (shiftFunctor A m).Additive]
  [Pretriangulated A] [HasBinaryBiproducts A]
  {C : Type u'} [Category.{v'} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]
  {D : Duality A} {E : Duality C}

omit [HasBinaryBiproducts A] [HasBinaryBiproducts C] in
/-- A neutral form in a fully faithful exact image has a lagrangian in that
image whenever an exact projection makes the composite an equivalence.
No identification of that composite with the identity duality functor is used. -/
theorem exists_lagrangian_in_image (I : ExactDualityFunctor D E)
    (P : ExactDualityFunctor E D) [I.functor.Full] [I.functor.Faithful]
    [(I.functor ⋙ P.functor).Full] [(I.functor ⋙ P.functor).Faithful]
    [(I.functor ⋙ P.functor).EssSurj]
    (B : E.Form) (hB : I.functor.essImage B.obj) (hneutral : B.IsNeutral) :
    ∃ L : B.Lagrangian, I.functor.essImage L.obj := by
  obtain ⟨x, ⟨e⟩⟩ := hB
  obtain ⟨Q, ⟨f⟩⟩ := Submission.Obl.hs304_compact_form_lift.exists_form_lift
    I.toDualityFunctor B x e
  obtain ⟨L₀⟩ := hneutral
  let H := composeExact I P
  letI : H.functor.Full := inferInstanceAs (I.functor ⋙ P.functor).Full
  letI : H.functor.Faithful := inferInstanceAs (I.functor ⋙ P.functor).Faithful
  letI : H.functor.EssSurj := inferInstanceAs (I.functor ⋙ P.functor).EssSurj
  let L₁ := Form.Lagrangian.ofIsometry (nativeMapLagrangian P B L₀)
    (nativeMapIsometry P.toDualityFunctor f)
  let k : (H.toDualityFunctor.mapForm Q).Isometry
      (P.toDualityFunctor.mapForm (I.toDualityFunctor.mapForm Q)) := by
    let k' := sharedIsometry D
      ((parentFunctor I.toDualityFunctor).compositionFormIsometry
        (parentFunctor P.toDualityFunctor) (parentForm D Q))
    exact k'
  let L₂ : (H.toDualityFunctor.mapForm Q).Lagrangian := Form.Lagrangian.ofIsometry L₁ (Form.Isometry.symm k)
  let LQ := reflectLagrangian H L₂ (H.functor.objPreimage L₂.obj)
    (H.functor.objObjPreimageIso L₂.obj)
  let L : B.Lagrangian := Form.Lagrangian.ofIsometry (nativeMapLagrangian I Q LQ) (Form.Isometry.symm f)
  refine ⟨L, ?_⟩
  change I.functor.essImage (I.functor.obj LQ.obj)
  exact I.functor.obj_mem_essImage LQ.obj

end
end Submission.Obl.hs304_test_witt_localization.Surjectivity
