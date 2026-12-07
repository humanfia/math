-- Adapted from this LOT tree, o211, session x0753, commit 52e12159b92a, Submission/Obl/hs304_localization_witt_kernel_forms/StableNeutralGlue.lean.
-- Original attribution comments are retained below.
import Submission.Obl.hs304_open_support_witt_exactness.KernelAssembly.FormIsometries

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_support_witt_exactness.KernelAssembly

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

universe v u v' u'

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasShift A ℤ]
  [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated A] [HasBinaryBiproducts A]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasBinaryBiproducts B]
  {D : Duality A} {E : Duality B} (F : ExactDualityFunctor D E)

/-- Assembly through stable neutrality, actual neutral-form lifting, and
supported symmetric reduction. The three geometric/categorical inputs remain
explicit hypotheses of this helper. -/
theorem kernel_le_of_stable_neutral_lifting
    (q : WittGroup D →+ WittGroup E)
    (hclass : ∀ a : D.Form,
      q (wittClass D a) = wittClass E (F.toDualityFunctor.mapForm a))
    (hStable : ∀ a : E.Form, wittClass E a = 0 →
      ∃ n z : E.Form, n.IsNeutral ∧ a.IsOrthogonalSum n z ∧ z.IsNeutral)
    (hLift : ∀ n : E.Form, n.IsNeutral →
      ∃ m : D.Form, m.IsNeutral ∧ Nonempty ((F.toDualityFunctor.mapForm m).Isometry n))
    (hReduction : ∀ a : D.Form, (F.toDualityFunctor.mapForm a).IsNeutral →
      ∃ b : D.Form, IsZero (F.functor.obj b.obj) ∧ wittClass D b = wittClass D a) :
    q.ker ≤ AddSubgroup.closure
      {x : WittGroup D | ∃ b : D.Form,
        IsZero (F.functor.obj b.obj) ∧ wittClass D b = x} := by
  letI := F.additive
  apply (kernel_le_killedFormClasses_iff D F.functor q).mpr
  intro a ha
  have himage : wittClass E (F.toDualityFunctor.mapForm a) = 0 := (hclass a).symm.trans ha
  obtain ⟨n, z, hn, hz, hzNeutral⟩ := hStable _ himage
  obtain ⟨m, hm, ⟨em⟩⟩ := hLift n hn
  let s := sumForm D a m
  let e₁ := mapSumIsometry D F.toDualityFunctor F.additive a m
  let e₂ := sumIsometry E (isometryRefl E (F.toDualityFunctor.mapForm a)) em
  let e₃ := isometrySymm E (isometryOfOrthogonal E hz)
  let e := isometryTrans E (isometryTrans E e₁ e₂) e₃
  have hs : (F.toDualityFunctor.mapForm s).IsNeutral :=
    neutralOfIsometry E (isometrySymm E e) hzNeutral
  obtain ⟨b, hb, hbs⟩ := hReduction s hs
  refine ⟨b, hb, hbs.trans ?_⟩
  change wittClass D (sumForm D a m) = wittClass D a
  rw [sumForm_class, shared_class_neutral D hm, add_zero]

end Submission.Obl.hs304_open_support_witt_exactness.KernelAssembly
