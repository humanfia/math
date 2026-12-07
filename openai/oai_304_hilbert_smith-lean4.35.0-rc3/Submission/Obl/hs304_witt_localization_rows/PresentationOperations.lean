import Submission.Obl.hs304_witt_localization_rows.BoundaryDescent
import Submission.Obl.hs304_witt_localization_rows.PairingSums
import Submission.Obl.hs304_witt_localization_rows.ConeSumLifts

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_witt_localization_rows.BoundaryDescent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_witt_localization_rows
open Submission.Obl.hs304_witt_localization_rows.Interface
open Submission.Obl.hs304_shift_dense_double_relation_reflection

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {J : Type u₁} [Category.{v₁} J] [Preadditive J] [HasShift J ℤ]
  [HasZeroObject J] [∀ n : ℤ, (shiftFunctor J n).Additive]
  [Pretriangulated J] [HasBinaryBiproducts J]
  {K : Type u₂} [Category.{v₂} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [HasBinaryBiproducts K] [Linear ℚ K]
  {Q : Type u₃} [Category.{v₃} Q] [Preadditive Q] [HasShift Q ℤ]
  [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive]
  [Pretriangulated Q] [HasBinaryBiproducts Q]
  {DJ : Duality J} {DK : Duality K} {DQ : Duality Q}
  (hJ : DJ.IsExact) (hK : DK.IsExact)
  (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)

local instance : π.functor.Additive := π.additive

/-- The sum presentation retains the actual biproduct comparison of the localization. -/
def PairingPresentation.sum {A B : DQ.Form}
    (S : PairingPresentation π A) (T : PairingPresentation π B) :
    PairingPresentation π (Form.orthSum A B) where
  obj := S.obj ⊞ T.obj
  morphism := blockPairing S.morphism T.morphism
  symmetric := blockPairing_symmetric _ _ S.symmetric T.symmetric
  iso := mapBiprodIso π.toDualityFunctor S.obj T.obj ≪≫ biprod.mapIso S.iso T.iso
  preserves := by
    rw [map_blockPairing π.toDualityFunctor, S.preserves, T.preserves, blockPairing_pullback]
    simp only [Iso.trans_hom, biprod.mapIso_hom, Form.orthSum_pairing,
      Duality.map_comp, Category.assoc]

/-- Negation changes both the singular source pairing and the actual target pairing. -/
def PairingPresentation.neg {B : DQ.Form} (S : PairingPresentation π B) :
    PairingPresentation π (Form.neg B) where
  obj := S.obj
  morphism := -S.morphism
  symmetric := by rw [Dual.map_neg', Preadditive.comp_neg, ← S.symmetric]
  iso := S.iso
  preserves := by
    change π.functor.map (-S.morphism) ≫ (π.compare S.obj).hom =
      S.iso.hom ≫ (-B.pairing.hom) ≫ DQ.map S.iso.hom
    rw [π.functor.map_neg, Preadditive.neg_comp, S.preserves]
    simp only [Preadditive.comp_neg, Preadditive.neg_comp]

/-- Cone representatives add in the actual subcategory model. -/
theorem coneRepresentative_sum {V W : K}
    (s : V ⟶ DK.obj V) (t : W ⟶ DK.obj W)
    (A B : (neighborDuality DJ hJ).Form)
    (hA : ConeRepresentative hJ hK ι V s A)
    (hB : ConeRepresentative hJ hK ι W t B) :
    ConeRepresentative hJ hK ι (V ⊞ W) (blockPairing s t) (Form.orthSum A B) := by
  obtain ⟨u, v, hs, hT, hC⟩ := hA
  obtain ⟨u', v', ht, hS, hC'⟩ := hB
  obtain ⟨u'', v'', hU, hC''⟩ :=
    positiveCone_sum_lift hJ hK ι s t A B u v u' v' hT hS hC hC'
  exact ⟨u'', v'', blockPairing_symmetric s t hs ht, hU, hC''⟩

/-- Cone representatives negate in the actual subcategory model. -/
theorem coneRepresentative_neg {V : K} (s : V ⟶ DK.obj V)
    (A : (neighborDuality DJ hJ).Form) (hA : ConeRepresentative hJ hK ι V s A) :
    ConeRepresentative hJ hK ι V (-s) (Form.neg A) := by
  obtain ⟨u, v, hs, hT, hC⟩ := hA
  obtain ⟨u', v', hT', hC'⟩ := positiveCone_negative_lift hJ hK ι s A u v hT hC
  refine ⟨u', v', ?_, hT', hC'⟩
  rw [Dual.map_neg', Preadditive.comp_neg, ← hs]

variable [ι.functor.Full] [ι.functor.Faithful]
  (hker : π.functor.kernel ≤ ι.functor.essImage)
  (W : MorphismProperty K) [W.HasRightCalculusOfFractions] [π.functor.IsLocalization W]
  (hInv : ConePullbackInvariant hJ hK ι π)

include hInv in
/-- The cone value preserves canonical orthogonal sums. -/
theorem formValue_sum (A B : DQ.Form) :
    formValue hJ hK ι π hker W (Form.orthSum A B) =
      formValue hJ hK ι π hker W A + formValue hJ hK ι π hker W B := by
  let S := chosenDatum hJ hK ι π hker W A
  let T := chosenDatum hJ hK ι π hker W B
  calc
    _ = wittClass _ (Form.orthSum S.cone T.cone) :=
      formValue_compute hJ hK ι π hker W hInv _
        (PairingPresentation.sum π S.presentation T.presentation) _
        (coneRepresentative_sum hJ hK ι _ _ _ _ S.represents T.represents)
    _ = wittClass _ S.cone + wittClass _ T.cone := wittClass_orthSum _ _
    _ = _ := rfl

include hInv in
/-- The cone value preserves sign reversal. -/
theorem formValue_neg (A : DQ.Form) :
    formValue hJ hK ι π hker W (Form.neg A) = -formValue hJ hK ι π hker W A := by
  let S := chosenDatum hJ hK ι π hker W A
  calc
    _ = wittClass _ (Form.neg S.cone) :=
      formValue_compute hJ hK ι π hker W hInv _
        (PairingPresentation.neg π S.presentation) _
        (coneRepresentative_neg hJ hK ι _ _ S.represents)
    _ = -wittClass _ S.cone := wittClass_neg _
    _ = _ := rfl

include hInv in
/-- The cone value respects the arbitrary orthogonal-sum relation. -/
theorem formValue_isOrthogonalSum (A B E : DQ.Form) (h : A.IsOrthogonalSum B E) :
    formValue hJ hK ι π hker W E =
      formValue hJ hK ι π hker W A + formValue hJ hK ι π hker W B := by
  obtain ⟨e, he⟩ := h
  exact (formValue_isometry hJ hK ι π hker W hInv E (Form.orthSum A B)
    (Form.isometryOfIsOrthogonalSum e he)).trans
      (formValue_sum hJ hK ι π hker W hInv A B)

include hInv in
/-- Opposite quotient forms have opposite cone values. -/
theorem formValue_isOpposite (A B : DQ.Form) (h : A.IsOpposite B) :
    formValue hJ hK ι π hker W A + formValue hJ hK ι π hker W B = 0 := by
  obtain ⟨e, he⟩ := h
  have hi := formValue_isometry hJ hK ι π hker W hInv (Form.neg A) B
    (Form.isometryNegOfIsOpposite e he)
  rw [← hi, formValue_neg hJ hK ι π hker W hInv]
  exact add_neg_cancel _

end

end Submission.Obl.hs304_witt_localization_rows.BoundaryDescent
