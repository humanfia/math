import Submission.Lib.HS304TranslatedDuality
import Submission.Lib.HS304WittKernel
import Submission.Obl.hs304_shift_dense_double_relation_reflection.PreimageClass
import Submission.Obl.hs304_contractible_open_witt_surjectivity.SymmetricFractions

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_witt_localization_rows

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_shift_dense_double_relation_reflection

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

/-- A localized symmetric morphism has an actual neighboring cone form in
any fully faithful model of the localization kernel. Its cone square uses
the positive convention of `HS304TranslatedDuality`. -/
theorem exists_positiveCone_lift (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    [ι.functor.Full] [ι.functor.Faithful]
    (hker : π.functor.kernel ≤ ι.functor.essImage)
    {V : K} (s : V ⟶ DK.obj V) (hs : s = (DK.eta V).hom ≫ DK.map s)
    (hsπ : IsIso (π.functor.map s)) :
    ∃ (A : (neighborDuality DJ hJ).Form)
      (u : DK.obj V ⟶ ι.functor.obj A.obj)
      (v : ι.functor.obj A.obj ⟶ V⟦(1 : ℤ)⟧),
      Triangle.mk s u v ∈ distTriang K ∧
      ((neighborFunctor hJ hK ι).mapForm A).pairing.hom ≫
        (neighborDuality DK hK).map u = v ≫ ((DK.eta V).hom)⟦(1 : ℤ)⟧' := by
  letI := π.commShift
  obtain ⟨Z, u, v, hT⟩ := distinguished_cocone_triangle s
  have hZ : π.functor.kernel Z :=
    (π.functor.mapTriangle.obj (Triangle.mk s u v)).isZero₃_of_isIso₁
      (π.distinguished _ hT) hsπ
  let F := neighborFunctor hJ hK ι
  letI : F.functor.Full := inferInstanceAs ι.functor.Full
  letI : F.functor.Faithful := inferInstanceAs ι.functor.Faithful
  let S := symmetricConeForm DK hK s hs u v hT
  have hS : F.functor.essImage S.obj := hker Z hZ
  let us : DK.obj V ⟶ S.obj := u
  let vs : S.obj ⟶ V⟦(1 : ℤ)⟧ := v
  have hTS : Triangle.mk s us vs ∈ distTriang K := hT
  have hSq : S.pairing.hom ≫ (neighborDuality DK hK).map us =
      vs ≫ ((DK.eta V).hom)⟦(1 : ℤ)⟧' :=
    symmetricConeForm_pairing_square DK hK s hs u v hT
  let A := preimageForm F.toDualityFunctor S hS
  let e : (F.mapForm A).Isometry S := preimageFormIsometry F.toDualityFunctor S hS
  refine ⟨A, us ≫ e.iso.inv, e.iso.hom ≫ vs, ?_, ?_⟩
  · refine isomorphic_distinguished _ hTS _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.iso ?_ ?_ ?_)
    · simp
    · simp [Category.assoc]
    · simp
  · change (F.mapForm A).pairing.hom ≫
      (neighborDuality DK hK).map (us ≫ e.iso.inv) = _
    rw [← e.preserves, Duality.map_comp]
    simp only [Category.assoc, ← Duality.map_comp, e.iso.inv_hom_id, Duality.map_id,
      Category.comp_id]
    rw [hSq]

/-- Every quotient form has a symmetric presentation with an actual positive
neighboring cone in the specified fully faithful kernel model. -/
theorem exists_positiveCone_presentation (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    [ι.functor.Full] [ι.functor.Faithful]
    (hker : π.functor.kernel ≤ ι.functor.essImage)
    (W : MorphismProperty K) [W.HasRightCalculusOfFractions]
    [π.functor.IsLocalization W] (B : DQ.Form) :
    ∃ (V : K) (s : V ⟶ DK.obj V) (A : (neighborDuality DJ hJ).Form)
      (e : π.functor.obj V ≅ B.obj)
      (u : DK.obj V ⟶ ι.functor.obj A.obj)
      (v : ι.functor.obj A.obj ⟶ V⟦(1 : ℤ)⟧),
      s = (DK.eta V).hom ≫ DK.map s ∧
      Triangle.mk s u v ∈ distTriang K ∧
      ((neighborFunctor hJ hK ι).mapForm A).pairing.hom ≫
        (neighborDuality DK hK).map u = v ≫ ((DK.eta V).hom)⟦(1 : ℤ)⟧' ∧
      π.functor.map s ≫ (π.compare V).hom = e.hom ≫ B.pairing.hom ≫ DQ.map e.hom := by
  obtain ⟨V, s, hs, e, he⟩ :=
    Submission.Obl.hs304_contractible_open_witt_surjectivity.exists_symmetric_pairing
      π.toDualityFunctor W B
  have hsπ := Submission.Obl.hs304_contractible_open_witt_surjectivity.mapped_pairing_isIso
    π.toDualityFunctor s B e he
  obtain ⟨A, u, v, hT, hA⟩ := exists_positiveCone_lift hJ hK ι π hker s hs hsπ
  exact ⟨V, s, A, e, u, v, hs, hT, hA, he⟩

end Submission.Obl.hs304_witt_localization_rows
