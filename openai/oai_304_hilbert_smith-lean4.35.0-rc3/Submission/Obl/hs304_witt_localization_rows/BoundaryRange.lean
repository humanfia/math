import Submission.Obl.hs304_witt_localization_rows.BoundaryInterface
import Submission.Obl.hs304_witt_localization_rows.ConeRotation
import Submission.Obl.hs304_witt_localization_rows.PositiveCone
import Submission.Obl.hs304_contractible_open_witt_surjectivity.SymmetricFractions

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_witt_localization_rows.BoundaryRangeProof

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_witt_localization_rows
open Submission.Obl.hs304_witt_localization_rows.Interface

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {J : Type u₁} [Category.{v₁} J] [Preadditive J] [HasShift J ℤ]
  [HasZeroObject J] [∀ n : ℤ, (shiftFunctor J n).Additive]
  [Pretriangulated J] [HasBinaryBiproducts J]
  {K : Type u₂} [Category.{v₂} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [HasBinaryBiproducts K]
  {Q : Type u₃} [Category.{v₃} Q] [Preadditive Q] [HasShift Q ℤ]
  [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive]
  [Pretriangulated Q] [HasBinaryBiproducts Q]
  {DJ : Duality J} {DK : Duality K} {DQ : Duality Q}
  (hJ : DJ.IsExact) (hK : DK.IsExact)
  (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)

/-- A nonsingular localized symmetric morphism defines an actual quotient form. -/
def localizedPairing {V : K} (s : V ⟶ DK.obj V)
    (hs : s = (DK.eta V).hom ≫ DK.map s) (hsπ : IsIso (π.functor.map s)) : DQ.Form := by
  letI := hsπ
  exact {
    obj := π.functor.obj V
    pairing := asIso (π.functor.map s) ≪≫ π.compare V
    symmetric := by
      change π.functor.map s ≫ (π.compare V).hom =
        (DQ.eta (π.functor.obj V)).hom ≫ DQ.map (π.functor.map s ≫ (π.compare V).hom)
      rw [← Submission.Obl.hs304_contractible_open_witt_surjectivity.map_pairing_transpose]
      rw [← hs] }

/-- Every value witnessed by the positive-cone relation has an actual
neighboring representative with neutral ambient image. -/
theorem relation_actual_neutral [Linear ℚ K]
    {x : WittGroup DQ} {y : WittGroup (neighborDuality DJ hJ)}
    (h : BoundaryRelation hJ hK ι π x y) :
    ∃ A : (neighborDuality DJ hJ).Form, wittClass _ A = y ∧
      ((neighborFunctor hJ hK ι).mapForm A).IsNeutral := by
  obtain ⟨B, A, V, s, e, hB, hA, ⟨u, v, hs, hT, hSq⟩, hPair⟩ := h
  exact ⟨A, hA, neutral_of_positiveCone_square DK hK s hs
    ((neighborFunctor hJ hK ι).mapForm A) u v hT hSq⟩

/-- An actual ambient lagrangian rotates to a boundary presentation. This
retains the given subcategory form, rather than replacing its Witt class. -/
theorem relation_of_actual_neutral
    (hkill : ∀ Z : J, IsZero (π.functor.obj (ι.functor.obj Z)))
    (A : (neighborDuality DJ hJ).Form)
    (hA : ((neighborFunctor hJ hK ι).mapForm A).IsNeutral) :
    ∃ x : WittGroup DQ, BoundaryRelation hJ hK ι π x (wittClass _ A) := by
  obtain ⟨L⟩ := hA
  obtain ⟨V, s, u, v, hs, hT, hSq⟩ :=
    ConeRotation.exists_positiveCone_of_lagrangian DK hK
      ((neighborFunctor hJ hK ι).mapForm A) L
  letI := π.commShift
  have hsπ : IsIso (π.functor.map s) :=
    ((π.functor.mapTriangle.obj (Triangle.mk s u v)).isZero₃_iff_isIso₁
      (π.distinguished _ hT)).mp (hkill A.obj)
  let B := localizedPairing π s hs hsπ
  refine ⟨wittClass DQ B, B, A, V, s, Iso.refl _, rfl, rfl,
    ⟨u, v, hs, hT, hSq⟩, ?_⟩
  simp [B, localizedPairing]

/-- The graph characterization alone, together with the localization's
vanishing on the subcategory, gives the intrinsic actual-neutral range. -/
theorem boundary_range [Linear ℚ K]
    (hkill : ∀ Z : J, IsZero (π.functor.obj (ι.functor.obj Z)))
    (δ : WittGroup DQ →+ WittGroup (neighborDuality DJ hJ))
    (hδ : IsBoundary hJ hK ι π δ) :
    Submission.Lib.HS304PoleRowInputs.BoundaryRange hJ hK ι δ := by
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    exact relation_actual_neutral hJ hK ι π ((hδ x (δ x)).mpr rfl)
  · rintro ⟨A, rfl, hA⟩
    obtain ⟨x, hx⟩ := relation_of_actual_neutral hJ hK ι π hkill A hA
    exact ⟨x, (hδ x _).mp hx⟩

end

end Submission.Obl.hs304_witt_localization_rows.BoundaryRangeProof
