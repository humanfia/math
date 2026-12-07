import Submission.Obl.hs304_witt_localization_rows.BoundaryInterface
import Submission.Obl.hs304_witt_localization_rows.ConeComparison
import Submission.Obl.hs304_contractible_open_witt_surjectivity.NeighborRepair

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_witt_localization_rows

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_witt_localization_rows.Interface

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {J : Type u₁} [Category.{v₁} J] [Preadditive J] [HasShift J ℤ]
  [HasZeroObject J] [∀ n : ℤ, (shiftFunctor J n).Additive]
  [Pretriangulated J] [HasBinaryBiproducts J]
  {K : Type u₂} [Category.{v₂} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [HasBinaryBiproducts K] [IsTriangulated K] [Linear ℚ K]
  {Q : Type u₃} [Category.{v₃} Q] [Preadditive Q] [HasShift Q ℤ]
  [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive]
  [Pretriangulated Q] [HasBinaryBiproducts Q]
  {DJ : Duality J} {DK : Duality K} {DQ : Duality Q}

/-- An actual neutral cone in the subcategory supplies an actual form lift,
by the accepted neighboring-lagrangian repair theorem. -/
theorem form_lift_of_neutral_positiveCone
    (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    (hkill : ∀ Z : J, IsZero (π.functor.obj (ι.functor.obj Z)))
    (B : DQ.Form) {V : K} (s : V ⟶ DK.obj V)
    (e : π.functor.obj V ≅ B.obj)
    (he : π.functor.map s ≫ (π.compare V).hom =
      e.hom ≫ B.pairing.hom ≫ DQ.map e.hom)
    (C : (neighborDuality DJ hJ).Form)
    (hC : C.IsNeutral) (hrep : ConeRepresentative hJ hK ι V s C) :
    ∃ A : DK.Form, Nonempty (B.Isometry (π.mapForm A)) := by
  obtain ⟨u, v, hs, hT, hSq⟩ := hrep
  letI := π.commShift
  obtain ⟨N, n, w, hT'⟩ := distinguished_cocone_triangle₁ s
  let S := symmetricConeForm DK hK s hs w (-n⟦(1 : ℤ)⟧')
    (rot_of_distTriang (Triangle.mk n s w) hT')
  obtain ⟨c⟩ := positiveCone_isometry DK hK s hs
    ((neighborFunctor hJ hK ι).mapForm C) S u v w (-n⟦(1 : ℤ)⟧') hT
    (rot_of_distTriang (Triangle.mk n s w) hT') hSq
    (symmetricConeForm_pairing_square DK hK s hs w (-n⟦(1 : ℤ)⟧')
      (rot_of_distTriang (Triangle.mk n s w) hT'))
  obtain ⟨L₀⟩ := hC
  let L₁ := nativeMapLagrangian (neighborFunctor hJ hK ι) C L₀
  let L := Submission.Lib.HS304SignatureAlgebra.lagrangianOfIsometry c L₁
  have hL : IsZero (π.functor.obj L.obj) := hkill L₀.obj
  have hsπ := Submission.Obl.hs304_contractible_open_witt_surjectivity.mapped_pairing_isIso
    π.toDualityFunctor s B e he
  have hN : IsZero (π.functor.obj N) :=
    (π.functor.mapTriangle.obj (Triangle.mk n s w)).isZero₁_of_isIso₂
      (π.distinguished _ hT') hsπ
  exact Submission.Obl.hs304_contractible_open_witt_surjectivity.form_lift_of_killed_neighbor_lagrangian
    hK π n s w hs hT' S.pairing S.symmetric
    (by simpa only [S, Preadditive.neg_comp] using
      (symmetricConeForm_pairing_square DK hK s hs w (-n⟦(1 : ℤ)⟧')
        (rot_of_distTriang (Triangle.mk n s w) hT')))
    L hN hL B e he

end

end Submission.Obl.hs304_witt_localization_rows
