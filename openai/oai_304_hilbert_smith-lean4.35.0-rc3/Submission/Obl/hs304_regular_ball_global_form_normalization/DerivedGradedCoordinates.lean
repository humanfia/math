import Submission.Obl.hs304_regular_ball_global_form_normalization.GradedBiproducts
import Submission.Obl.hs304_regular_ball_global_form_normalization.DerivedSplitting
import Submission.Obl.hs304_regular_ball_global_form_normalization.GlobalRealization
import Submission.Obl.hs304_regular_ball_middle_duality.Pure

/-! Finite graded coordinates of the actual local category, and their global realization. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u v

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

local instance coordinatesCochainBiproducts : HasFiniteBiproducts (CochainComplex C ℤ) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The actual bounded-below derived formal complex is the finite biproduct
of its actual single-degree objects. -/
def plusGradedBiproductIso (K : CochainComplex.Plus C) (V : ℤ → C)
    (e : K.obj ≅ gradedComplex V) (S : Finset ℤ)
    (hV : ∀ r, r ∉ S → IsZero (V r)) :
    (⨁ (fun r : S => (DerivedCategory.Plus.singleFunctor C r).obj (V r))) ≅
      DerivedCategory.Plus.Q.obj K := by
  let G : DerivedCategory.Plus C ⥤ DerivedCategory C := DerivedCategory.Plus.ι
  let W (r : S) := (HomologicalComplex.single C (ComplexShape.up ℤ) r).obj (V r)
  exact G.preimageIso
    (G.mapBiproduct (fun r : S => (DerivedCategory.Plus.singleFunctor C r).obj (V r)) ≪≫
      biproduct.mapIso (fun r : S =>
        (DerivedCategory.Plus.singleFunctorιIso C r).app (V r) ≪≫
          (DerivedCategory.singleFunctorIsoCompQ C r).app (V r)) ≪≫
      (DerivedCategory.Q.mapBiproduct W).symm ≪≫
      DerivedCategory.Q.mapIso (gradedBiproductIso V S hV ≪≫ e.symm) ≪≫
      ((DerivedCategory.Plus.QCompιIso C).app K).symm)

end General

local instance coordinatesDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance coordinatesLocalTri {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- An empty coordinate family gives the zero constant sheaf. -/
theorem constantCoefficient_isZero (X : TopCat.{0}) (I : Type) [IsEmpty I] :
    IsZero ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ (I → ℝ))) := by
  have hzero : IsZero (ModuleCat.of ℝ (I → ℝ)) := ModuleCat.isZero_of_subsingleton _
  let P := constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
  have : P.IsLeftAdjoint :=
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ) isTerminalTop).isLeftAdjoint
  exact P.map_isZero hzero

/-- The finite coefficient object of the chosen coordinate family. -/
def gradedCoefficient (I : ℤ → Type) [∀ r, Fintype (I r)] (r : ℤ) :
    FGModuleCat.{0} ℝ := FGModuleCat.of ℝ (I r → ℝ)

/-- The actual finite biproduct of shifted finite constants in the supplied
local category. The cohomological degree is the negative of the shift. -/
def localGradedObject {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (I : ℤ → Type) [∀ r, Fintype (I r)] (S : Finset ℤ) :
    LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)) :=
  ⨁ (fun r : S => ((M.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧)

/-- The local graded object has precisely the formal derived complex as its
actual underlying object, with no formality hypothesis required. -/
def localGradedUnderlyingIso {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (I : ℤ → Type) [∀ r, Fintype (I r)] (S : Finset ℤ)
    (hIS : ∀ r, r ∉ S → IsEmpty (I r)) :
    (localGradedObject M U I S).obj ≅
      DerivedCategory.Plus.Q.obj
        (constantGradedPlus (TestSpace.euclideanOpen (2 * j + 3) U).top I S hIS) := by
  let X := TestSpace.euclideanOpen (2 * j + 3) U
  let V (r : ℤ) := (constantGradedComplex X.top I).X r
  have hV (r : ℤ) (hr : r ∉ S) : IsZero (V r) := by
    letI := hIS r hr
    exact constantCoefficient_isZero X.top (I r)
  exact (localInclusion (L X)).mapBiproduct
      (fun r : S => ((M.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧) ≪≫
    biproduct.mapIso (fun r : S => by
      let ec : ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj (gradedCoefficient I r)) ≅
          ModuleCat.of ℝ (I r → ℝ) := Iso.refl _
      let e : (((M.finiteConstants U).obj (gradedCoefficient I r))⟦-(r : ℤ)⟧).obj ≅
          (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (r : ℤ)).obj
            ((constantSheaf (Opens.grothendieckTopology X.top) (ModuleCat.{0} ℝ)).obj
              ((forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj (gradedCoefficient I r))) := by
        simpa only [neg_neg] using
          Submission.Obl.hs304_regular_ball_middle_duality.finiteConstantShiftIso M U
            (gradedCoefficient I r) (-(r : ℤ))
      exact e ≪≫ (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) (r : ℤ)).mapIso
        ((constantSheaf (Opens.grothendieckTopology X.top) (ModuleCat.{0} ℝ)).mapIso ec)) ≪≫
    plusGradedBiproductIso _ V (Iso.refl _) S hV

/-- A formal ambient presentation lifts to an actual isomorphism inside the
supplied local category. -/
def localGradedIso {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    (I : ℤ → Type) [∀ r, Fintype (I r)] (S : Finset ℤ)
    (hIS : ∀ r, r ∉ S → IsEmpty (I r))
    (A : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)))
    (e : DerivedCategory.Plus.Q.obj
      (constantGradedPlus (TestSpace.euclideanOpen (2 * j + 3) U).top I S hIS) ≅ A.obj) :
    localGradedObject M U I S ≅ A :=
  (localInclusion _).preimageIso (localGradedUnderlyingIso M U I S hIS ≪≫ e)

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
