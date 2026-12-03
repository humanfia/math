import Submission.Obl.hs304_regular_ball_global_form_normalization.FiniteSignedForms
import Submission.Obl.hs304_regular_ball_global_form_normalization.ThreePartNormalForm

/-! Finite actual local forms are realized by actual global model expressions. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304FiniteConstantForms
open Submission.Obl.hs304_shift_dense_double_relation_reflection

open scoped ZeroObject

noncomputable section

universe u v

local instance finiteGlobalDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance finiteGlobalLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))))
    {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [HasBinaryBiproducts C] {D : Duality C}

/-- The finite middle normal form is realized globally using just the
specified global line, its opposite, sums, and a zero hyperbolic base. -/
theorem finite_constant_global_model
    [(M.finiteConstants U).Full] [(M.finiteConstants U).Faithful]
    (G : DualityFunctor D (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)))
    [G.functor.Additive] (O : D.Form)
    (eO : (M.finiteConstants U).obj realLine ≅ (G.mapForm O).obj)
    (A : (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form)
    (V : FGModuleCat.{0} ℝ) (eA : (M.finiteConstants U).obj V ≅ A.obj) :
    ∃ B : Model C, Nonempty (A.Isometry (G.mapForm (B.form D O))) := by
  let Z := G.functor.obj (0 : C)
  have hZ : IsZero Z := G.functor.map_isZero (isZero_zero C)
  obtain ⟨s, ⟨e₁⟩⟩ := form_on_finite_constant_isometry_signed_model M U A V eA Z hZ
  obtain ⟨t, ⟨e₂⟩⟩ := positiveLine_isometry_signed_line M U (G.mapForm O) eO
  let B : Model C :=
    (signedSumModel (0 : C) (Module.finrank ℝ V) s).substituteLine (signedLineModel t)
  refine ⟨B, ⟨Form.Isometry.trans ?_
    (Form.Isometry.symm (Model.mapFormIsometry G O B))⟩⟩
  have h := Form.Isometry.trans e₁
    (Model.substituteLineIsometry (G.mapForm O) (localPositiveLine M U).toForm
      (signedLineModel t) e₂ (signedSumModel Z (Module.finrank ℝ V) s))
  simpa only [B, Model.map_substituteLine, signedSumModel_map, signedLineModel_map] using h

/-- A global negative-degree object, its isotropic positive partner, and a
finite middle object give an actual global model once the four graded
pairing blocks vanish. -/
theorem three_part_global_model
    [(M.finiteConstants U).Full] [(M.finiteConstants U).Faithful]
    (G : DualityFunctor D (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)))
    [G.functor.Additive] (O : D.Form)
    (eO : (M.finiteConstants U).obj realLine ≅ (G.mapForm O).obj)
    (A : (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).Form)
    (X : C) (Y : LocalCategory (L (TestSpace.euclideanOpen (2 * j + 3) U)))
    (V : FGModuleCat.{0} ℝ)
    (e : (G.functor.obj X ⊞ Y) ⊞ (M.finiteConstants U).obj V ≅ A.obj)
    (hNZ : biprod.inl ≫ (Form.transport A e).pairing.hom ≫
      (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map biprod.inr = 0)
    (hZN : biprod.inr ≫ (Form.transport A e).pairing.hom ≫
      (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map biprod.inl = 0)
    (hXX : (biprod.inl ≫ biprod.inl : G.functor.obj X ⟶ _) ≫
      (Form.transport A e).pairing.hom ≫
      (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
        (biprod.inl ≫ biprod.inl) = 0)
    (hYY : (biprod.inr ≫ biprod.inl : Y ⟶ _) ≫
      (Form.transport A e).pairing.hom ≫
      (M.duality (TestSpace.euclideanOpen (2 * j + 3) U)).map
        (biprod.inr ≫ biprod.inl) = 0) :
    ∃ B : Model C, Nonempty (A.Isometry (G.mapForm (B.form D O))) := by
  obtain ⟨A₀, hA₀, ⟨h₀⟩⟩ := exists_hyperbolic_middle A e hNZ hZN hXX hYY
  obtain ⟨B, ⟨hB⟩⟩ := finite_constant_global_model M U G O eO A₀ V (eqToIso hA₀.symm)
  refine ⟨.sum (.hyperbolic X) B, ⟨Form.Isometry.trans h₀ ?_⟩⟩
  exact Form.Isometry.trans
    (Form.Isometry.sum (Form.Isometry.symm (mapHypIsometry G X)) hB)
    (Form.Isometry.symm (mapOrthSumIsometry G (Form.hyperbolic D X) (B.form D O)))

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
