import Submission.Obl.hs304_local_point_normalization.PointAlgebra

/-! Reduction of point normalization to the actual Euclidean origin costalk. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance reductionDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance reductionSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance reductionAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) :=
  ambientLinear X

variable (j : ℕ) (l : ∀ X : TestSpace, LocalCategoryData X)
  [∀ X : TestSpace, (l X).objects.IsTriangulated] (m : LocalTheory j l)
  (x : TestCategory TestSpace.point.top)
  (ex : (testInclusion TestSpace.point.top).obj x ≅ realConstantComplex TestSpace.point.top)

/-- The categorical point-dual Hom bridge, for the actual supplied constant model. -/
def pointDualityHomBridge (r : ℤ) :
    (realConstantComplex TestSpace.point.top ⟶
      (((m.duality TestSpace.point).obj
        ((coreToLocal (l TestSpace.point)).obj x)).obj)⟦r⟧) ≃ₗ[ℝ]
      (originSkyscraper (2 * j + 3) ⟶
        (realConstantComplex (euclid (2 * j + 3)).top)⟦r⟧) :=
  (probeDualEquiv m ((coreToLocal (l TestSpace.point)).obj x) r).trans
    (Linear.homCongr ℝ
      ((derivedPush (TopCat.ofHom (origin (2 * j + 3)))).mapIso ex)
      (Iso.refl _))

include ex in
/-- All remaining input is the actual Euclidean-origin local cohomology. -/
theorem pointNormalization_of_originLocalCohomology
    (h : OriginLocalCohomology (2 * j + 3)) :
    Nonempty ((m.duality TestSpace.point).obj ((coreToLocal (l TestSpace.point)).obj x) ≅
      ((coreToLocal (l TestSpace.point)).obj x)⟦-(2 * (j : ℤ) + 3)⟧) := by
  classical
  let A := (coreToLocal (l TestSpace.point)).obj x
  let B := ((m.duality TestSpace.point).obj A).obj
  let d : ℤ := 2 * (j : ℤ) + 3
  have hd : ((2 * j + 3 : ℕ) : ℤ) = d := by simp [d]
  have hvan (r : ℤ) (hr : r ≠ d) :
      Subsingleton (realConstantComplex TestSpace.point.top ⟶ B⟦r⟧) := by
    letI := h.vanish r (by simpa only [hd] using hr)
    exact (pointDualityHomBridge j l m x ex r).toEquiv.subsingleton
  have hline : Nonempty ((realConstantComplex TestSpace.point.top ⟶ B⟦d⟧) ≃ₗ[ℝ] ℝ) := by
    let V := originSkyscraper (2 * j + 3) ⟶
      (realConstantComplex (euclid (2 * j + 3)).top)⟦d⟧
    have hv : Module.finrank ℝ V = 1 := by simpa [V, d] using h.line
    letI : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ hv
    exact ⟨(pointDualityHomBridge j l m x ex d).trans
      (LinearEquiv.ofFinrankEq V ℝ (by simpa using hv))⟩
  obtain ⟨e⟩ := pointGradedHomRecognition B d hvan hline
  let e' : B ≅ A.obj⟦-d⟧ := e ≪≫ (shiftFunctor (Ambient TestSpace.point.top) (-d)).mapIso ex.symm
  change Nonempty ((m.duality TestSpace.point).obj A ≅ A⟦-d⟧)
  exact ⟨(localInclusion (l TestSpace.point)).preimageIso
    (e' ≪≫ ((localInclusion (l TestSpace.point)).commShiftIso (-d)).symm.app A)⟩

end
end Submission.Obl.hs304_local_point_normalization
