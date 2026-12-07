/-
Adapted from session x0733 of this LOT tree, obligation o204, commit 1692c15,
Submission/Obl/hs304_local_ball_dual_interior_constant/DiagonalCokernel.lean.
All accepted PointWitt, o172, o203 and library APIs remain imports. The
shared CylinderHemisphere import preserves the original LeanPool attribution.
-/
import Submission.Lib.HS304CategoricalForms.NeutralForms
import Mathlib.CategoryTheory.Abelian.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation

open CategoryTheory CategoryTheory.Limits

noncomputable section

/-- Quotienting two copies by the diagonal leaves one copy. -/
def diagonalCokernelIso {C : Type*} [Category* C] [Abelian C] (A : C) :
    cokernel (biprod.lift (𝟙 A) (𝟙 A)) ≅ A := by
  let e := Submission.Lib.HS304CategoricalForms.diagonalCoordinates A
  have he : biprod.lift (𝟙 A) (𝟙 A) = (biprod.inl : A ⟶ A ⊞ A) ≫ e.hom := by
    ext <;> simp [e, Submission.Lib.HS304CategoricalForms.diagonalCoordinates,
      Preadditive.comp_add]
  exact cokernelIsoOfEq he ≪≫ cokernelCompIsIso biprod.inl e.hom ≪≫ cokernelBiprodInlIso

/-- The difference-to-diagonal map occurring in the two-hemisphere calculation
has a one-copy cokernel in every abelian category. -/
def diagonalDifferenceCokernelIso {C : Type*} [Category* C] [Abelian C] (A : C) :
    cokernel ((biprod.desc (𝟙 A) (-𝟙 A)) ≫ biprod.lift (𝟙 A) (𝟙 A)) ≅ A := by
  let d : A ⊞ A ⟶ A := biprod.desc (𝟙 A) (-𝟙 A)
  have : Epi d := epi_of_epi_fac (show (biprod.inl : A ⟶ A ⊞ A) ≫ d = 𝟙 A by simp [d])
  exact cokernelEpiComp d (biprod.lift (𝟙 A) (𝟙 A)) ≪≫
    diagonalCokernelIso A

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.SphereCalculation
