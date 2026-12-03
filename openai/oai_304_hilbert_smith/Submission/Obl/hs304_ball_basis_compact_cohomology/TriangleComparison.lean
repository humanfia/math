import Submission.Obl.hs304_ball_basis_compact_cohomology.NaturalTriangle
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Submission.Obl.hs304_ball_basis_compact_cohomology
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
open Submission.Obl.hs304_semialgebraic_sphere_duality

/-- An exact derived functor carries the first map of a morphism of short
exact sequences to an isomorphism if it does so for the other two maps. -/
theorem isIso_first_of_shortExact_comparison
    {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    (F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    [F.CommShift ℤ] [F.IsTriangulated]
    {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T)
    (h₂ : IsIso (F.map ((DerivedCategory.Plus.singleFunctor C 0).map f.τ₂)))
    (h₃ : IsIso (F.map ((DerivedCategory.Plus.singleFunctor C 0).map f.τ₃))) :
    IsIso (F.map ((DerivedCategory.Plus.singleFunctor C 0).map f.τ₁)) := by
  have h₁ := isIso₁_of_isIso₂₃ (F.mapTriangle.map (singleTrianglePlusMap hS hT f))
    (F.map_distinguished _ (singleTrianglePlus_distinguished hS))
    (F.map_distinguished _ (singleTrianglePlus_distinguished hT))
    (by
      change IsIso (F.map (singleTrianglePlusMap hS hT f).hom₂)
      rw [singleTrianglePlusMap_hom₂]
      exact h₂)
    (by
      change IsIso (F.map (singleTrianglePlusMap hS hT f).hom₃)
      rw [singleTrianglePlusMap_hom₃]
      exact h₃)
  change IsIso (F.map (singleTrianglePlusMap hS hT f).hom₁) at h₁
  rwa [singleTrianglePlusMap_hom₁] at h₁

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
