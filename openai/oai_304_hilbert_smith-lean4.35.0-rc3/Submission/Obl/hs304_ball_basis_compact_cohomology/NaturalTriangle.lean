import Submission.Obl.hs304_semialgebraic_sphere_duality.SingleTriangles

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Obl.hs304_semialgebraic_sphere_duality

noncomputable section

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The bounded-below relative triangle has the usual triangle as its image. -/
def singleTrianglePlusComparison {S : ShortComplex C} (hS : S.ShortExact) :
    DerivedCategory.Plus.ι.mapTriangle.obj (singleTrianglePlus hS) ≅ hS.singleTriangle := by
  refine Triangle.isoMk _ _
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₁)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₂)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₃) ?_ ?_ ?_
  · exact (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality S.f
  · exact (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality S.g
  · change (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.ι.preimage _) ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app
          ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁)) ≫
        (shiftFunctor (DerivedCategory C) (1 : ℤ)).map
          ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₁) = _
    rw [Functor.map_preimage]
    simp

/-- A morphism of short exact sequences induces a morphism of their
bounded-below derived triangles. -/
def singleTrianglePlusMap {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
    (f : S ⟶ T) : singleTrianglePlus hS ⟶ singleTrianglePlus hT :=
  DerivedCategory.Plus.ι.mapTriangle.preimage
    ((singleTrianglePlusComparison hS).hom ≫
      ShortComplex.ShortExact.singleTriangle.map hS hT f ≫
      (singleTrianglePlusComparison hT).inv)

theorem singleTrianglePlusMap_hom₁ {S T : ShortComplex C} (hS : S.ShortExact)
    (hT : T.ShortExact) (f : S ⟶ T) :
    (singleTrianglePlusMap hS hT f).hom₁ =
      (DerivedCategory.Plus.singleFunctor C 0).map f.τ₁ := by
  apply DerivedCategory.Plus.ι.map_injective
  have h := congrArg TriangleMorphism.hom₁
    (Functor.map_preimage DerivedCategory.Plus.ι.mapTriangle
      ((singleTrianglePlusComparison hS).hom ≫
        ShortComplex.ShortExact.singleTriangle.map hS hT f ≫
        (singleTrianglePlusComparison hT).inv))
  change DerivedCategory.Plus.ι.map (singleTrianglePlusMap hS hT f).hom₁ = _ at h
  rw [h]
  change (DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₁ ≫
      (DerivedCategory.singleFunctor C 0).map f.τ₁ ≫
      (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app T.X₁ =
      DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.singleFunctor C 0).map f.τ₁)
  rw [← Category.assoc, ← (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality f.τ₁]
  simp

theorem singleTrianglePlusMap_hom₂ {S T : ShortComplex C} (hS : S.ShortExact)
    (hT : T.ShortExact) (f : S ⟶ T) :
    (singleTrianglePlusMap hS hT f).hom₂ =
      (DerivedCategory.Plus.singleFunctor C 0).map f.τ₂ := by
  apply DerivedCategory.Plus.ι.map_injective
  have h := congrArg TriangleMorphism.hom₂
    (Functor.map_preimage DerivedCategory.Plus.ι.mapTriangle
      ((singleTrianglePlusComparison hS).hom ≫
        ShortComplex.ShortExact.singleTriangle.map hS hT f ≫
        (singleTrianglePlusComparison hT).inv))
  change DerivedCategory.Plus.ι.map (singleTrianglePlusMap hS hT f).hom₂ = _ at h
  rw [h]
  change (DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₂ ≫
      (DerivedCategory.singleFunctor C 0).map f.τ₂ ≫
      (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app T.X₂ =
      DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.singleFunctor C 0).map f.τ₂)
  rw [← Category.assoc, ← (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality f.τ₂]
  simp

theorem singleTrianglePlusMap_hom₃ {S T : ShortComplex C} (hS : S.ShortExact)
    (hT : T.ShortExact) (f : S ⟶ T) :
    (singleTrianglePlusMap hS hT f).hom₃ =
      (DerivedCategory.Plus.singleFunctor C 0).map f.τ₃ := by
  apply DerivedCategory.Plus.ι.map_injective
  have h := congrArg TriangleMorphism.hom₃
    (Functor.map_preimage DerivedCategory.Plus.ι.mapTriangle
      ((singleTrianglePlusComparison hS).hom ≫
        ShortComplex.ShortExact.singleTriangle.map hS hT f ≫
        (singleTrianglePlusComparison hT).inv))
  change DerivedCategory.Plus.ι.map (singleTrianglePlusMap hS hT f).hom₃ = _ at h
  rw [h]
  change (DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₃ ≫
      (DerivedCategory.singleFunctor C 0).map f.τ₃ ≫
      (DerivedCategory.Plus.singleFunctorιIso C 0).inv.app T.X₃ =
      DerivedCategory.Plus.ι.map ((DerivedCategory.Plus.singleFunctor C 0).map f.τ₃)
  rw [← Category.assoc, ← (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality f.τ₃]
  simp

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
