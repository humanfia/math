import Submission.Obl.hs304_compact_source_bounded.DerivedSingleCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_product_open_direct_image_cohomology

open CategoryTheory CategoryTheory.Limits

noncomputable section

/-- Extending the mapped injective resolution to the integers does not change
its cycles in degree zero. -/
def mappedResolutionZeroCyclesIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] (A : C) (I : InjectiveResolution A) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).cycles 0 ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).cycles 0 := by
  let M := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  let N := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let e₀ : M.X 0 ≅ N.X 0 := F.mapIso (I.cochainComplexXIso 0 0 rfl)
  let e₁ : M.X 1 ≅ N.X 1 := F.mapIso (I.cochainComplexXIso 1 1 rfl)
  have h : M.d 0 1 ≫ e₁.hom = e₀.hom ≫ N.d 0 1 := by
    change F.map (I.cochainComplex.d 0 1) ≫
      F.map (I.cochainComplexXIso 1 1 rfl).hom =
        F.map (I.cochainComplexXIso 0 0 rfl).hom ≫ F.map (I.cocomplex.d 0 1)
    rw [I.cochainComplex_d 0 1 0 1 rfl rfl]
    simp only [← F.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (M.cyclesIsKernel 0 1 (by simp)).conePointUniqueUpToIso (kernelIsKernel (M.d 0 1)) ≪≫
    kernel.mapIso (M.d 0 1) (N.d 0 1) e₀ e₁ h ≪≫
    ((N.cyclesIsKernel 0 1 (by simp)).conePointUniqueUpToIso (kernelIsKernel (N.d 0 1))).symm

/-- Degree-zero cohomology of the actual total right-derived functor of a
left exact functor is its ordinary value. -/
def derivedSingleZeroIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] (A : C) :
    (DerivedCategory.Plus.homologyFunctor D 0).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A)) ≅
        F.obj A := by
  let I := injectiveResolution A
  let M := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  have hz : M.d (-1) 0 = 0 :=
    (F.map_isZero (I.cochainComplex.isZero_of_isStrictlyGE 0 (-1) (by omega))).eq_of_src _ _
  exact Submission.Obl.hs304_compact_source_bounded.derivedSingleHomologyIso F A I 0 ≪≫
    (M.isoHomologyπ (-1) 0 (by simp) hz).symm ≪≫
    mappedResolutionZeroCyclesIso F A I ≪≫ (asIso (I.toRightDerivedZero' F)).symm

end

end Submission.Obl.hs304_product_open_direct_image_cohomology
