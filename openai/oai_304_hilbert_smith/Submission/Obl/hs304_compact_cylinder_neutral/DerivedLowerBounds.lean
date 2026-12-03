import Submission.Obl.hs304_compact_source_bounded.DerivedSingleCohomology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- A degree-zero sheaf has no negative cohomology after actual derived
image, as computed by the accepted single-resolution comparison. -/
theorem rightDerivedSingle_isGE_zero (F : C ⥤ D) [F.Additive] (A : C) :
    (F.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj A)).IsGE 0 := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff, DerivedCategory.isGE_iff]
  intro r hr
  let I := injectiveResolution A
  let L : CochainComplex D ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  haveI : L.IsStrictlyGE 0 := by dsimp [L]; infer_instance
  exact (CochainComplex.exactAt_of_isGE L 0 r hr).isZero_homology.of_iso
    (derivedSingleHomologyIso F A I r)

/-- Left exactness identifies degree-zero cohomology with the ordinary
image. When that image is zero, the actual derived image starts in degree 1. -/
theorem rightDerivedSingle_isGE_one_of_isZero (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (A : C) (hA : IsZero (F.obj A)) :
    (F.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj A)).IsGE 1 := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff, DerivedCategory.isGE_iff]
  intro r hr
  let I := injectiveResolution A
  let L : CochainComplex D ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  haveI : L.IsStrictlyGE 0 := by dsimp [L]; infer_instance
  apply IsZero.of_iso _ (derivedSingleHomologyIso F A I r)
  by_cases hneg : r < 0
  · exact (CochainComplex.exactAt_of_isGE L 0 r hneg).isZero_homology
  have hzero : r = 0 := by omega
  subst r
  let S := ShortComplex.mk (F.map (I.ι.f 0)) (F.map (I.cocomplex.d 0 1))
    (by rw [← Functor.map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero])
  have hS : S.Exact := S.exact_of_f_is_kernel
    (KernelFork.mapIsLimit _ I.isLimitKernelFork F)
  haveI : Mono (F.map (I.cocomplex.d 0 1)) := hS.mono_g (hA.eq_of_src _ _)
  have hd : L.d 0 1 = F.map (I.cochainComplexXIso 0 0 rfl).hom ≫
      F.map (I.cocomplex.d 0 1) ≫ F.map (I.cochainComplexXIso 1 1 rfl).inv := by
    change F.map (I.cochainComplex.d 0 1) = _
    rw [I.cochainComplex_d 0 1 0 1 rfl rfl, Functor.map_comp, Functor.map_comp]
  haveI : Mono (L.d 0 1) := by rw [hd]; infer_instance
  have hprev : L.d (-1) 0 = 0 :=
    (L.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src _ _
  have hEx : L.ExactAt 0 := by
    rw [HomologicalComplex.exactAt_iff' L (-1) 0 1 (by simp) (by simp)]
    exact (ShortComplex.exact_iff_mono _ hprev).mpr
      (show Mono (L.d 0 1) from inferInstance)
  exact hEx.isZero_homology

end
end Submission.Obl.hs304_compact_cylinder_neutral
