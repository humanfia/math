import Submission.Obl.hs304_compact_cylinder_neutral.DerivedLowerBounds
import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- A left exact additive functor carries the actual map from a degree-zero
single to its injective resolution to a degree-zero cohomology isomorphism. -/
theorem map_injectiveResolution_isIso_homology_zero (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (A : C) (I : InjectiveResolution A) :
    IsIso (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι') 0) := by
  let S : CochainComplex D ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.singleFunctor C 0).obj A)
  let T : CochainComplex D ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  let f : S ⟶ T := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι'
  let eS : S.X 0 ≅ F.obj A := F.mapIso (singleObjXSelf (ComplexShape.up ℤ) 0 A)
  let e₀ : T.X 0 ≅ F.obj (I.cocomplex.X 0) := F.mapIso (I.cochainComplexXIso 0 0 rfl)
  let e₁ : T.X 1 ≅ F.obj (I.cocomplex.X 1) := F.mapIso (I.cochainComplexXIso 1 1 rfl)
  have hd : T.d 0 1 ≫ e₁.hom = e₀.hom ≫ F.map (I.cocomplex.d 0 1) := by
    change F.map (I.cochainComplex.d 0 1) ≫ F.map (I.cochainComplexXIso 1 1 rfl).hom =
      F.map (I.cochainComplexXIso 0 0 rfl).hom ≫ F.map (I.cocomplex.d 0 1)
    rw [I.cochainComplex_d 0 1 0 1 rfl rfl, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc, ← F.map_comp, Iso.inv_hom_id, Category.comp_id]
  let v : T.cycles 0 ≅ F.obj A := KernelFork.mapIsoOfIsLimit
    (T.cyclesIsKernel 0 1 (by simp))
    (KernelFork.mapIsLimit _ I.isLimitKernelFork F) (Arrow.isoMk e₀ e₁ hd.symm)
  have hv : v.hom ≫ F.map (I.ι.f 0) = T.iCycles 0 ≫ e₀.hom := by
    dsimp only [v, KernelFork.mapIsoOfIsLimit]
    apply KernelFork.mapOfIsLimit_ι
  have hb : f.f 0 ≫ e₀.hom = eS.hom ≫ F.map (I.ι.f 0) := by
    change F.map (I.ι'.f 0) ≫ F.map (I.cochainComplexXIso 0 0 rfl).hom =
      F.map (singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ F.map (I.ι.f 0)
    rw [I.ι'_f_zero, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc, ← F.map_comp, Iso.inv_hom_id, Category.comp_id]
  haveI : Mono (F.map (I.ι.f 0)) := inferInstance
  have heq : cyclesMap f 0 ≫ v.hom = S.iCycles 0 ≫ eS.hom := by
    apply (cancel_mono (F.map (I.ι.f 0))).mp
    rw [Category.assoc, hv, ← Category.assoc, cyclesMap_i, Category.assoc, hb]
    simp only [Category.assoc]
  have hS : S.d 0 1 = 0 := by
    change F.map (((CochainComplex.singleFunctor C 0).obj A).d 0 1) = 0
    simp
  haveI : IsIso (S.iCycles 0) := S.isIso_iCycles 0 1 (by simp) hS
  haveI : IsIso (cyclesMap f 0 ≫ v.hom) := by rw [heq]; infer_instance
  haveI : IsIso (cyclesMap f 0) :=
    (isIso_comp_right_iff (cyclesMap f 0) v.hom).mp inferInstance
  haveI : S.IsStrictlyGE 0 := by dsimp [S]; infer_instance
  haveI : T.IsStrictlyGE 0 := by dsimp [T]; infer_instance
  haveI : IsIso (S.homologyπ 0) := S.isIso_homologyπ (-1) 0 (by simp)
    ((S.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src _ _)
  haveI : IsIso (T.homologyπ 0) := T.isIso_homologyπ (-1) 0 (by simp)
    ((T.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src _ _)
  apply (isIso_comp_left_iff (S.homologyπ 0) (homologyMap f 0)).mp
  rw [homologyπ_naturality]
  infer_instance

/-- In degree zero the actual total right-derived unit on a single object
is invertible for every left exact additive functor. -/
theorem rightDerivedUnit_isIso_homology_zero_single (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] (A : C) :
    let K : CochainComplex.Plus C :=
      ⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩
    IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
      (F.rightDerivedFunctorPlusUnit.app K)) := by
  let K : CochainComplex.Plus C :=
    ⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩
  let I := injectiveResolution A
  let L : CochainComplex.Plus C := ⟨I.cochainComplex, 0, inferInstance⟩
  let i : K ⟶ L := ObjectProperty.homMk I.ι'
  let H := DerivedCategory.Plus.homologyFunctor D 0
  have hi : CochainComplex.Plus.quasiIso C i := inferInstanceAs (QuasiIso I.ι')
  haveI : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ hi
  haveI : IsIso (F.rightDerivedFunctorPlusUnit.app L) := by
    simp only [Functor.rightDerivedFunctorPlusUnit_app]
    infer_instance
  haveI : IsIso (H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i))) := by
    let f := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map I.ι'
    haveI : IsIso (homologyMap f 0) := map_injectiveResolution_isIso_homology_zero F A I
    change IsIso ((DerivedCategory.homologyFunctor D 0).map (DerivedCategory.Q.map f))
    let e := DerivedCategory.homologyFunctorFactors D 0
    have hn := e.hom.naturality f
    have heq : (DerivedCategory.homologyFunctor D 0).map (DerivedCategory.Q.map f) ≫
        e.hom.app _ = e.hom.app _ ≫ homologyMap f 0 := hn
    apply (isIso_comp_right_iff _ (e.hom.app _)).mp
    rw [heq]
    infer_instance
  have hn : H.map (F.rightDerivedFunctorPlusUnit.app K) ≫
      H.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)) =
      H.map (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map i)) ≫
        H.map (F.rightDerivedFunctorPlusUnit.app L) := by
    simpa only [Functor.comp_map, Functor.map_comp] using
      congrArg H.map (F.rightDerivedFunctorPlusUnit.naturality i).symm
  apply (isIso_comp_right_iff (H.map (F.rightDerivedFunctorPlusUnit.app K))
    (H.map (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)))).mp
  rw [hn]
  infer_instance

end
end Submission.Obl.hs304_compact_cylinder_neutral
