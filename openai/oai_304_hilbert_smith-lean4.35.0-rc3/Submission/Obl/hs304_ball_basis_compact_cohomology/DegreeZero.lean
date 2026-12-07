/-
Adapted from session x0733 of this LOT tree, obligation o204, commit b074fa6,
Submission/Obl/hs304_local_ball_dual_interior_constant/DerivedDegreeZero.lean.
The generic degree-zero calculation and its naturality are reused here because
that ancestor-owned module is not an accepted import. The accepted resolution
comparison from o167 remains an import.
-/

import Submission.Obl.hs304_compact_source_bounded.DerivedSingleCohomology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.DegreeZero

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (A : C) (I : InjectiveResolution A)

/-- The mapped augmentation identifies the ordinary image with the zero cycles
of the mapped integer-indexed resolution. -/
def mappedResolutionZeroCyclesIso :
    F.obj A ≅ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).cycles 0 := by
  let K := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  let e₀ := F.mapIso (I.cochainComplexXIso (0 : ℤ) 0 rfl)
  let e₁ := F.mapIso (I.cochainComplexXIso (1 : ℤ) 1 rfl)
  let a : F.obj A ⟶ K.X 0 := F.map (I.ι.f 0) ≫ e₀.inv
  have hd : K.d 0 1 = e₀.hom ≫ F.map (I.cocomplex.d 0 1) ≫ e₁.inv := by
    change F.map (I.cochainComplex.d 0 1) = _
    rw [I.cochainComplex_d 0 1 0 1 rfl rfl]
    simp only [Functor.map_comp]
    rfl
  have ha : a ≫ K.d 0 1 = 0 := by
    rw [hd]
    simp only [a, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp_assoc,
      I.ι_f_zero_comp_complex_d, F.map_zero, zero_comp]
  let S := ShortComplex.mk a (K.d 0 1) ha
  let T := ShortComplex.mk (I.ι.f 0) (I.cocomplex.d 0 1) I.ι_f_zero_comp_complex_d
  have hT : (T.map F).Exact ∧ Mono (T.map F).f := by
    apply (T.map F).exact_and_mono_f_iff_f_is_kernel.mpr
    exact ⟨KernelFork.mapIsLimit _ I.isLimitKernelFork F⟩
  let e : S ≅ T.map F := ShortComplex.isoMk (Iso.refl _) e₀ e₁ (by simp [S, T, a])
    (by simp [S, T, hd])
  have hS := (ShortComplex.exact_and_mono_f_iff_of_iso e).mpr hT
  let hk := Classical.choice (S.exact_and_mono_f_iff_f_is_kernel.mp hS)
  let Q := K.sc' (-1) 0 1
  exact Q.isoCyclesOfIsLimit hk ≪≫ (K.cyclesIsoSc' (-1) 0 1 (by simp) (by simp)).symm

theorem mappedResolutionZeroCyclesIso_hom_iCycles :
    (mappedResolutionZeroCyclesIso F A I).hom ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).iCycles 0 =
        F.map (I.ι.f 0) ≫ (F.mapIso (I.cochainComplexXIso (0 : ℤ) 0 rfl)).inv := by
  dsimp only [mappedResolutionZeroCyclesIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  exact ShortComplex.isoCyclesOfIsLimit_hom_iCycles _ _

theorem mappedResolutionZeroCyclesIso_naturality {B : C} (J : InjectiveResolution B)
    {f : A ⟶ B} (φ : InjectiveResolution.Hom I J f) :
    (mappedResolutionZeroCyclesIso F A I).hom ≫
        HomologicalComplex.cyclesMap
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom') 0 =
      F.map f ≫ (mappedResolutionZeroCyclesIso F B J).hom := by
  rw [← cancel_mono
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J.cochainComplex).iCycles 0)]
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    mappedResolutionZeroCyclesIso_hom_iCycles]
  rw [← Category.assoc, mappedResolutionZeroCyclesIso_hom_iCycles]
  change (F.map (I.ι.f 0) ≫ (F.mapIso (I.cochainComplexXIso 0 0 rfl)).inv) ≫
    F.map (φ.hom'.f 0) = _
  rw [φ.hom'_f 0 0 rfl]
  simp only [Functor.mapIso_inv, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_map_assoc]
  rw [← F.map_comp_assoc, φ.ι_f_zero_comp_hom_f_zero]
  simp

/-- Left exactness identifies the zero cohomology of the mapped integer-indexed
injective resolution with the ordinary image. -/
def mappedResolutionZeroHomologyIso :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex).homology 0 ≅ F.obj A := by
  let K := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  have hzero : K.d (-1) 0 = 0 :=
    (CochainComplex.isZero_of_isStrictlyGE K 0 (-1) (by omega)).eq_of_src _ _
  exact (mappedResolutionZeroCyclesIso F A I ≪≫
    K.isoHomologyπ (-1) 0 (by simp) hzero).symm

theorem mappedResolutionZeroHomologyIso_naturality {B : C} (J : InjectiveResolution B)
    {f : A ⟶ B} (φ : InjectiveResolution.Hom I J f) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom') 0 ≫
        (mappedResolutionZeroHomologyIso F B J).hom =
      (mappedResolutionZeroHomologyIso F A I).hom ≫ F.map f := by
  rw [← cancel_epi (mappedResolutionZeroHomologyIso F A I).inv,
    Iso.inv_hom_id_assoc, ← cancel_mono (mappedResolutionZeroHomologyIso F B J).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp only [mappedResolutionZeroHomologyIso, Iso.symm_inv, Iso.trans_hom,
    HomologicalComplex.isoHomologyπ_hom]
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, mappedResolutionZeroCyclesIso_naturality]
  simp only [Category.assoc]

/-- Zero cohomology of an actual total right derived functor is its ordinary
left-exact image on a degree-zero object. -/
def derivedSingleZeroCohomologyIso [HasDerivedCategory C] [HasDerivedCategory D]
    [EnoughInjectives C] :
    (DerivedCategory.Plus.homologyFunctor D 0).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A)) ≅ F.obj A :=
  Submission.Obl.hs304_compact_source_bounded.derivedSingleHomologyIso F A I 0 ≪≫
    mappedResolutionZeroHomologyIso F A I

omit [PreservesFiniteLimits F] in
theorem derivedSingleResolutionIso_naturality
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    {B : C} (J : InjectiveResolution B) {f : A ⟶ B}
    (φ : InjectiveResolution.Hom I J f) :
    F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f) ≫
        (Submission.Obl.hs304_compact_source_bounded.derivedSingleResolutionIso F B J).hom =
      (Submission.Obl.hs304_compact_source_bounded.derivedSingleResolutionIso F A I).hom ≫
        DerivedCategory.Plus.Q.map
          (ObjectProperty.homMk
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom')) := by
  let L : CochainComplex.Plus C := ⟨I.cochainComplex, 0, inferInstance⟩
  let N : CochainComplex.Plus C := ⟨J.cochainComplex, 0, inferInstance⟩
  let K : CochainComplex.Plus C :=
    ⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩
  let P : CochainComplex.Plus C :=
    ⟨(CochainComplex.singleFunctor C 0).obj B, 0, inferInstance⟩
  let i : K ⟶ L := ObjectProperty.homMk I.ι'
  let k : P ⟶ N := ObjectProperty.homMk J.ι'
  let t : K ⟶ P := ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map f)
  let u : L ⟶ N := ObjectProperty.homMk φ.hom'
  have : IsIso (F.rightDerivedFunctorPlusUnit.app L) := by
    simp only [Functor.rightDerivedFunctorPlusUnit_app]
    infer_instance
  have : IsIso (F.rightDerivedFunctorPlusUnit.app N) := by
    simp only [Functor.rightDerivedFunctorPlusUnit_app]
    infer_instance
  simp only [Submission.Obl.hs304_compact_source_bounded.derivedSingleResolutionIso,
    id_eq, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  change F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map t) ≫
      (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map k) ≫
          inv (F.rightDerivedFunctorPlusUnit.app N)) =
    (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) ≫
        inv (F.rightDerivedFunctorPlusUnit.app L)) ≫
      DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map u)
  rw [← cancel_mono (F.rightDerivedFunctorPlusUnit.app N)]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hu : DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map u) ≫
      F.rightDerivedFunctorPlusUnit.app N =
      F.rightDerivedFunctorPlusUnit.app L ≫
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map u) :=
    F.rightDerivedFunctorPlusUnit.naturality u
  rw [hu, IsIso.inv_hom_id_assoc]
  simp only [← F.rightDerivedFunctorPlus.map_comp, ← DerivedCategory.Plus.Q.map_comp]
  congr 2
  apply ObjectProperty.hom_ext
  exact φ.ι'_comp_hom'.symm

theorem derivedSingleZeroCohomologyIso_naturality
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    {B : C} (J : InjectiveResolution B) (f : A ⟶ B) :
    (DerivedCategory.Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) ≫
        (derivedSingleZeroCohomologyIso F B J).hom =
      (derivedSingleZeroCohomologyIso F A I).hom ≫ F.map f := by
  let φ : InjectiveResolution.Hom I J f :=
    ⟨InjectiveResolution.desc f J I, by simp⟩
  let H := DerivedCategory.Plus.homologyFunctor D 0
  let u := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ.hom'
  let L : CochainComplex.Plus D :=
    ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex, 0, inferInstance⟩
  let N : CochainComplex.Plus D :=
    ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J.cochainComplex, 0, inferInstance⟩
  let v : L ⟶ N := ObjectProperty.homMk u
  have hf : H.map (DerivedCategory.Plus.Q.map v) ≫
      (DerivedCategory.homologyFunctorFactors D 0).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J.cochainComplex) =
      (DerivedCategory.homologyFunctorFactors D 0).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex) ≫
          HomologicalComplex.homologyMap u 0 :=
    (DerivedCategory.homologyFunctorFactors D 0).hom.naturality u
  have hn := congrArg H.map (derivedSingleResolutionIso_naturality F A I J φ)
  simp only [Functor.map_comp] at hn
  simp only [derivedSingleZeroCohomologyIso,
    Submission.Obl.hs304_compact_source_bounded.derivedSingleHomologyIso,
    Iso.trans_hom, Functor.mapIso_hom]
  change H.map (F.rightDerivedFunctorPlus.map
      ((DerivedCategory.Plus.singleFunctor C 0).map f)) ≫ _ = _
  rw [← Category.assoc, ← Category.assoc, hn]
  simp only [Category.assoc]
  change H.map
      (Submission.Obl.hs304_compact_source_bounded.derivedSingleResolutionIso F A I).hom ≫
      H.map (DerivedCategory.Plus.Q.map v) ≫
        (DerivedCategory.homologyFunctorFactors D 0).hom.app N.obj ≫
          (mappedResolutionZeroHomologyIso F B J).hom =
    H.map
      (Submission.Obl.hs304_compact_source_bounded.derivedSingleResolutionIso F A I).hom ≫
      (DerivedCategory.homologyFunctorFactors D 0).hom.app L.obj ≫
        (mappedResolutionZeroHomologyIso F A I).hom ≫ F.map f
  have hf' := congrArg (fun k => k ≫ (mappedResolutionZeroHomologyIso F B J).hom) hf
  simp only [Category.assoc] at hf'
  rw [hf']
  rw [mappedResolutionZeroHomologyIso_naturality]

/-- The ordinary functor is naturally recovered by taking degree-zero
cohomology of its actual total right-derived functor on single objects. -/
def derivedSingleZeroCohomologyNatIso
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor D 0 ≅ F :=
  NatIso.ofComponents
    (fun A => derivedSingleZeroCohomologyIso F A (injectiveResolution A))
    (fun f => derivedSingleZeroCohomologyIso_naturality F _ _ _ f)

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.DegreeZero
