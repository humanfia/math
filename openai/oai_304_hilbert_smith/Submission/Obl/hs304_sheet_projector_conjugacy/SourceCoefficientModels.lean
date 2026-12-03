import Submission.Obl.hs304_sheet_projector_conjugacy.SourcePhase
import Submission.Obl.hs304_sheet_projector_conjugacy.SheafPhaseComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304TestTopology Submission.Lib.HS304SheafCharacters
open Submission.Lib.HS304SheetGeometry

noncomputable section

local instance sourceModelsDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance sourceModelsTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance sourceModelsCoreTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance sourceModelsRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi
local instance sourceModelsRestrictionExact {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).PreservesHomology := openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- The real locally constant coefficient multiplier. -/
def sourceRealMultiplier (X : TopCat.{0}) (u : LocallyConstant X Circle) :
    complexPlaneModuleSheaf X ⟶ complexPlaneModuleSheaf X :=
  (moduleSheafRestrictScalars (algebraMap ℝ ℂ) X).map (complexMultiplier X u).hom

/-- The ordinary sheaf comparison used by the accepted source coefficient model. -/
def sourceStandardSheafIso (X : TopCat.{0}) (U : Opens X) :
    (coefficientRestriction ℝ U).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
        realComplexPlaneModule) ≅ complexPlaneModuleSheaf (TopCat.of U) :=
  (openConstantIso ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)).app
      realComplexPlaneModule ≪≫
    restrictedConstantSheafLocallyConstantIso ℂ (TopCat.of U) (algebraMap ℝ ℂ)

theorem sourceStandardSheafIso_const (X : TopCat.{0}) (U : Opens X) (z : Circle) :
    (coefficientRestriction ℝ U).map
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
          (complexPlaneScalarMap (z : ℂ))) ≫ (sourceStandardSheafIso X U).hom =
      (sourceStandardSheafIso X U).hom ≫
        sourceRealMultiplier (TopCat.of U) (LocallyConstant.const U z) := by
  let E := openConstantIso ℝ (openInclusion U) (openInclusion_isOpenEmbedding U)
  have h₁ : (coefficientRestriction ℝ U).map
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
        (complexPlaneScalarMap (z : ℂ))) ≫ E.hom.app realComplexPlaneModule =
      E.hom.app realComplexPlaneModule ≫
        (constantSheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} ℝ)).map
          (complexPlaneScalarMap (z : ℂ)) := E.hom.naturality (complexPlaneScalarMap (z : ℂ))
  have h₂ := restrictedConstantLocallyConstant_circle (TopCat.of U) z
  change _ ≫ (E.hom.app realComplexPlaneModule ≫ _) =
    (E.hom.app realComplexPlaneModule ≫ _) ≫ _
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]
  rfl

/-- Any other source coefficient model intertwining the same constant
circle matrices induces exactly the same variable-phase endomorphism. -/
theorem sourceSheafModels_phase_eq (X : TopCat.{0}) (U : Opens X)
    (e : (coefficientRestriction ℝ U).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
        realComplexPlaneModule) ≅ complexPlaneModuleSheaf (TopCat.of U))
    (he : ∀ z : Circle,
      (coefficientRestriction ℝ U).map
          ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
            (complexPlaneScalarMap (z : ℂ))) ≫ e.hom =
        e.hom ≫ sourceRealMultiplier (TopCat.of U) (LocallyConstant.const U z))
    (u : LocallyConstant U Circle) :
    (sourceStandardSheafIso X U).hom ≫ sourceRealMultiplier (TopCat.of U) u ≫
        (sourceStandardSheafIso X U).inv =
      e.hom ≫ sourceRealMultiplier (TopCat.of U) u ≫ e.inv := by
  apply sheaf_phase_conjugates_eq (sourceStandardSheafIso X U) e
    (sourceRealMultiplier (TopCat.of U))
    (fun u z V hu => realMultiplier_eq_on_open (TopCat.of U) u z V hu)
    (fun z => (coefficientRestriction ℝ U).map
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
        (complexPlaneScalarMap (z : ℂ))))
    (sourceStandardSheafIso_const X U) he u

theorem sourceSheafModels_phase_intertwines (X : TopCat.{0}) (U : Opens X)
    (e : (coefficientRestriction ℝ U).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj
        realComplexPlaneModule) ≅ complexPlaneModuleSheaf (TopCat.of U))
    (he : ∀ z : Circle,
      (coefficientRestriction ℝ U).map
          ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
            (complexPlaneScalarMap (z : ℂ))) ≫ e.hom =
        e.hom ≫ sourceRealMultiplier (TopCat.of U) (LocallyConstant.const U z))
    (u : LocallyConstant U Circle) :
    sourceRealMultiplier (TopCat.of U) u ≫ (sourceStandardSheafIso X U).inv ≫ e.hom =
      (sourceStandardSheafIso X U).inv ≫ e.hom ≫ sourceRealMultiplier (TopCat.of U) u := by
  apply (cancel_epi (sourceStandardSheafIso X U).hom).mp
  apply (cancel_mono e.inv).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using sourceSheafModels_phase_eq X U e he u

/-- The native and derived prefix of the accepted source coefficient
comparison, before its two ordinary constant-sheaf comparisons. -/
def sourceCoefficientPrefixIso {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)] :
    (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).obj
        (sourceForm T U).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).obj
        ((coefficientRestriction ℝ U).obj
          ((constantSheaf (Opens.grothendieckTopology (TestSpace.sphere (2 * j + 3)).top)
            (ModuleCat.{0} ℝ)).obj realComplexPlaneModule)) := by
  let X := TestSpace.sphere (2 * j + 3)
  let Z := openSpace X U
  let i := sourceInclusion U
  let hi := sourceInclusion_open U
  let R := T.localTheory.ambientRestriction X Z i hi
  exact (T.localTheory.restrictionUnderlying X Z i hi).app
      ((T.inclusionDuality X).functor.obj (spherePlane T).obj) ≪≫
    R.functor.mapIso ((localInclusion (T.localData X)).mapIso
      ((T.inclusionUnderlying X).app (spherePlane T).obj)) ≪≫
    R.functor.mapIso (asIso (planeCoefficientMap T)) ≪≫
    (restrictionDerivedIso i hi R).app (Chart.coefficient X.top) ≪≫
    Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso (openSheafRestriction i hi) 0
      ((constantSheaf (Opens.grothendieckTopology X.top) (ModuleCat.{0} ℝ)).obj
        realComplexPlaneModule)

theorem sourceCoefficientIso_prefix {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)] :
    sourceCoefficientIso T U = sourceCoefficientPrefixIso T U ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).mapIso
        (sourceStandardSheafIso (TestSpace.sphere (2 * j + 3)).top U) := by
  apply Iso.ext
  simp only [sourceCoefficientIso, sourceCoefficientPrefixIso, sourceStandardSheafIso,
    Iso.trans_hom, Functor.mapIso_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

/-- Change just the ordinary source coefficient comparison, retaining all
the accepted native and derived comparisons in front of it. -/
def sourceChangedCoefficientIso {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)]
    (e : (coefficientRestriction ℝ U).obj
      ((constantSheaf (Opens.grothendieckTopology (TestSpace.sphere (2 * j + 3)).top)
        (ModuleCat.{0} ℝ)).obj realComplexPlaneModule) ≅
      complexPlaneModuleSheaf (TopCat.of U)) :
    (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).obj
        (sourceForm T U).obj ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).obj
        (complexPlaneModuleSheaf (TopCat.of U)) :=
  sourceCoefficientIso T U ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).mapIso
      ((sourceStandardSheafIso (TestSpace.sphere (2 * j + 3)).top U).symm ≪≫ e)

/-- The changed model is literally the same native/derived prefix followed
by the replacement ordinary coefficient comparison. -/
theorem sourceChangedCoefficientIso_prefix {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)]
    (e : (coefficientRestriction ℝ U).obj
      ((constantSheaf (Opens.grothendieckTopology (TestSpace.sphere (2 * j + 3)).top)
        (ModuleCat.{0} ℝ)).obj realComplexPlaneModule) ≅
      complexPlaneModuleSheaf (TopCat.of U)) :
    sourceChangedCoefficientIso T U e = sourceCoefficientPrefixIso T U ≪≫
      (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).mapIso e := by
  unfold sourceChangedCoefficientIso
  rw [sourceCoefficientIso_prefix]
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    CategoryTheory.Functor.map_comp, Category.assoc]
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0
  have hc : S.map (sourceStandardSheafIso (TestSpace.sphere (2 * j + 3)).top U).hom ≫
      S.map (sourceStandardSheafIso (TestSpace.sphere (2 * j + 3)).top U).inv = 𝟙 _ := by
    exact (S.mapIso (sourceStandardSheafIso (TestSpace.sphere (2 * j + 3)).top U)).hom_inv_id
  simpa only [S, Category.assoc, Category.id_comp] using
    congrArg (fun q => (sourceCoefficientPrefixIso T U).hom ≫ q ≫ S.map e.hom) hc

/-- The literal native source phase has the same coefficient square after
any change of model respecting constant circle matrices. -/
theorem sourceCircleIso_changed_coefficient {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) [IsIso (planeCoefficientMap T)]
    (e : (coefficientRestriction ℝ U).obj
      ((constantSheaf (Opens.grothendieckTopology (TestSpace.sphere (2 * j + 3)).top)
        (ModuleCat.{0} ℝ)).obj realComplexPlaneModule) ≅
      complexPlaneModuleSheaf (TopCat.of U))
    (he : ∀ z : Circle,
      (coefficientRestriction ℝ U).map
          ((constantSheaf (Opens.grothendieckTopology (TestSpace.sphere (2 * j + 3)).top)
            (ModuleCat.{0} ℝ)).map (complexPlaneScalarMap (z : ℂ))) ≫ e.hom =
        e.hom ≫ sourceRealMultiplier (TopCat.of U) (LocallyConstant.const U z))
    (u : LocallyConstant U Circle) :
    (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).map
        (sourceCircleIso T U u).hom ≫ (sourceChangedCoefficientIso T U e).hom =
      (sourceChangedCoefficientIso T U e).hom ≫
        (DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0).map
          (sourceRealMultiplier (TopCat.of U) u) := by
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf (TopCat.of U)) 0
  let d := (sourceStandardSheafIso (TestSpace.sphere (2 * j + 3)).top U).inv ≫ e.hom
  have hcomm : sourceRealMultiplier (TopCat.of U) u ≫ d =
      d ≫ sourceRealMultiplier (TopCat.of U) u := by
    simpa only [d, Category.assoc] using sourceSheafModels_phase_intertwines
      (TestSpace.sphere (2 * j + 3)).top U e he u
  have hc := congrArg S.map hcomm
  simp only [CategoryTheory.Functor.map_comp] at hc
  have hp :
      (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).map
          (sourceCircleIso T U u).hom ≫ (sourceCoefficientIso T U).hom =
        (sourceCoefficientIso T U).hom ≫ S.map (sourceRealMultiplier (TopCat.of U) u) :=
    sourceCircleIso_coefficient T U u
  change _ ≫ ((sourceCoefficientIso T U).hom ≫
      S.map d) = ((sourceCoefficientIso T U).hom ≫ S.map d) ≫ _
  calc
    _ = (sourceCoefficientIso T U).hom ≫
        (S.map (sourceRealMultiplier (TopCat.of U) u) ≫ S.map d) := by
      simpa only [Category.assoc] using congrArg (fun q => q ≫ S.map d) hp
    _ = (sourceCoefficientIso T U).hom ≫
        (S.map d ≫ S.map (sourceRealMultiplier (TopCat.of U) u)) :=
      congrArg (fun q => (sourceCoefficientIso T U).hom ≫ q) hc
    _ = _ := by
      simp only [Category.assoc]
      rfl

end
end Submission.Obl.hs304_sheet_projector_conjugacy
