-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/ProductCochainPresheaf.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainOpenComparison
import Submission.Lib.HS304TestTopology.CompactProductSheaf
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves

/-! The specified constant-fibre-cochain map for an actual product projection. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
open scoped Submission.Lib.HS304DerivedSheaves

namespace SingularProduct

open SingularCochainSheaf
open Submission.Lib.HS304TestTopology
open Submission.Lib.HS304Transgression.CupProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (K : Type) [Field K] (F B : TopCat.{0})

scoped instance productPresheafPush_additive :
    (TopCat.Presheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B)).Additive where
  map_add := rfl

def fibreProjection (U : Opens B) :
    TopCat.of ((Opens.map (compactProductProjection F B)).obj U) ⟶ F :=
  TopCat.ofHom ⟨fun x => x.val.1, continuous_fst.comp continuous_subtype_val⟩

def constantFibreCochainPresheafComplex :
    CochainComplex (TopCat.Presheaf (ModuleCat.{0} K) B) ℕ :=
  ((Functor.const (Opens B)ᵒᵖ : ModuleCat.{0} K ⥤ _).mapHomologicalComplex (.up ℕ)).obj
    (cochainComplex K (TopCat.toSSet.obj F))

def productRawCochainComplex : CochainComplex (TopCat.Presheaf (ModuleCat.{0} K) B) ℕ :=
  ((TopCat.Presheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B)).mapHomologicalComplex
    (.up ℕ)).obj (presheafComplex K (TopCat.of (F × B)))

def productSheafCochainPresheafComplex :
    CochainComplex (TopCat.Presheaf (ModuleCat.{0} K) B) ℕ :=
  ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) (compactProductProjection F B) ⋙
    TopCat.Sheaf.forget (ModuleCat.{0} K) B).mapHomologicalComplex (.up ℕ)).obj
      (sheafComplex K (TopCat.of (F × B)))

/-- Pull a literal cochain on the fibre back by the actual first projection. -/
def rawComparisonComponent (n : ℕ) :
    (constantFibreCochainPresheafComplex K F B).X n ⟶
      (productRawCochainComplex K F B).X n where
  app U := (nativeCochainPullback K (fibreProjection F B U.unop)).f n
  naturality := by
    intro U V i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext σ
    rfl

def rawComparisonMap : constantFibreCochainPresheafComplex K F B ⟶
    productRawCochainComplex K F B where
  f := rawComparisonComponent K F B
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    apply NatTrans.ext
    funext U
    change (nativeCochainPullback K (fibreProjection F B U.unop)).f i ≫
        ((presheafComplex K (TopCat.of (F × B))).d i (i + 1)).app
          (op ((Opens.map (compactProductProjection F B)).obj U.unop)) =
      (cochainComplex K (TopCat.toSSet.obj F)).d i (i + 1) ≫
        (nativeCochainPullback K (fibreProjection F B U.unop)).f (i + 1)
    let V := (Opens.map (compactProductProjection F B)).obj U.unop
    have hd : ((presheafComplex K (TopCat.of (F × B))).d i (i + 1)).app (op V) =
        (cochainComplex K (TopCat.toSSet.obj (TopCat.of V))).d i (i + 1) := by
      have h := (openGlobalPresheafComplexIso (TopCat.of (F × B)) V K).hom.comm i (i + 1)
      change (𝟙 _) ≫ ((presheafComplex K (TopCat.of (F × B))).d i (i + 1)).app (op V) =
        (cochainComplex K (TopCat.toSSet.obj (TopCat.of V))).d i (i + 1) ≫ 𝟙 _ at h
      simpa only [Category.id_comp, Category.comp_id] using h
    exact (congrArg (fun d => (nativeCochainPullback K (fibreProjection F B U.unop)).f i ≫ d)
      hd).trans ((nativeCochainPullback K (fibreProjection F B U.unop)).comm i (i + 1))

/-- The actual ambient sheafification unit, before sheafifying on the base. -/
def productSheafificationMap : productRawCochainComplex K F B ⟶
    productSheafCochainPresheafComplex K F B where
  f n := (TopCat.Presheaf.pushforward (ModuleCat.{0} K)
    (compactProductProjection F B)).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of (F × B)))
        ((presheafComplex K (TopCat.of (F × B))).X n))
  comm' i j _ := by
    apply NatTrans.ext
    funext U
    exact congrArg (fun η => η.app
      (op ((Opens.map (compactProductProjection F B)).obj U.unop)))
      ((moduleSheafificationUnit K (TopCat.of (F × B))).naturality
        ((presheafComplex K (TopCat.of (F × B))).d i j)).symm

def comparisonMap : constantFibreCochainPresheafComplex K F B ⟶
    productSheafCochainPresheafComplex K F B :=
  rawComparisonMap K F B ≫ productSheafificationMap K F B

/-- Evaluation of this map is exactly the native projection pullback
followed by the specified ambient sheafification unit. -/
theorem comparisonMap_sections (U : Opens B) :
    ((presheafSectionsFunctor K B U).mapHomologicalComplex (.up ℕ)).map
        (comparisonMap K F B) =
      nativeCochainPullback K (fibreProjection F B U) ≫
        openNativeGlobalComparisonMap (TopCat.of (F × B))
          ((Opens.map (compactProductProjection F B)).obj U) K := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (nativeCochainPullback K (fibreProjection F B U)).f n ≫
      (CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of (F × B)))
        (presheaf K (TopCat.of (F × B)) n)).app
          (op ((Opens.map (compactProductProjection F B)).obj U)) = _
  rw [HomologicalComplex.comp_f, openNativeGlobalComparisonMap_f]

end

end SingularProduct

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
