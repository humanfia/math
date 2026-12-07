import Submission.Obl.hs304_open_support_witt_image.OpenImages
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ExactSingleMap
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffRestriction
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.CutoffPushRestriction
import Submission.Obl.hs304_ball_dual_constant_envelope.BallDual
import Submission.Lib.HS304TestTopology.OpenSquareBaseChange
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_open_support_witt_image

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_ball_dual_constant_envelope
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance closedRestrictionDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance closedRestrictionSiteChoice (Y : Type) [TopologicalSpace Y] :
    HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)) :=
  derivedChoice (TopCat.of Y)

/-- The actual sheaf restriction of the closed-subspace coefficient map is
invertible on every open contained in the subspace. -/
theorem coefficient_restrict_isIso {X : TopCat.{0}} (C : Set X)
    (V : Opens X) (hVC : (V : Set X) ⊆ C) :
    IsIso ((coefficientRestriction ℝ V).map (ambientCoefficientRestriction C)) := by
  let g := (coefficientRestriction ℝ V).map (ambientCoefficientRestriction C)
  let forget := TopCat.Sheaf.forget (ModuleCat ℝ) (TopCat.of V)
  letI : forget.ReflectsIsomorphisms := by dsimp [forget]; infer_instance
  haveI (W : (Opens (TopCat.of V))ᵒᵖ) : IsIso ((forget.map g).app W) := by
    change IsIso ((ambientCoefficientRestriction C).hom.app
      (op ((openInclusion_isOpenEmbedding V).functor.obj W.unop)))
    apply Submission.Obl.hs304_compact_source_germ_calculus.Poly.ambientCoefficientRestriction_app_isIso
    rintro x ⟨y, hy, rfl⟩
    exact hVC y.property
  haveI : IsIso (forget.map g) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso g forget

local instance closedRestrictionAdditive {X : TopCat.{0}} (V : Opens X) : (coefficientRestriction ℝ V).Additive where
  map_add := by intros; rfl

local instance closedRestrictionExact {X : TopCat.{0}} (V : Opens X) :
    (coefficientRestriction ℝ V).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion V) (openInclusion_isOpenEmbedding V)

local instance closedRestrictionTopologicalAdditive {X : TopCat.{0}} (V : Opens X) :
    (topologicalRestriction ℝ V).Additive where
  map_add := by intros; rfl

local instance closedRestrictionSourceAdditive {X Y : TopCat.{0}}
    (q : X ⟶ Y) (V : Opens Y) : (sourcePreimageRestriction ℝ q V).Additive where
  map_add := by intros; rfl

/-- The fixed derived restriction also inverts this actual coefficient map. -/
theorem derived_coefficient_restrict_isIso {X : TopCat.{0}} (C : Set X)
    (V : Opens X) (hVC : (V : Set X) ⊆ C) :
    IsIso ((derivedPullback (R := ℝ) (openInclusion V)).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
        (ambientCoefficientRestriction C))) := by
  letI : HasDerivedCategory (X.Sheaf (ModuleCat.{0} ℝ)) := derivedChoice X
  letI : HasDerivedCategory ((TopCat.of V).Sheaf (ModuleCat.{0} ℝ)) :=
    derivedChoice (TopCat.of V)
  let f := (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
    (ambientCoefficientRestriction C)
  let R : Ambient X ⥤ Ambient (TopCat.of V) := (coefficientRestriction ℝ V).rightDerivedFunctorPlus
  letI : (coefficientRestriction ℝ V).Additive := ⟨by intros; rfl⟩
  letI : (coefficientRestriction ℝ V).PreservesHomology :=
    openRestriction_exact ℝ (openInclusion V) (openInclusion_isOpenEmbedding V)
  letI := coefficient_restrict_isIso C V hVC
  have hf : IsIso (R.map f) :=
    Submission.Obl.hs304_compact_source_germ_calculus.Poly.exactDerived_single_map_isIso (C := RealSheaf X) (D := RealSheaf (TopCat.of V))
      (coefficientRestriction ℝ V) (ambientCoefficientRestriction C) 0
  exact (NatIso.isIso_map_iff
    (derivedOpenRestrictionPullbackIso ℝ (openInclusion V)
      (openInclusion_isOpenEmbedding V)) f).mp hf

/-- The actual constant-complex restriction map to a closed subspace. -/
def closedConstantRestriction {X : TopCat.{0}} [T2Space X] (C : Set X)
    (hC : IsClosed C) : realConstantComplex X ⟶
      (derivedPush (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of C ⟶ X)).obj
        (realConstantComplex (TopCat.of C)) :=
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
    (realConstantLCIso X).hom ≫
  (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
    (ambientCoefficientRestriction C) ≫ (closedSubsetConstantIso C hC).inv

/-- The sectionwise derived restriction inverts the closed-source map. -/
theorem closedConstantRestriction_topological_isIso_on {X : TopCat.{0}} [T2Space X]
    (C : Set X) (hC : IsClosed C) (V : Opens X) (hVC : (V : Set X) ⊆ C) :
    IsIso ((topologicalRestriction ℝ V).rightDerivedFunctorPlus.map
      (closedConstantRestriction C hC)) := by
  letI : (coefficientRestriction ℝ V).Additive := ⟨by intros; rfl⟩
  letI : (coefficientRestriction ℝ V).PreservesHomology :=
    openRestriction_exact ℝ (openInclusion V) (openInclusion_isOpenEmbedding V)
  letI := coefficient_restrict_isIso C V hVC
  haveI : IsIso ((topologicalRestriction ℝ V).rightDerivedFunctorPlus.map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
        (ambientCoefficientRestriction C))) :=
    Submission.Obl.hs304_compact_source_germ_calculus.Poly.exactDerived_single_map_isIso
      (C := RealSheaf X) (D := RealSheaf (TopCat.of V))
      (coefficientRestriction ℝ V) (ambientCoefficientRestriction C) 0
  dsimp only [closedConstantRestriction]
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- This source restriction map is invertible over every open inside the closed set. -/
theorem closedConstantRestriction_isIso_on {X : TopCat.{0}} [T2Space X]
    (C : Set X) (hC : IsClosed C) (V : Opens X) (hVC : (V : Set X) ⊆ C) :
    IsIso ((derivedPullback (R := ℝ) (openInclusion V)).map
      (closedConstantRestriction C hC)) := by
  letI := derived_coefficient_restrict_isIso C V hVC
  dsimp only [closedConstantRestriction]
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Open base change transports closed-source restriction to the target open. -/
theorem closedConstantRestriction_push_isIso_on {X Y : TopCat.{0}} [T2Space X]
    (q : X ⟶ Y) (C : Set X) (hC : IsClosed C) (V : Opens Y)
    (hVC : q ⁻¹' (V : Set Y) ⊆ C) :
    IsIso ((derivedPullback (R := ℝ) (openInclusion V)).map
      ((derivedPush q).map (closedConstantRestriction C hC))) := by
  let P : Opens X := (Opens.map q).obj V
  haveI : IsIso ((sourcePreimageRestriction ℝ q V).rightDerivedFunctorPlus.map
      (closedConstantRestriction C hC)) := by
    change IsIso ((topologicalRestriction ℝ P).rightDerivedFunctorPlus.map
      (closedConstantRestriction C hC))
    exact closedConstantRestriction_topological_isIso_on C hC P hVC
  have ht := Submission.Obl.hs304_compact_source_germ_calculus.Poly.derivedPush_isIso_on_open_of_source
    q V (closedConstantRestriction C hC)
  exact (NatIso.isIso_map_iff
    (derivedOpenRestrictionPullbackIso ℝ (openInclusion V)
      (openInclusion_isOpenEmbedding V)) ((derivedPush q).map (closedConstantRestriction C hC))).mp ht

end
end Submission.Obl.hs304_open_support_witt_image
