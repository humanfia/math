import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush
import Submission.Lib.HS304MiddleDuality.CoefficientStalks
import Submission.Lib.HS304SheafCharacters.SheafStalkEpi
import Submission.Obl.hs304_compact_source_germ_calculus.Extension

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_closed_point_costalk_localization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Classical Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance localizationDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

abbrev stalk (X : TopCat.{0}) (z : X) : RealSheaf X ⥤ ModuleCat.{0} ℝ :=
  TopCat.Sheaf.forget (ModuleCat ℝ) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) z

/-- The canonical germ map to the skyscraper with the constant stalk as coefficient. -/
abbrev pointQuotient (X : TopCat.{0}) (z : X) :=
  (stalkSkyscraperSheafAdjunction (C := ModuleCat ℝ) z).unit.app (realConstant X)

lemma pointQuotient_stalk_iso (X : TopCat.{0}) (z : X) :
    IsIso ((stalk X z).map (pointQuotient X z)) := by
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat ℝ) z
  have : IsIso (adj.counit.app ((stalk X z).obj (realConstant X))) := by
    change IsIso (skyscraperPresheafStalkOfSpecializes z _ specializes_rfl).hom
    infer_instance
  have : IsIso ((stalk X z).map (pointQuotient X z) ≫
      adj.counit.app ((stalk X z).obj (realConstant X))) := by
    have h : (stalk X z).map (pointQuotient X z) ≫
        adj.counit.app ((stalk X z).obj (realConstant X)) = 𝟙 _ :=
      adj.left_triangle_components (realConstant X)
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (adj.counit.app _)

lemma skyscraper_stalk_zero {X : TopCat.{0}} [T1Space X] (z x : X)
    (hx : x ≠ z) (V : ModuleCat.{0} ℝ) :
    IsZero ((stalk X x).obj ((skyscraperSheafFunctor z).obj V)) := by
  have h : ¬ z ⤳ x := by simpa only [specializes_iff_eq] using hx.symm
  exact IsZero.of_iso terminalIsTerminal.isZero
    (skyscraperPresheafStalkOfNotSpecializes z V h)

lemma pointQuotient_epi (X : TopCat.{0}) [T1Space X] (z : X) :
    Epi (pointQuotient X z) := by
  apply Submission.Lib.HS304SheafCharacters.moduleSheaf_epi_of_stalk_epi
  intro x
  by_cases hx : x = z
  · subst x
    change Epi ((stalk X z).map (pointQuotient X z))
    have := pointQuotient_stalk_iso X z
    exact (⟨inv _, IsIso.inv_hom_id _⟩ : SplitEpi _).epi
  · exact (skyscraper_stalk_zero z x hx _).epi _

/-- The sheaf of constant sections whose germ at the closed point is zero. -/
abbrev pointKernel (X : TopCat.{0}) (z : X) : RealSheaf X := kernel (pointQuotient X z)

lemma pointKernel_stalk_zero (X : TopCat.{0}) (z : X) :
    IsZero ((stalk X z).obj (pointKernel X z)) := by
  have := pointQuotient_stalk_iso X z
  have h : (stalk X z).map (kernel.ι (pointQuotient X z)) = 0 := by
    apply (cancel_mono ((stalk X z).map (pointQuotient X z))).1
    rw [← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]
  exact IsZero.of_mono_eq_zero _ h

/-- A zero ordinary stalk gives zero stalks in all degrees of the single complex. -/
lemma single_stalk_zero {X : TopCat.{0}} (F : RealSheaf X) (z : X)
    (h : IsZero ((stalk X z).obj F)) (r : ℤ) :
    Submission.Obl.hs304_compact_source_germ_calculus.StalkZero X
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj F) z r := by
  change IsZero ((stalk X z).obj
    ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).obj _))
  by_cases hr : r = 0
  · subst r
    exact h.of_iso ((stalk X z).mapIso
      ((Submission.Lib.HS304MiddleDuality.plusSingleMiddleIso X).app F))
  · apply (stalk X z).map_isZero
    rcases lt_or_gt_of_ne hr with hr | hr
    · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 r hr
    · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 r hr

/-- The actual derived point image is the single complex of the quotient sheaf. -/
def pointImageIso (X : TopCat.{0}) [T2Space X] (z : X) :
    (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
        (realConstantComplex TestSpace.point.top) ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
        ((skyscraperSheafFunctor z).obj ((stalk X z).obj (realConstant X))) := by
  letI := Submission.Obl.hs304_local_dual_stalk_costalk_zero.pointPushPointSubsingleton
  letI := Submission.Obl.hs304_local_dual_stalk_costalk_zero.pointPushPointCompact
  letI := Submission.Obl.hs304_local_dual_stalk_costalk_zero.pointPushTestT2 TestSpace.point
  exact Submission.Obl.hs304_local_dual_stalk_costalk_zero.singletonDerivedConstantPushIso
      TestSpace.point.top X ⟨0, rfl⟩ z 0 ≪≫
    (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).mapIso
      ((skyscraperSheafFunctor z).mapIso
        ((Submission.Lib.HS304MiddleDuality.constantCoefficientSheafStalkIso X z).app
          (ModuleCat.of ℝ ℝ)).symm)

end
end Submission.Obl.hs304_closed_point_costalk_localization
