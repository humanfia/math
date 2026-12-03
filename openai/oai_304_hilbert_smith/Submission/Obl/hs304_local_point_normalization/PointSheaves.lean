import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PointStalks
import Submission.Obl.hs304_verdier_sphere_line.ConstantSheaf
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush

/-! The actual constant real sheaf on a point is a projective generator.
Point sheaves are reconstructed from their actual global sections using the
stalk/skyscraper adjunction and the accepted singleton global-stalk comparison. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304SheafCharacters (moduleSheafGlobalSections)

noncomputable section

local instance pointSheavesLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) :=
  realSheafLinear X

/-- Maps from the constant real line are actual global sections, linearly. -/
def constantHomSectionsLinearEquiv (X : TopCat.{0}) (F : RealSheaf X) :
    (realConstant X ⟶ F) ≃ₗ[ℝ] F.obj.obj (op ⊤) :=
  (Linear.homCongr ℝ (Submission.Obl.hs304_verdier_sphere_line.realConstantIsoLC X)
    (Iso.refl F)).trans
    (LinearEquiv.ofBijective
      ({ toFun := Submission.Obl.hs304_verdier_sphere_line.evalOne
         map_add' := by intros; rfl
         map_smul' := Submission.Obl.hs304_verdier_sphere_line.evalOne_smul } :
        (Submission.Obl.hs304_verdier_sphere_line.lcSheaf X ⟶ F) →ₗ[ℝ]
          F.obj.obj (op ⊤))
      ⟨fun _ _ h => Submission.Obl.hs304_verdier_sphere_line.evalOne_injective h,
        Submission.Obl.hs304_verdier_sphere_line.evalOne_surjective F⟩)

/-- The real constant on any inhabited one-point space is projective. -/
theorem singletonConstant_projective (P : TopCat.{0}) [Subsingleton P] (p : P) :
    Projective (realConstant P) := by
  let G := (sheafSections (Opens.grothendieckTopology P) (ModuleCat.{0} ℝ)).obj (op ⊤)
  haveI : PreservesColimitsOfSize.{0, 0} G :=
    Submission.Obl.hs304_open_core_image_duality.AmbientSupport.subsingletonGlobalSections_preservesColimits (K := ℝ) p
  exact (constantSheafAdj (Opens.grothendieckTopology P) (ModuleCat.{0} ℝ)
    (isTerminalTop (α := Opens P))).map_projective (ModuleCat.of ℝ ℝ) inferInstance

/-- On a one-point space the unit of the stalk/skyscraper adjunction is an isomorphism. -/
def singletonSheafSkyscraperIso (P : TopCat.{0}) [Subsingleton P] (p : P)
    (F : RealSheaf P) :
    F ≅ (skyscraperSheafFunctor p).obj (sheafStalk P F p) := by
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} ℝ) p
  haveI : IsIso (adj.counit.app (((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) P) ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) p).obj F)) := by
    change IsIso (skyscraperPresheafStalkOfSpecializes p (sheafStalk P F p) specializes_rfl).hom
    infer_instance
  have hunit : IsIso (((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) P) ⋙
      TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) p).map (adj.unit.app F)) :=
    IsIso.of_isIso_fac_right (adj.left_triangle_components F)
  haveI (x : P) : IsIso ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x).map
      (adj.unit.app F).hom) := by
    have hx : x = p := Subsingleton.elim _ _
    subst x
    exact hunit
  haveI : IsIso (adj.unit.app F) := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _
  exact asIso (adj.unit.app F)

/-- On a point a sheaf is the skyscraper of its global sections. -/
def singletonSheafSectionsIso (P : TopCat.{0}) [Subsingleton P] (p : P)
    (F : RealSheaf P) :
    F ≅ (skyscraperSheafFunctor p).obj (F.obj.obj (op ⊤)) :=
  singletonSheafSkyscraperIso P p F ≪≫
    (skyscraperSheafFunctor p).mapIso
      (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.subsingletonGlobalSectionsStalkIso F.obj p).symm

/-- Global sections detect zero sheaves on a point. -/
theorem singletonSheaf_isZero_of_sections (P : TopCat.{0}) [Subsingleton P] (_p : P)
    (F : RealSheaf P) [Subsingleton (F.obj.obj (op ⊤))] : IsZero F := by
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F).mpr
  intro x
  exact (ModuleCat.isZero_iff_subsingleton.mpr inferInstance).of_iso
    (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.subsingletonGlobalSectionsStalkIso F.obj x).symm

/-- The sections of the actual real constant on a point are the scalar line. -/
def singletonConstantSectionsIso (P : TopCat.{0}) [Subsingleton P] (p : P) :
    (realConstant P).obj.obj (op ⊤) ≅ ModuleCat.of ℝ ℝ :=
  ((TopCat.Sheaf.forget (ModuleCat ℝ) P ⋙
      (evaluation (Opens P)ᵒᵖ (ModuleCat ℝ)).obj (op ⊤)).mapIso
        (Submission.Obl.hs304_verdier_sphere_line.realConstantIsoLC P)) ≪≫
    (Submission.Obl.hs304_local_dual_stalk_costalk_zero.singletonLocallyConstantEquiv
      (⊤ : Opens P) ⟨p, trivial⟩).toModuleIso

/-- An actual line of sections reconstructs the actual constant real sheaf on a point. -/
def singletonSheafConstantIso (P : TopCat.{0}) [Subsingleton P] (p : P)
    (F : RealSheaf P) (e : F.obj.obj (op ⊤) ≃ₗ[ℝ] ℝ) : F ≅ realConstant P :=
  singletonSheafSectionsIso P p F ≪≫
    (skyscraperSheafFunctor p).mapIso
      (e.toModuleIso ≪≫ (singletonConstantSectionsIso P p).symm) ≪≫
    (singletonSheafSectionsIso P p (realConstant P)).symm

end
end Submission.Obl.hs304_local_point_normalization
