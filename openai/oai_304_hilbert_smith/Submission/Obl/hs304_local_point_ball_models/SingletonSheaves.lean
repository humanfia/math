import Submission.Obl.hs304_local_point_ball_models.PointCohomology
import Submission.Lib.HS304MiddleDuality.CoefficientStalks
import Submission.Lib.HS304SheafCharacters.SheafStalkEpi

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Classical Submission.Lib.HS304SheafCharacters

noncomputable section

/-- On a singleton the actual stalk/skyscraper unit is an isomorphism of sheaves. -/
def singletonSheafSkyscraperIso (X : TopCat.{0}) [Subsingleton X]
    (z : X) (F : RealSheaf X) :
    F ≅ (skyscraperSheafFunctor z).obj (sheafStalk X F z) := by
  let η := (stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} ℝ) z).unit.app F
  have hη (U : (Opens X)ᵒᵖ) : IsIso (η.hom.app U) := by
    by_cases hz : z ∈ U.unop
    · have hU : U = op ⊤ := by
        apply Opposite.unop_injective
        apply top_unique
        intro y _
        simpa only [Subsingleton.elim y z] using hz
      subst U
      have hg : IsIso (TopCat.Presheaf.germ F.obj ⊤ z trivial) :=
        (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.subsingletonGlobalSectionsStalkIso
          F.obj z).isIso_hom
      change IsIso (((StalkSkyscraperPresheafAdjunctionAuxs.unit z).app F.obj).app (op ⊤))
      simp only [StalkSkyscraperPresheafAdjunctionAuxs.unit_app,
        StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf_app,
        dite_eq_left (show z ∈ (⊤ : Opens X) from trivial)]
      change IsIso (TopCat.Presheaf.germ F.obj ⊤ z trivial ≫ 𝟙 _ ≫ eqToHom _)
      letI := hg
      infer_instance
    · have hU : U = op ⊥ := by
        apply Opposite.unop_injective
        apply le_bot_iff.mp
        intro y hy
        exact (hz (by simpa only [Subsingleton.elim y z] using hy)).elim
      subst U
      exact isIso_of_isTerminal (TopCat.Sheaf.isTerminalOfEmpty F)
        (TopCat.Sheaf.isTerminalOfEmpty ((skyscraperSheafFunctor z).obj (sheafStalk X F z))) _
  letI : ∀ U : (Opens X)ᵒᵖ, IsIso (η.hom.app U) := hη
  letI : IsIso η.hom := NatIso.isIso_of_isIso_app η.hom
  letI : IsIso ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X).map η) := by
    change IsIso η.hom
    infer_instance
  letI : IsIso η := isIso_of_fully_faithful (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X) η
  exact asIso η

/-- An arbitrary isomorphism of the sole stalk lifts to an actual sheaf isomorphism. -/
def singletonSheafIsoOfStalkIso (X : TopCat.{0}) [Subsingleton X] (z : X)
    (F G : RealSheaf X) (e : sheafStalk X F z ≅ sheafStalk X G z) : F ≅ G :=
  singletonSheafSkyscraperIso X z F ≪≫ (skyscraperSheafFunctor z).mapIso e ≪≫
    (singletonSheafSkyscraperIso X z G).symm

/-- Vanishing of the sole stalk makes a sheaf zero. -/
theorem singletonSheaf_isZero_of_stalk (X : TopCat.{0}) [Subsingleton X] (z : X)
    (F : RealSheaf X) (hF : IsZero (sheafStalk X F z)) : IsZero F := by
  apply (IsZero.iff_id_eq_zero F).mpr
  apply Submission.Lib.HS304SheafCharacters.moduleSheaf_hom_ext_stalks
  intro y
  have hy : y = z := Subsingleton.elim _ _
  subst y
  change IsZero ((Submission.Lib.HS304SheafCharacters.sheafStalk z).obj F) at hF
  simpa only [CategoryTheory.Functor.map_id, Functor.map_zero] using hF.eq_of_src (𝟙 _) 0

/-- A real line sole stalk identifies a sheaf with the actual constant sheaf. -/
def singletonSheafConstantIsoOfStalkLine (X : TopCat.{0}) [Subsingleton X] (z : X)
    (F : RealSheaf X) (e : sheafStalk X F z ≃ₗ[ℝ] ℝ) : F ≅ realConstant X :=
  singletonSheafIsoOfStalkIso X z F (realConstant X)
    (e.toModuleIso ≪≫
      ((Submission.Lib.HS304MiddleDuality.constantCoefficientSheafStalkIso X z).app
        (ModuleCat.of ℝ ℝ)).symm)

end

end Submission.Obl.hs304_local_point_ball_models
