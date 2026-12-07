import Submission.Obl.hs304_local_point_ball_models.ProjectiveHom
import Submission.Obl.hs304_local_point_ball_models.PointPush
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PointStalks
import Mathlib.Algebra.Category.ModuleCat.Projective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_ball_models

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Classical Submission.Lib.HS304SheafCharacters

noncomputable section

local instance pointCohomDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pointCohomAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X

/-- Constant sheaves of projectives on a singleton are projective sheaves. -/
theorem singletonConstantSheaf_projective {K : Type} [Field K]
    (X : TopCat.{0}) [Subsingleton X] (z : X) (V : ModuleCat.{0} K) [Projective V] :
    Projective ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj V) := by
  letI := Submission.Obl.hs304_open_core_image_duality.AmbientSupport.subsingletonGlobalSections_preservesColimits
    (K := K) z
  haveI : ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj
      (op ⊤)).PreservesEpimorphisms := by
    change (Submission.Lib.HS304SheafCharacters.moduleSheafGlobalSections
      (K := K) X).PreservesEpimorphisms
    infer_instance
  exact (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} K)
    isTerminalTop).map_projective V inferInstance

/-- The actual real constant sheaf on the pinned point is projective. -/
theorem pointRealConstant_projective : Projective (realConstant TestSpace.point.top) := by
  letI := pointPushPointSubsingleton
  exact singletonConstantSheaf_projective TestSpace.point.top ⟨0, rfl⟩ (ModuleCat.of ℝ ℝ)

/-- Maps from the coefficient-one constant sheaf are actual global sections, linearly. -/
def constantHomSectionsLinearEquiv (X : TopCat.{0}) (F : RealSheaf X) :
    (realConstant X ⟶ F) ≃ₗ[ℝ] F.obj.obj (op ⊤) := by
  let Γ : RealSheaf X ⥤ ModuleCat.{0} ℝ :=
    (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).obj (op ⊤)
  letI : Γ.Additive := by
    change (Submission.Lib.HS304SheafCharacters.moduleSheafGlobalSections
      (K := ℝ) X).Additive
    infer_instance
  letI : Γ.Linear ℝ := by
    constructor
    intro A B f r
    rfl
  let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)
    isTerminalTop
  let e : (realConstant X ⟶ F) ≃ₗ[ℝ] (ModuleCat.of ℝ ℝ ⟶ Γ.obj F) :=
    { toEquiv := adj.homEquiv (ModuleCat.of ℝ ℝ) F
      map_add' f g := by
        change adj.unit.app (ModuleCat.of ℝ ℝ) ≫ Γ.map (f + g) =
          adj.unit.app (ModuleCat.of ℝ ℝ) ≫ Γ.map f +
            adj.unit.app (ModuleCat.of ℝ ℝ) ≫ Γ.map g
        rw [Functor.map_add, Preadditive.comp_add]
      map_smul' r f := by
        change _ ≫ Γ.map (r • f) = r • (_ ≫ Γ.map f)
        rw [Functor.map_smul, Linear.comp_smul] }
  exact e.trans ((ModuleCat.homLinearEquiv (S := ℝ)).trans
    (LinearMap.ringLmapEquivSelf ℝ ℝ (Γ.obj F)))

/-- Maps from a point constant single recover the actual cohomology stalk vector space. -/
def pointCohomologyHomLinearEquiv (A : Ambient TestSpace.point.top) (q : ℤ) :
    ((DerivedCategory.Plus.singleFunctor (RealSheaf TestSpace.point.top) q).obj
      (realConstant TestSpace.point.top) ⟶ A) ≃ₗ[ℝ]
      sheafStalk TestSpace.point.top (cohomologySheaf TestSpace.point.top A q) ⟨0, rfl⟩ := by
  letI := pointPushPointSubsingleton
  letI := pointRealConstant_projective
  let F := cohomologySheaf TestSpace.point.top A q
  let e := (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.subsingletonGlobalSectionsStalkNatIso
    (K := ℝ) (Z := TestSpace.point.top) ⟨0, rfl⟩).app F
  exact (plusProjectiveHomLinearEquiv ℝ A q (realConstant TestSpace.point.top)).trans
    ((constantHomSectionsLinearEquiv TestSpace.point.top F).trans e.toLinearEquiv)

end

end Submission.Obl.hs304_local_point_ball_models
