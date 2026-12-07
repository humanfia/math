import Submission.Obl.hs304_compact_cylinder_neutral.InteriorGlobalSections
import Submission.Obl.hs304_open_core_image_duality.AmbientSupport.PointStalks

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_semialgebraic_sphere_duality

local instance pushPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

/-- A sheaf with no global sections has zero ordinary direct image to the
actual specified point; the comparison with point stalks is the accepted one. -/
theorem pushToPoint_isZero_of_global_isZero {X : TopCat.{0}}
    (q : X ⟶ TestSpace.point.top) (H : RealSheaf X)
    (hH : IsZero (H.obj.obj (op ⊤))) :
    IsZero ((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).obj H) := by
  let G := (TopCat.Sheaf.pushforward (ModuleCat ℝ) q).obj H
  have hg : IsZero (G.obj.obj (op ⊤)) := by
    change IsZero (H.obj.obj (op ((Opens.map q).obj ⊤)))
    have htop : (Opens.map q).obj ⊤ = ⊤ := by ext x; rfl
    rw [htop]
    exact hH
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero G).mpr
  intro z
  exact hg.of_iso
    (Submission.Obl.hs304_open_core_image_duality.AmbientSupport.subsingletonGlobalSectionsStalkIso
      G.obj z).symm

/-- The ordinary direct image of a relative interior coefficient sheaf to
one point vanishes on a preconnected source with nonempty boundary. -/
theorem interiorIdentification_pushToPoint_isZero {X : TopCat.{0}} [PreconnectedSpace X]
    (q : X ⟶ TestSpace.point.top) {I : Opens X} {H : RealSheaf X}
    (D : InteriorIdentification X I H) (z : X) (hz : z ∉ I) :
    IsZero ((TopCat.Sheaf.pushforward (ModuleCat ℝ) q).obj H) :=
  pushToPoint_isZero_of_global_isZero q H (interiorIdentification_global_isZero D z hz)

end Submission.Obl.hs304_compact_cylinder_neutral
