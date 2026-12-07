import Submission.Obl.hs304_compact_cylinder_neutral.DerivedLowerBounds
import Submission.Obl.hs304_compact_cylinder_neutral.PushToPointZero
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves
import Mathlib.Topology.Sheaves.Abelian

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_compact_source_bounded
open Submission.Obl.hs304_open_core_image_duality.AmbientSupport
open scoped Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304SheafCharacters

noncomputable section

local instance pointImageCohomologyDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pointImageCohomologySubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

/-- Global primitives in an actual injective resolution give vanishing of
the actual derived direct image to the specified one-point test space. -/
theorem pointPush_single_cohomology_zero_of_primitives {X : TopCat.{0}}
    (q : X ⟶ TestSpace.point.top) (A : RealSheaf X) (I : InjectiveResolution A)
    (r : ℤ)
    (h : ∀ s : (I.cochainComplex.X r).obj.obj (op ⊤),
      (I.cochainComplex.d r (r + 1)).hom.app (op ⊤) s = 0 →
      ∃ u : (I.cochainComplex.X (r - 1)).obj.obj (op ⊤),
        (I.cochainComplex.d (r - 1) r).hom.app (op ⊤) u = s) :
    IsZero (cohomologySheaf TestSpace.point.top
      ((derivedPush q).obj ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj A)) r) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  let L : CochainComplex (RealSheaf TestSpace.point.top) ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.cochainComplex
  have hL : L.ExactAt r := by
    rw [HomologicalComplex.exactAt_iff' L (r - 1) r (r + 1) (by simp) (by simp)]
    let S := L.sc' (r - 1) r (r + 1)
    apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mpr
    intro z
    have hG : (S.map (moduleSheafGlobalSections (K := ℝ) TestSpace.point.top)).Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro s hs
      exact h s hs
    exact ShortComplex.exact_of_iso
      (S.mapNatIso (subsingletonGlobalSectionsStalkNatIso (K := ℝ) z)) hG
  exact hL.isZero_homology.of_iso (derivedSingleHomologyIso F A I r)

end
end Submission.Obl.hs304_compact_cylinder_neutral
