-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/OpenRestrictionZero.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.ExactDerivedZero
import Submission.Lib.HS304TestTopology.DerivedOpenBaseChange
import Submission.Lib.HS304SheafWitt.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

local instance openRestrictionZeroDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance openRestrictionZeroAdditive {X : TopCat.{0}} (U : Opens X) :
    (topologicalRestriction ℝ U).Additive where
  map_add := by intros; rfl

/-- Ordinary naive open restriction has the same stalk at an included point. -/
def openRestrictionStalkIso (X : TopCat.{0}) (U : Opens X) (F : RealSheaf X) (x : U) :
    sheafStalk X F x.1 ≅ sheafStalk (TopCat.of U) ((topologicalRestriction ℝ U).obj F) x :=
  TopCat.Presheaf.stalkPullbackIso (ModuleCat.{0} ℝ) (openInclusion U) F.obj x ≪≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) (X := TopCat.of U) x).mapIso
      ((openInclusion_isOpenEmbedding U).isOpenMap.pullbackIso.app F.obj)

theorem sheafStalk_isZero_of_openRestriction (X : TopCat.{0}) (U : Opens X) (F : RealSheaf X)
    (hF : IsZero ((topologicalRestriction ℝ U).obj F)) (x : X) (hx : x ∈ U) :
    IsZero (sheafStalk X F x) := by
  let E := TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of U) ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) (⟨x, hx⟩ : U)
  exact (E.map_isZero hF).of_iso (openRestrictionStalkIso X U F ⟨x, hx⟩)

/-- Vanishing of the actual derived restriction implies vanishing of every
cohomology stalk on that open set. -/
theorem cohomologyStalk_isZero_of_derivedRestriction (X : TopCat.{0}) (U : Opens X)
    (A : Ambient X) (hA : IsZero ((topologicalRestriction ℝ U).rightDerivedFunctorPlus.obj A))
    (x : X) (hx : x ∈ U) (r : ℤ) :
    IsZero (sheafStalk X (cohomologySheaf X A r) x) := by
  let R := topologicalRestriction ℝ U
  have : R.PreservesHomology := openRestriction_exact ℝ (openInclusion U)
    (openInclusion_isOpenEmbedding U)
  exact sheafStalk_isZero_of_openRestriction X U (cohomologySheaf X A r)
    (exactDerived_homology_isZero R A r hA) x hx

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
