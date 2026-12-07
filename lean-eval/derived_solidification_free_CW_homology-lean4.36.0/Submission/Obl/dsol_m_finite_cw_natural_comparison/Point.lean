import Submission.Obl.dsol_m_finite_cw_natural_comparison.Models
import Submission.Obl.dsol_m_finite_cw_natural_comparison.ProjectiveComparison
import Submission.Seed.LeanCondensed.Projects.SolidProjectiveGenerator.TensorDescent

/-! The comparison coefficient at a point is the discrete integral object. -/

noncomputable section

open CategoryTheory LightCondensed MonoidalCategory
open LightCondensed.Solid.ProjectiveGeneratorProof

namespace Submission.Obl.dsol_m_finite_cw_natural_comparison

abbrev integerSolid : LightCondensed.Solid :=
  LightCondensed.Solid.solidInteger

theorem integerSolid_projective : Projective integerSolid :=
  isSolid.ι.projective_of_map_projective tensorUnit_projective

def freePointIsoInteger :
    LightCondensed.Solid.freeLightCondAbOfTop point ≅ isSolid.ι.obj integerSolid :=
  (free ℤ).mapIso
    (lightProfiniteToLightCondSetIsoTopCatToLightCondSet.app (LightProfinite.of PUnit.{1})).symm ≪≫
    freePointIsoUnit

def pointInclusionIso :
    (DerivedCategory.singleFunctor LightCondAb 0).obj
      (LightCondensed.Solid.freeLightCondAbOfTop point) ≅
        LightCondensed.Solid.derivedInclusion.obj
          ((DerivedCategory.singleFunctor LightCondensed.Solid 0).obj integerSolid) :=
  (DerivedCategory.singleFunctor LightCondAb 0).mapIso freePointIsoInteger ≪≫
    ((isSolid.ι.mapDerivedCategorySingleFunctor 0).app integerSolid).symm

theorem integer_counit_isIso
    (D : LightCondensed.Solid.DLightCondAb ⥤ LightCondensed.Solid.DSolid)
    (adj : D ⊣ LightCondensed.Solid.derivedInclusion) :
    IsIso (adj.counit.app
      ((DerivedCategory.singleFunctor LightCondensed.Solid 0).obj integerSolid)) := by
  have := integerSolid_projective
  have : Projective (isSolid.ι.obj integerSolid) := tensorUnit_projective
  exact counit_isIso_single_of_projective isSolid.ι D adj integerSolid 0

/-- A canonical coefficient isomorphism, obtained from the derived adjunction. -/
def derivedFreePointIso
    (D : LightCondensed.Solid.DLightCondAb ⥤ LightCondensed.Solid.DSolid)
    (adj : D ⊣ LightCondensed.Solid.derivedInclusion) :
    (derivedFreeFunctor D).obj point ≅
      (DerivedCategory.singleFunctor LightCondensed.Solid 0).obj integerSolid := by
  have := integer_counit_isIso D adj
  exact D.mapIso pointInclusionIso ≪≫ asIso (adj.counit.app _)

def includedDerivedFreePointIso
    (D : LightCondensed.Solid.DLightCondAb ⥤ LightCondensed.Solid.DSolid)
    (adj : D ⊣ LightCondensed.Solid.derivedInclusion) :
    (includedDerivedFreeFunctor D).obj point ≅
      (DerivedCategory.singleFunctor LightCondAb 0).obj (𝟙_ LightCondAb) :=
  LightCondensed.Solid.derivedInclusion.mapIso (derivedFreePointIso D adj) ≪≫
    (isSolid.ι.mapDerivedCategorySingleFunctor 0).app integerSolid

end Submission.Obl.dsol_m_finite_cw_natural_comparison
