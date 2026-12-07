import Submission.Obl.dsol_m_cw_extension_from_finite.DegreeZero
import Submission.Obl.dsol_m_cw_extension_from_finite.ExactHomology
import Submission.Seed.LeanCondensed.Projects.LightSolid

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits Functor LightCondensed.Solid

/-- The comparison with solid degree-zero homology is natural in the heart input. -/
def solidifiedSingleHomologyZeroAmbientIso (D : DLightCondAb ⥤ DSolid) :
    (DerivedCategory.singleFunctor LightCondAb 0) ⋙ D ⋙ derivedInclusion ⋙
        DerivedCategory.homologyFunctor LightCondAb 0 ≅
      solidifiedSingleHomologyZero D ⋙ LightCondensed.isSolid.ι :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerLeft _ (exactDerivedHomologyIso LightCondensed.isSolid.ι 0) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (Functor.associator _ _ _) LightCondensed.isSolid.ι

/-- In degree zero, derived solidification preserves all small colimits. -/
theorem solidifiedSingleHomology_preservesColimits_zero
    (D : DLightCondAb ⥤ DSolid) (adj : D ⊣ derivedInclusion) :
    PreservesColimitsOfSize.{0,0}
      ((DerivedCategory.singleFunctor LightCondAb 0) ⋙ D ⋙ derivedInclusion ⋙
        DerivedCategory.homologyFunctor LightCondAb 0) := by
  letI : PreservesColimitsOfSize.{0,0} (solidifiedSingleHomologyZero D) :=
    (degreeZeroAdjunction D adj).leftAdjoint_preservesColimits
  exact preservesColimits_of_natIso (solidifiedSingleHomologyZeroAmbientIso D).symm

end Submission.Obl.dsol_m_cw_extension_from_finite
