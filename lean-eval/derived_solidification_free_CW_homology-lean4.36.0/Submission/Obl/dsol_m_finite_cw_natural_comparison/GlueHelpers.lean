import Submission.Lib.CellAttachment
import Submission.Obl.dsol_m_finite_cw_natural_comparison.Point

noncomputable section

namespace Submission.Obl.dsol_m_finite_cw_natural_comparison

open CategoryTheory

/-- The cube hypothesis transfers along the *natural* model identification. -/
theorem cubeInvariant_of_model
    (D : LightCondensed.Solid.DLightCondAb ⥤ LightCondensed.Solid.DSolid)
    (K : TopCat ⥤ CochainComplex LightCondAb ℤ)
    (e : K ⋙ DerivedCategory.Q ≅ includedDerivedFreeFunctor D)
    (h : ∀ n : ℕ, IsIso ((derivedFreeFunctor D).map (projection (cube n)))) :
    Submission.Lib.CellAttachment.CubeInvariant K := by
  intro n
  have hi : IsIso ((includedDerivedFreeFunctor D).map
      (Submission.Lib.CellAttachment.projection (Submission.Lib.CellAttachment.cube n))) :=
    included_cube_projection_isIso D h n
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso LightCondAb _).mp
  exact (NatIso.isIso_map_iff e _).mpr hi

/-- Normalize the strict model using the previously proved projective-point calculation. -/
def modelPointIso
    (D : LightCondensed.Solid.DLightCondAb ⥤ LightCondensed.Solid.DSolid)
    (adj : D ⊣ LightCondensed.Solid.derivedInclusion)
    (K : TopCat ⥤ CochainComplex LightCondAb ℤ)
    (e : K ⋙ DerivedCategory.Q ≅ includedDerivedFreeFunctor D) :
    DerivedCategory.Q.obj (K.obj Submission.Lib.CellAttachment.point) ≅
      (DerivedCategory.singleFunctor LightCondAb 0).obj
        (LightCondensed.Solid.freeLightCondAbOfTop Submission.Lib.CellAttachment.point) :=
  e.app point ≪≫ includedDerivedFreePointIso D adj ≪≫
    (DerivedCategory.singleFunctor LightCondAb 0).mapIso freePointIsoInteger.symm

end Submission.Obl.dsol_m_finite_cw_natural_comparison
