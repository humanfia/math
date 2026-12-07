import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_h_homology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits LightCondensed.Solid

/-- The exact derived inclusion preserves the nonnegative aisles. -/
theorem derivedInclusion_isGE (Y : DSolid) (n : ℤ) [Y.IsGE n] :
    (derivedInclusion.obj Y).IsGE n := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  apply (LightCondensed.isSolid.ι.map_isZero (DerivedCategory.isZero_of_isGE Y n i hi)).of_iso
  exact (Submission.Obl.dsol_h_homology.exactFunctorHomologyIso
    LightCondensed.isSolid.ι Y i).symm

/-- The exact derived inclusion also preserves the nonpositive aisles. -/
theorem derivedInclusion_isLE (Y : DSolid) (n : ℤ) [Y.IsLE n] :
    (derivedInclusion.obj Y).IsLE n := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  apply (LightCondensed.isSolid.ι.map_isZero (DerivedCategory.isZero_of_isLE Y n i hi)).of_iso
  exact (Submission.Obl.dsol_h_homology.exactFunctorHomologyIso
    LightCondensed.isSolid.ι Y i).symm

/-- Any left adjoint to the derived inclusion is right t-exact. -/
theorem leftAdjoint_isLE (D : DLightCondAb ⥤ DSolid) (adj : D ⊣ derivedInclusion)
    (X : DLightCondAb) (n : ℤ) [X.IsLE n] : (D.obj X).IsLE n := by
  letI : D.Additive := adj.left_adjoint_additive
  apply (DerivedCategory.TStructure.t.isLE_iff_orthogonal n (n + 1) rfl _).mpr
  intro Y f hY
  have : Y.IsGE (n + 1) := hY
  have : (derivedInclusion.obj Y).IsGE (n + 1) := derivedInclusion_isGE Y (n + 1)
  apply (adj.homAddEquiv X Y).injective
  rw [map_zero]
  exact (DerivedCategory.TStructure.t (C := LightCondAb)).zero_of_isLE_of_isGE
    ((adj.homAddEquiv X Y) f) n (n + 1) (by lia) inferInstance inferInstance

/-- Positive cohomology of the derived solidification of a heart object vanishes. -/
theorem isZero_solidifiedSingle_positive (D : DLightCondAb ⥤ DSolid)
    (adj : D ⊣ derivedInclusion) (M : LightCondAb) (k : ℤ) (hk : 0 < k) :
    IsZero ((DerivedCategory.homologyFunctor LightCondAb k).obj
      (derivedInclusion.obj (D.obj ((DerivedCategory.singleFunctor LightCondAb 0).obj M)))) := by
  have : (D.obj ((DerivedCategory.singleFunctor LightCondAb 0).obj M)).IsLE 0 :=
    leftAdjoint_isLE D adj _ 0
  have : (derivedInclusion.obj
      (D.obj ((DerivedCategory.singleFunctor LightCondAb 0).obj M))).IsLE 0 :=
    derivedInclusion_isLE _ 0
  exact DerivedCategory.isZero_of_isLE _ 0 k hk

/-- In positive degrees the homology functor of a solidified heart object is zero,
and therefore preserves every small colimit. -/
theorem solidifiedSingleHomology_preservesColimits_positive
    (D : DLightCondAb ⥤ DSolid) (adj : D ⊣ derivedInclusion) (k : ℤ) (hk : 0 < k) :
    PreservesColimitsOfSize.{0,0}
      ((DerivedCategory.singleFunctor LightCondAb 0) ⋙ D ⋙ derivedInclusion ⋙
        DerivedCategory.homologyFunctor LightCondAb k) := by
  let F := (DerivedCategory.singleFunctor LightCondAb 0) ⋙ D ⋙ derivedInclusion ⋙
    DerivedCategory.homologyFunctor LightCondAb k
  apply F.preservesColimitsOfSize_of_isZero
  exact (Functor.isZero_iff F).mpr (fun M => isZero_solidifiedSingle_positive D adj M k hk)

end Submission.Obl.dsol_m_cw_extension_from_finite
