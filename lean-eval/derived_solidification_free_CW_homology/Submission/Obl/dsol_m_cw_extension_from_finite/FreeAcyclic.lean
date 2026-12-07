import Submission.Obl.dsol_d1_free_profinite_corepresentable
import Submission.Obl.dsol_h_homology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits Opposite LightCondensed.Solid
open Submission.Obl.dsol_d1_free_profinite_corepresentable

/-- Derived solidification of a free light profinite object is supported in the heart. -/
theorem solidifiedFree_exists_single (D : DLightCondAb ⥤ DSolid)
    (adj : D ⊣ derivedInclusion) (S : LightProfinite.{0}) :
    ∃ N : LightCondensed.Solid, Nonempty
      (D.obj ((DerivedCategory.singleFunctor LightCondAb 0).obj
        ((LightCondensed.free ℤ).obj S.toCondensed)) ≅
          (DerivedCategory.singleFunctor LightCondensed.Solid 0).obj N) := by
  let hInv : DifferenceInversion := fun T E =>
    difference_derived_hom_bijective ((LightCondensed.free ℤ).obj T.toCondensed) E
  let J := (DerivedCategory.singleFunctor LightCondensed.Solid 0).op ⋙ coyoneda
  let r := (freeDerivedHomRetract hInv S).trans
    (Retract.ofIso sequenceCorepresentableBy.toIso.symm)
  obtain ⟨N, ⟨e⟩⟩ := retract_of_fullyFaithful J r
  let eAdj := (adj.corepresentableBy
    ((DerivedCategory.singleFunctor LightCondAb 0).obj
      ((LightCondensed.free ℤ).obj S.toCondensed))).toIso
  let e' := (Functor.FullyFaithful.ofFullyFaithful (coyoneda (C := DSolid))).preimageIso
    (e ≪≫ eAdj.symm)
  exact ⟨N.unop, ⟨e'.unop⟩⟩

/-- Nonzero homology vanishes on free light profinite objects after derived solidification. -/
theorem isZero_solidifiedFree_homology (D : DLightCondAb ⥤ DSolid)
    (adj : D ⊣ derivedInclusion) (S : LightProfinite.{0}) (k : ℤ) (hk : k ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor LightCondAb k).obj
      (derivedInclusion.obj (D.obj ((DerivedCategory.singleFunctor LightCondAb 0).obj
        ((LightCondensed.free ℤ).obj S.toCondensed))))) := by
  obtain ⟨N, ⟨e⟩⟩ := solidifiedFree_exists_single D adj S
  apply IsZero.of_iso _ ((DerivedCategory.homologyFunctor LightCondAb k).mapIso
    (derivedInclusion.mapIso e))
  apply IsZero.of_iso _
    (Submission.Obl.dsol_h_homology.exactFunctorHomologyIso
      LightCondensed.isSolid.ι ((DerivedCategory.singleFunctor LightCondensed.Solid 0).obj N) k).symm
  apply LightCondensed.isSolid.ι.map_isZero
  by_cases h : k < 0
  · exact DerivedCategory.isZero_of_isGE _ 0 k h
  · exact DerivedCategory.isZero_of_isLE _ 0 k (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hk))

end Submission.Obl.dsol_m_cw_extension_from_finite
