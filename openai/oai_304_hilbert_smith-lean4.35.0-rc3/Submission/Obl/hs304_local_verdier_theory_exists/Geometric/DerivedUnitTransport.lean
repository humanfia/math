-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/DerivedUnitTransport.lean.
-- Original source attributions are retained below.
import Submission.Lib.HS304DerivedSheaves.DerivedComposition
import Submission.Lib.HS304TestTopology.DerivedComparisonCoherence

/-! Transport of the actual right-derived cochain unit through natural isomorphisms. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304TestTopology

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- A natural isomorphism induces the corresponding degreewise cochain isomorphism. -/
def cochainPlusNatIso {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.mapCochainComplexPlus ≅ G.mapCochainComplexPlus where
  hom := e.hom.mapCochainComplexPlus
  inv := e.inv.mapCochainComplexPlus
  hom_inv_id := by
    rw [← NatTrans.mapCochainComplexPlus_comp, e.hom_inv_id, NatTrans.mapCochainComplexPlus_id]
  inv_hom_id := by
    rw [← NatTrans.mapCochainComplexPlus_comp, e.inv_hom_id, NatTrans.mapCochainComplexPlus_id]

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- The acyclicity of a complex is unchanged by a natural isomorphism of
the underived functors, with respect to their actual chosen cochain units. -/
theorem rightDerivedUnit_isIso_of_natIso {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) (K : CochainComplex.Plus C)
    (hG : IsIso (G.rightDerivedFunctorPlusUnit.app K)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  letI := hG
  letI : IsIso (e.hom.mapCochainComplexPlus.app K) :=
    (inferInstance : IsIso ((cochainPlusNatIso e).hom.app K))
  let eR := derivedPlusNatIso e
  haveI : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫ eR.hom.app
      (DerivedCategory.Plus.Q.obj K)) := by
    change IsIso (F.rightDerivedFunctorPlusUnit.app K ≫
      e.hom.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K))
    rw [NatTrans.rightDerivedFunctorPlus_fac_app]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (eR.hom.app _)

variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E] [EnoughInjectives D]

/-- Two invertible actual cochain units give an invertible unit for the
composite, through the accepted canonical composition square. -/
theorem rightDerivedUnit_comp_isIso (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [F.PreservesInjectiveObjects]
    (K : CochainComplex.Plus C)
    (hF : IsIso (F.rightDerivedFunctorPlusUnit.app K))
    (hG : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K))) :
    IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app K) := by
  letI := hF
  letI := hG
  let e := derivedCompositionIso F G
  haveI : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      e.hom.app (DerivedCategory.Plus.Q.obj K)) := by
    rw [derivedCompositionIso_hom_fac_cochain]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (e.hom.app _)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
