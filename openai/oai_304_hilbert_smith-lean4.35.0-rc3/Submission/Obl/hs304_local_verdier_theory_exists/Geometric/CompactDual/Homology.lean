-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Homology.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.FlabbyComplex

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : Cᵒᵖ ⥤ D) [F.Additive] [F.PreservesHomology]

/-- An exact contravariant coefficient operation computes cohomology in
the opposite degree, using the actual short-complex homology comparisons. -/
def contravariantComplexHomologyIso (L : CochainComplex C ℤ) (r : ℤ) :
    ((contravariantComplexFunctor F).obj (op L)).homology r ≅
      F.obj (op (L.homology (-r))) := by
  let S := L.sc' (-(r + 1)) (-r) (-(r - 1))
  let eL := L.homologyIsoSc' (-(r + 1)) (-r) (-(r - 1))
    (by simp only [CochainComplex.prev]; omega)
    (by simp only [CochainComplex.next]; omega)
  exact ((contravariantComplexFunctor F).obj (op L)).homologyIsoSc'
      (r - 1) r (r + 1) (by simp) (by simp) ≪≫
    S.op.mapHomologyIso F ≪≫ F.mapIso (S.homologyOpIso ≪≫ eL.op)

end General

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

attribute [local instance] compactDualFieldAdditive compactDualFieldPreservesHomology

local instance compactDualHomologyPresheafAdditive :
    (compactDualPresheafFunctor (K := K) (X := X)).Additive := compactDualPresheafFunctor_additive

local instance compactDualHomologyRawAdditive :
    (rawCompactDualFunctor (K := K) (X := X)).Additive := rawCompactDualFunctor_additive

local instance compactDualHomologySectionsAdditive (U : Opens X) :
    (compactSectionsFunctor (R := K) U).Additive := compactSectionsFunctor_additive U

/-- Evaluation of the actual dual-presheaf cohomology is the full algebraic
dual of compact-section cohomology in the reversed degree. -/
def compactDualPresheafHomologyValueIso
    (I : CochainComplex (X.Sheaf (ModuleCat.{0} K)) ℤ) (U : Opens X) (r : ℤ) :
    (((contravariantComplexFunctor compactDualPresheafFunctor).obj (op I)).homology r).obj
        (op U) ≅
      (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K).obj
        (op ((((compactSectionsFunctor U).mapHomologicalComplex (.up ℤ)).obj I).homology (-r))) := by
  let T := (contravariantComplexFunctor compactDualPresheafFunctor).obj (op I)
  let E := (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} K)).obj (op U)
  exact ((T.sc r).mapHomologyIso E).symm ≪≫
    contravariantComplexHomologyIso
      (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K)
      (((compactSectionsFunctor U).mapHomologicalComplex (.up ℤ)).obj I) r

/-- Exact sheafification carries the actual presheaf cohomology to the
cohomology sheaf of the raw compact-dual cochain model. -/
def rawCompactDualHomologySheafificationIso
    (I : CochainComplex (X.Sheaf (ModuleCat.{0} K)) ℤ) (r : ℤ) :
    ((contravariantComplexFunctor rawCompactDualFunctor).obj (op I)).homology r ≅
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj
        (((contravariantComplexFunctor compactDualPresheafFunctor).obj (op I)).homology r) := by
  let T := (contravariantComplexFunctor compactDualPresheafFunctor).obj (op I)
  exact (T.sc r).mapHomologyIso
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
