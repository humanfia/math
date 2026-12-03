-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/DerivedHomology.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Homology
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.FlabbyDerived

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))]
    [HasDerivedCategory (ModuleCat.{0} K)]

attribute [local instance] compactDualHomologyPresheafAdditive compactDualHomologyRawAdditive
  compactDualHomologySectionsAdditive compactDualFieldAdditive

/-- The actual compact-derived cohomology on a flabby representative is
the cohomology of its actual compact-section cochain complex. -/
def compactDerivedSectionCohomologyOnFlabbyIso (U : Opens X)
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) (q : ℤ) :
    compactDerivedSectionCohomology U (DerivedCategory.Plus.Q.obj L) q ≅
      (((compactSectionsFunctor U).mapHomologicalComplex (.up ℤ)).obj L.obj).homology q := by
  have := compactDerivedSectionsUnit_flabby_isIso U L hL
  let M := (compactSectionsFunctor (R := K) U).mapCochainComplexPlus.obj L
  exact (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) q).mapIso
      (asIso ((compactDerivedSectionsUnit U).app L)).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{0} K) q).mapIso
      ((DerivedCategory.Plus.QCompιIso (ModuleCat.{0} K)).app M) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} K) q).app M.obj

/-- Values of the actual compact-dual cohomology presheaf are full duals
of the ACTUAL native compact-support cohomology, in the reversed degree. -/
def compactDualPresheafHomologyNativeValueIso
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) (U : Opens X) (r : ℤ) :
    (((contravariantComplexFunctor compactDualPresheafFunctor).obj (op L.obj)).homology r).obj
        (op U) ≅
      (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K).obj
        (op (compactDerivedSectionCohomology U (DerivedCategory.Plus.Q.obj L) (-r))) :=
  compactDualPresheafHomologyValueIso L.obj U r ≪≫
    (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K).mapIso
      (compactDerivedSectionCohomologyOnFlabbyIso U L hL (-r)).op

/-- Vanishing of actual compact-support cohomology gives vanishing of the
corresponding actual dual-presheaf cohomology value. -/
theorem compactDualPresheafHomologyNativeValue_isZero
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) (U : Opens X) (r : ℤ)
    (hz : IsZero (compactDerivedSectionCohomology U (DerivedCategory.Plus.Q.obj L) (-r))) :
    IsZero ((((contravariantComplexFunctor compactDualPresheafFunctor).obj (op L.obj)).homology r).obj
      (op U)) :=
  ((Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K).map_isZero hz.op).of_iso
    (compactDualPresheafHomologyNativeValueIso L hL U r)

/-- Native derived compact-dual cohomology is the sheafification of the
actual cohomology presheaf whose values are computed above by native H_c. -/
def rawDerivedCompactDualHomologySheafificationIso
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) (r : ℤ) :
    (DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).obj
        (rawDerivedCompactDual.obj (op (DerivedCategory.Plus.Q.obj L))) ≅
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj
        (((contravariantComplexFunctor compactDualPresheafFunctor).obj (op L.obj)).homology r) :=
  (DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).mapIso
      (rawDerivedCompactDualOnFlabbyIso L hL) ≪≫
    (DerivedCategory.homologyFunctorFactors (X.Sheaf (ModuleCat.{0} K)) r).app _ ≪≫
    rawCompactDualHomologySheafificationIso L.obj r

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
