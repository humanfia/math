-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/DerivedHomologyNaturality.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.HomologyNaturality
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.DerivedHomology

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

/-- On a flabby representative, actual native compact-dual cohomology is
the sheafification of the full dual of the native H_c DIAGRAM. Its maps are
therefore the actual derived compact-support corestrictions, dualized. -/
def rawDerivedCompactDualHomologyDiagramIsoOnFlabby
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) (r : ℤ) :
    (DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).obj
        (rawDerivedCompactDual.obj (op (DerivedCategory.Plus.Q.obj L))) ≅
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj
        ((compactDerivedCohomologyDiagram (DerivedCategory.Plus.Q.obj L) (-r)).op ⋙
          Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K) :=
  rawDerivedCompactDualHomologySheafificationIso L hL r ≪≫
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).mapIso
      (compactDualPresheafHomologyNativeIso L hL r)

/-- The computation by the native H_c diagram holds for ANY bounded-below
derived coefficient object. No chosen flabby-model premise remains. -/
def rawDerivedCompactDualHomologyDiagramIso
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K))) (r : ℤ) :
    (DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).obj
        (rawDerivedCompactDual.obj (op A)) ≅
      (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj
        ((compactDerivedCohomologyDiagram A (-r)).op ⋙
          Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K) := by
  apply Classical.choice
  obtain ⟨b, hb⟩ := A.property
  have : A.IsGE b := (A.isGE_ι_obj_iff b).mp hb
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso A b
  let L := (InjectiveObject.ι (X.Sheaf (ModuleCat.{0} K))).mapCochainComplexPlus.obj I
  have hL (n : ℤ) : TopCat.Sheaf.IsFlasque (L.obj.X n) := by
    have : Injective (L.obj.X n) :=
      inferInstanceAs (Injective ((InjectiveObject.ι _).obj (I.obj.X n)))
    exact injectiveSheaf_isFlasque (L.obj.X n)
  exact ⟨(DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{0} K)) r).mapIso
      (rawDerivedCompactDual.mapIso e.op) ≪≫
    rawDerivedCompactDualHomologyDiagramIsoOnFlabby L hL r ≪≫
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).mapIso
      (Functor.isoWhiskerRight
        (NatIso.op ((compactDerivedCohomologyDiagramFunctor (-r)).mapIso e)).symm
        (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K))⟩

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
