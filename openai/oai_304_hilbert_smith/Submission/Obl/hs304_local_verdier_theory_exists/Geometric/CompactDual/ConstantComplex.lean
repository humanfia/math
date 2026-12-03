-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/ConstantComplex.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.ConstantCohomologyLine
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Stalks
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Concentration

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

/-- Actual local compact-support computations recognize the entire native
compact-dual OBJECT as a constant line in one degree. The recognition uses
Mathlib's single-degree theorem in the full derived category. -/
def rawDerivedCompactDualConstantSingleIso
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K))) (r : ℤ)
    (e : compactDerivedSectionCohomology (⊤ : Opens X) A (-r) ≅ ModuleCat.of K K)
    (hcore : ∀ (x : X) (V : Opens X), x ∈ V → ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧
      IsIso ((compactDerivedCohomologyDiagram A (-r)).map
        (homOfLE (show U ≤ ⊤ from le_top))))
    (hzero : ∀ s : ℤ, s ≠ r → ∀ (x : X) (V : Opens X), x ∈ V →
      ∃ U : Opens X, x ∈ U ∧ U ≤ V ∧ IsZero (compactDerivedSectionCohomology U A (-s))) :
    rawDerivedCompactDual.obj (op A) ≅
      (DerivedCategory.singleFunctor (X.Sheaf (ModuleCat.{0} K)) r).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} K)).obj
          (ModuleCat.of K K)) :=
  derivedConcentratedIsoSingle _ r
      (fun s hs => rawDerivedCompactDualHomology_isZero_of_local_compactCohomology A s
        (hzero s hs)) ≪≫
    (DerivedCategory.singleFunctor (X.Sheaf (ModuleCat.{0} K)) r).mapIso
      (compactDualCohomologyConstantSheafIso A r e hcore)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
