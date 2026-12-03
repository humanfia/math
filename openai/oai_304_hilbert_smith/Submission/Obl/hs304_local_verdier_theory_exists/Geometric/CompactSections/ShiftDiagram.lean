-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/ShiftDiagram.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedDiagram

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory TopologicalSpace

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))]
    [HasDerivedCategory (ModuleCat.{0} K)]

attribute [local instance] compactDerivedAdditive

local instance compactSectionsDiagramCommShift (U : Opens X) :
    (compactDerivedSections (R := K) U).CommShift ℤ := by
  dsimp only [compactDerivedSections]
  infer_instance

/-- Native compact sections commute with shifts on the ENTIRE actual
open/corestriction diagram, using the native derived shift isomorphisms. -/
def compactDerivedSectionsDiagramShiftIso
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K))) (s : ℤ) :
    compactDerivedSectionsDiagram (A⟦s⟧) ≅
      compactDerivedSectionsDiagram A ⋙ shiftFunctor (DerivedCategory.Plus (ModuleCat.{0} K)) s :=
  NatIso.ofComponents (fun U => ((compactDerivedSections U).commShiftIso s).app A) (by
    intro U V i
    exact (NatTrans.shift_app_comm
      ((compactCorestrictionNatTrans (K := K) i).rightDerivedFunctorPlus) s A).symm)

/-- Actual shifted compact-cohomology diagrams retain EVERY actual
corestriction, with the expected degree change. -/
def compactDerivedCohomologyDiagramShiftIso
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K))) (s q : ℤ) :
    compactDerivedCohomologyDiagram (A⟦s⟧) q ≅
      compactDerivedCohomologyDiagram A (s + q) :=
  Functor.isoWhiskerRight (compactDerivedSectionsDiagramShiftIso A s)
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) q) ≪≫
    Functor.isoWhiskerLeft (compactDerivedSectionsDiagram A)
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) 0).shiftIso s q (s + q) rfl)

/-- Native compact cohomology of a sheaf placed in degree -s is the
native degree-(s+q) compact cohomology of the degree-zero sheaf, naturally
in ALL opens and corestrictions. -/
def compactDerivedCohomologyDiagramSingleShiftIso
    (G : X.Sheaf (ModuleCat.{0} K)) (s q : ℤ) :
    compactDerivedCohomologyDiagram
        ((DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} K)) (-s)).obj G) q ≅
      compactDerivedCohomologyDiagram
        ((DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} K)) 0).obj G) (s + q) :=
  (compactDerivedCohomologyDiagramFunctor q).mapIso
      (((DerivedCategory.Plus.singleFunctors (X.Sheaf (ModuleCat.{0} K))).shiftIso
        s (-s) 0 (by simp)).symm.app G) ≪≫
    compactDerivedCohomologyDiagramShiftIso _ s q

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
