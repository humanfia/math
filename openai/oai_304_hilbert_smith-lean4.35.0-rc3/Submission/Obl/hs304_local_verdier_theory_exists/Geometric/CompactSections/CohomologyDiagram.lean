-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/CohomologyDiagram.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Corestriction
import Submission.Obl.hs304_doldkan_homology_sequential_colimits.ExactColimits
import Mathlib.Algebra.Homology.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

section General

variable {J C : Type*} [Category* J] [Category* C] [Abelian C]

/-- The accepted objectwise homology comparison, applied to the short
complex of diagrams of a cochain complex. -/
def cochainFunctorHomologyIso (T : CochainComplex (J ⥤ C) ℤ) (r : ℤ) :
    T.homology r ≅ T.asFunctor ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) r :=
  (Submission.Obl.hs304_doldkan_homology_sequential_colimits.diagramHomologyIso
    (T.asFunctor ⋙ HomologicalComplex.shortComplexFunctor C (.up ℤ) r)).symm

end General

variable {R : Type} [Ring R] {X : TopCat.{0}} [T2Space X]

/-- Actual compact-section diagrams, functorial in the coefficient sheaf. -/
def compactSectionDiagramFunctor : X.Sheaf (ModuleCat.{0} R) ⥤
    Opens X ⥤ ModuleCat.{0} R where
  obj := compactSectionDiagram
  map := compactSectionDiagramMap
  map_id F := by
    apply NatTrans.ext
    funext U
    exact (compactSectionsFunctor U).map_id F
  map_comp a b := by
    apply NatTrans.ext
    funext U
    exact (compactSectionsFunctor U).map_comp a b

local instance compactSectionDiagramFunctorAdditive :
    (compactSectionDiagramFunctor (R := R) (X := X)).Additive where
  map_add := by
    intro F G a b
    apply NatTrans.ext
    funext U
    exact (compactSectionsFunctor_additive U).map_add (f := a) (g := b)

/-- The actual compact-section complexes and their corestriction chain maps,
organized covariantly in all open sets at once. -/
def compactSectionComplexDiagram (I : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ) :
    Opens X ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  ((compactSectionDiagramFunctor.mapHomologicalComplex (.up ℤ)).obj I).asFunctor

/-- Actual compact-section complex cohomology, with the corestriction maps. -/
def compactSectionComplexCohomologyDiagram
    (I : CochainComplex (X.Sheaf (ModuleCat.{0} R)) ℤ) (q : ℤ) :
    Opens X ⥤ ModuleCat.{0} R :=
  compactSectionComplexDiagram I ⋙ HomologicalComplex.homologyFunctor _ (.up ℤ) q

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
