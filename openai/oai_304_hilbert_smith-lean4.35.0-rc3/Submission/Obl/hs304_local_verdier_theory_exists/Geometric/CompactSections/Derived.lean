-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/Derived.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.Basic
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory TopologicalSpace

noncomputable section

variable {R : Type} [Ring R] {X : TopCat.{0}}

local instance compactDerivedAdditive (U : Opens X) :
    (compactSectionsFunctor (R := R) U).Additive := compactSectionsFunctor_additive U

/-- Compactly supported sheaf cohomology, using actual right derived functors. -/
def compactSectionCohomology (U : Opens X) (n : ℕ) (F : X.Sheaf (ModuleCat.{0} R)) :
    ModuleCat.{0} R := ((compactSectionsFunctor U).rightDerived n).obj F

variable [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
  [HasDerivedCategory (ModuleCat.{0} R)]

/-- Actual bounded-below derived compact sections on an open subset. -/
def compactDerivedSections (U : Opens X) :
    DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} R)) ⥤ DerivedCategory.Plus (ModuleCat.{0} R) :=
  (compactSectionsFunctor U).rightDerivedFunctorPlus

def compactDerivedSectionsUnit (U : Opens X) :
    (compactSectionsFunctor (R := R) U).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ compactDerivedSections U :=
  (compactSectionsFunctor U).rightDerivedFunctorPlusUnit

theorem compactDerivedSectionsUnit_injective_isIso (U : Opens X)
    (I : CochainComplex.Plus (InjectiveObject (X.Sheaf (ModuleCat.{0} R)))) :
    IsIso ((compactDerivedSectionsUnit U).app
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj I)) := by
  dsimp [compactDerivedSectionsUnit]
  infer_instance

def compactDerivedSectionCohomology (U : Opens X)
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} R))) (n : ℤ) : ModuleCat.{0} R :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} R) n).obj ((compactDerivedSections U).obj A)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
