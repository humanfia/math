-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactSections/DerivedDiagram.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.CohomologyDiagram
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.FlabbyComplex

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

attribute [local instance] compactDerivedAdditive

/-- Actual compact corestriction as a natural transformation of coefficient
functors. -/
def compactCorestrictionNatTrans {U V : Opens X} (i : U ⟶ V) :
    compactSectionsFunctor (R := K) U ⟶ compactSectionsFunctor V :=
  (compactSectionDiagramFunctor (R := K) (X := X)).flip.map i

theorem compactCorestrictionNatTrans_id (U : Opens X) :
    compactCorestrictionNatTrans (K := K) (𝟙 U) = 𝟙 _ :=
  (compactSectionDiagramFunctor (R := K) (X := X)).flip.map_id U

theorem compactCorestrictionNatTrans_comp {U V W : Opens X} (i : U ⟶ V) (j : V ⟶ W) :
    compactCorestrictionNatTrans (K := K) (i ≫ j) =
      compactCorestrictionNatTrans i ≫ compactCorestrictionNatTrans j :=
  (compactSectionDiagramFunctor (R := K) (X := X)).flip.map_comp i j

variable [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- Native derived compact sections with their actual derived
corestriction maps. -/
def compactDerivedFunctorDiagram : Opens X ⥤
    DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K)) ⥤
      DerivedCategory.Plus (ModuleCat.{0} K) where
  obj U := compactDerivedSections U
  map i := (compactCorestrictionNatTrans i).rightDerivedFunctorPlus
  map_id U := by
    rw [compactCorestrictionNatTrans_id, NatTrans.rightDerivedFunctorPlus_id]
    rfl
  map_comp i j := by
    rw [compactCorestrictionNatTrans_comp, NatTrans.rightDerivedFunctorPlus_comp]

/-- The actual native derived compact-section diagram of one object. -/
def compactDerivedSectionsDiagram (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K))) :
    Opens X ⥤ DerivedCategory.Plus (ModuleCat.{0} K) :=
  compactDerivedFunctorDiagram.flip.obj A

/-- Actual native compact-support cohomology in all opens, including its
corestriction maps. -/
def compactDerivedCohomologyDiagram
    (A : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K))) (q : ℤ) :
    Opens X ⥤ ModuleCat.{0} K :=
  compactDerivedSectionsDiagram A ⋙ DerivedCategory.Plus.homologyFunctor _ q

/-- Native compact-support cohomology diagrams are functorial in the native
derived coefficient object. -/
def compactDerivedCohomologyDiagramFunctor (q : ℤ) :
    DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} K)) ⥤ Opens X ⥤ ModuleCat.{0} K :=
  compactDerivedFunctorDiagram.flip ⋙
    (Functor.whiskeringRight (Opens X) (DerivedCategory.Plus (ModuleCat.{0} K))
      (ModuleCat.{0} K)).obj (DerivedCategory.Plus.homologyFunctor _ q)

/-- The bounded-below compact-section models themselves form a diagram. -/
def compactSectionComplexPlusDiagram (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K))) :
    Opens X ⥤ CochainComplex.Plus (ModuleCat.{0} K) where
  obj U := (compactSectionsFunctor U).mapCochainComplexPlus.obj L
  map i := ObjectProperty.homMk ((compactSectionComplexDiagram L.obj).map i)
  map_id U := by
    apply ObjectProperty.hom_ext
    exact (compactSectionComplexDiagram L.obj).map_id U
  map_comp i j := by
    apply ObjectProperty.hom_ext
    exact (compactSectionComplexDiagram L.obj).map_comp i j

/-- The native compact-section unit computes ALL opens and ALL actual
corestriction maps on a bounded-below flabby representative. -/
def compactDerivedSectionsDiagramOnFlabbyIso
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) :
    compactSectionComplexPlusDiagram L ⋙ DerivedCategory.Plus.Q ≅
      compactDerivedSectionsDiagram (DerivedCategory.Plus.Q.obj L) := by
  refine NatIso.ofComponents (fun U => ?_) ?_
  · have := compactDerivedSectionsUnit_flabby_isIso U L hL
    exact asIso ((compactDerivedSectionsUnit U).app L)
  · intro U V i
    exact ((compactCorestrictionNatTrans i).rightDerivedFunctorPlus_fac_app L).symm

/-- Native compact-support cohomology and compact-section cochain cohomology
agree NATURALLY in every open set on a flabby representative. -/
def compactDerivedCohomologyDiagramOnFlabbyIso
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) (q : ℤ) :
    compactDerivedCohomologyDiagram (DerivedCategory.Plus.Q.obj L) q ≅
      compactSectionComplexCohomologyDiagram L.obj q :=
  (Functor.isoWhiskerRight (compactDerivedSectionsDiagramOnFlabbyIso L hL)
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} K) q)).symm ≪≫
    Functor.isoWhiskerLeft (compactSectionComplexPlusDiagram L)
      (Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso (ModuleCat.{0} K))
          (DerivedCategory.homologyFunctor (ModuleCat.{0} K) q) ≪≫
        Functor.isoWhiskerLeft (CochainComplex.Plus.ι (ModuleCat.{0} K))
          (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} K) q))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
