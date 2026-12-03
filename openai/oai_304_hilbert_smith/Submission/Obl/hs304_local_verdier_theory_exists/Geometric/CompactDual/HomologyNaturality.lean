-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/HomologyNaturality.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Homology
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactSections.DerivedDiagram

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

/-- The reversed-degree cohomology comparison is natural on all cochain
maps, using the canonical short-complex comparisons. -/
def contravariantComplexHomologyNatIso (r : ℤ) :
    contravariantComplexFunctor F ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) r ≅
      (HomologicalComplex.homologyFunctor C (.up ℤ) (-r)).op ⋙ F := by
  let S := HomologicalComplex.shortComplexFunctor' C (.up ℤ)
    (-(r + 1)) (-r) (-(r - 1))
  let e₁ := Functor.isoWhiskerLeft (contravariantComplexFunctor F)
    (HomologicalComplex.homologyFunctorIso' D (.up ℤ) (r - 1) r (r + 1)
      (by simp) (by simp))
  let e₂ := Functor.isoWhiskerLeft (S.op ⋙ ShortComplex.opFunctor C)
    (ShortComplex.homologyFunctorIso F)
  let e₃ := Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft S.op (ShortComplex.homologyFunctorOpNatIso C).symm) F
  let e₄ := Functor.isoWhiskerRight
    (NatIso.op (HomologicalComplex.homologyFunctorIso' C (.up ℤ)
      (-(r + 1)) (-r) (-(r - 1))
      (by simp only [CochainComplex.prev]; omega)
      (by simp only [CochainComplex.next]; omega))) F
  exact e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄

/-- Its component is the previously defined actual comparison. -/
theorem contravariantComplexHomologyNatIso_app (L : CochainComplex C ℤ) (r : ℤ) :
    (contravariantComplexHomologyNatIso F r).app (op L) =
      contravariantComplexHomologyIso F L r := by
  apply Iso.ext
  simp [contravariantComplexHomologyNatIso, contravariantComplexHomologyIso,
    HomologicalComplex.homologyFunctorIso', HomologicalComplex.homologyFunctorIso,
    HomologicalComplex.homologyIsoSc', ShortComplex.homologyFunctorIso,
    ShortComplex.homologyFunctorOpNatIso, ← Functor.map_comp]

end General

variable {K : Type} [Field K] {X : TopCat.{0}} [T2Space X]

attribute [local instance] compactDualFieldAdditive compactDualFieldPreservesHomology
  compactDualHomologyPresheafAdditive

/-- The actual dual-presheaf cohomology is the dual of the actual
compact-section cohomology DIAGRAM. In particular its restriction maps are
the duals of the corresponding compact-support corestriction maps. -/
def compactDualPresheafHomologyIso
    (I : CochainComplex (X.Sheaf (ModuleCat.{0} K)) ℤ) (r : ℤ) :
    ((contravariantComplexFunctor compactDualPresheafFunctor).obj (op I)).homology r ≅
      (compactSectionComplexCohomologyDiagram I (-r)).op ⋙
        Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K := by
  let T := (contravariantComplexFunctor compactDualPresheafFunctor).obj (op I)
  exact cochainFunctorHomologyIso T r ≪≫
    Functor.isoWhiskerLeft (compactSectionComplexDiagram I).op
      (contravariantComplexHomologyNatIso
        (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K) r)

variable [HasDerivedCategory (X.Sheaf (ModuleCat.{0} K))]
    [HasDerivedCategory (ModuleCat.{0} K)]

/-- The actual dual-presheaf cohomology is naturally the full dual of the
ACTUAL native compact-support cohomology diagram, including its maps. -/
def compactDualPresheafHomologyNativeIso
    (L : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} K)))
    (hL : ∀ n : ℤ, TopCat.Sheaf.IsFlasque (L.obj.X n)) (r : ℤ) :
    ((contravariantComplexFunctor compactDualPresheafFunctor).obj (op L.obj)).homology r ≅
      (compactDerivedCohomologyDiagram (DerivedCategory.Plus.Q.obj L) (-r)).op ⋙
        Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K :=
  compactDualPresheafHomologyIso L.obj r ≪≫
    Functor.isoWhiskerRight
      (NatIso.op (compactDerivedCohomologyDiagramOnFlabbyIso L hL (-r)))
      (Submission.Lib.HS304Transgression.FieldCohomology.vectorDualFunctor K)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
