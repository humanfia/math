-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/ExactSingleMap.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

/-- If an exact functor makes a sheaf map invertible, its actual total
right-derived functor makes the corresponding single-complex map invertible. -/
theorem exactDerived_single_map_isIso
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {X Y : C} (f : X ⟶ Y) (n : ℤ) [IsIso (F.map f)] :
    IsIso (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C n).map f)) := by
  let K : CochainComplex.Plus C :=
    ⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj X, n, inferInstance⟩
  let L : CochainComplex.Plus C :=
    ⟨(HomologicalComplex.single C (ComplexShape.up ℤ) n).obj Y, n, inferInstance⟩
  let a : K ⟶ L := ObjectProperty.homMk
    ((HomologicalComplex.single C (ComplexShape.up ℤ) n).map f)
  have : IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a.hom) :=
    (NatIso.isIso_map_iff
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n) f).mpr
        (inferInstance : IsIso ((HomologicalComplex.single D (ComplexShape.up ℤ) n).map (F.map f)))
  have : IsIso ((CochainComplex.Plus.ι D).map (F.mapCochainComplexPlus.map a)) := by
    change IsIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a.hom)
    infer_instance
  have : IsIso (F.mapCochainComplexPlus.map a) :=
    isIso_of_fully_faithful (CochainComplex.Plus.ι D) _
  have : IsIso ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map a) := by
    change IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map a))
    infer_instance
  have h := (NatIso.isIso_map_iff (Submission.Lib.HS304DerivedSheaves.exactDerivedFactors F) a).mp this
  exact h

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
