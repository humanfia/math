-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165 (hs304_concrete_sphere_lattice),
-- session x0610, commit 231100d, file Submission/Obl/hs304_concrete_sphere_lattice/ExactDerivedZero.lean;
-- only the namespace was moved to Submission.Obl.hs304_compact_source_germ_calculus.Poly.
import Submission.Lib.HS304DerivedSheaves.ExactDerived

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_source_germ_calculus.Poly

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

/-- Vanishing of the actual total derived image under an exact functor
forces vanishing of its ordinary image on each actual cohomology object. -/
theorem exactDerived_homology_isZero
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (A : DerivedCategory.Plus C) (r : ℤ)
    (hA : IsZero (F.rightDerivedFunctorPlus.obj A)) :
    IsZero (F.obj ((DerivedCategory.Plus.homologyFunctor C r).obj A)) := by
  have : (DerivedCategory.Plus.Q (C := C)).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso C)
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := DerivedCategory.Plus.Q) A
  let eK := (Submission.Lib.HS304DerivedSheaves.exactDerivedFactors F).app K ≪≫
    F.rightDerivedFunctorPlus.mapIso e
  have hQ : IsZero (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K)) :=
    hA.of_iso eK
  have hH : IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).homology r) :=
    ((DerivedCategory.Plus.homologyFunctor D r).map_isZero hQ).of_iso
      ((DerivedCategory.homologyFunctorFactors D r).app _).symm
  have hFK : IsZero (F.obj (K.obj.homology r)) :=
    hH.of_iso ((K.obj.sc r).mapHomologyIso F).symm
  exact hFK.of_iso (F.mapIso
    ((DerivedCategory.Plus.homologyFunctor C r).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactors C r).app K.obj))

end

end Submission.Obl.hs304_compact_source_germ_calculus.Poly
