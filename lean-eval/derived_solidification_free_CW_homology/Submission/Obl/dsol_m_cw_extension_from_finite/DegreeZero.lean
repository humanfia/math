import Submission.Obl.dsol_m_cw_extension_from_finite.RightExact
import Submission.Obl.dsol_m_cw_extension_from_finite.HeartHomology

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Submission.Obl.dsol_m_cw_extension_from_finite

open CategoryTheory Limits LightCondensed.Solid

abbrev solidifiedSingleHomologyZero (D : DLightCondAb ⥤ DSolid) :
    LightCondAb ⥤ LightCondensed.Solid :=
  (DerivedCategory.singleFunctor LightCondAb 0) ⋙ D ⋙
    DerivedCategory.homologyFunctor LightCondensed.Solid 0

/-- The heart-level Hom equivalence induced by the derived adjunction. -/
def degreeZeroHomEquiv (D : DLightCondAb ⥤ DSolid) (adj : D ⊣ derivedInclusion)
    (M : LightCondAb) (N : LightCondensed.Solid) :
    ((solidifiedSingleHomologyZero D).obj M ⟶ N) ≃ (M ⟶ LightCondensed.isSolid.ι.obj N) := by
  letI : (D.obj ((DerivedCategory.singleFunctor LightCondAb 0).obj M)).IsLE 0 :=
    leftAdjoint_isLE D adj _ 0
  exact (homologyZeroToSingleEquiv _ N).symm.trans
    ((adj.homEquiv _ _).trans
      ((Iso.homCongr (Iso.refl _)
        ((LightCondensed.isSolid.ι.mapDerivedCategorySingleFunctor 0).app N)).trans
          (Functor.FullyFaithful.ofFullyFaithful
            (DerivedCategory.singleFunctor LightCondAb 0)).homEquiv.symm))

/-- The inverse equivalence is obtained by taking zeroth homology of the adjoint map. -/
theorem degreeZeroHomEquiv_symm_apply (D : DLightCondAb ⥤ DSolid)
    (adj : D ⊣ derivedInclusion) (M : LightCondAb) (N : LightCondensed.Solid)
    (f : M ⟶ LightCondensed.isSolid.ι.obj N) :
    (degreeZeroHomEquiv D adj M N).symm f =
      (DerivedCategory.homologyFunctor LightCondensed.Solid 0).map
        ((adj.homEquiv _ _).symm ((DerivedCategory.singleFunctor LightCondAb 0).map f ≫
          (LightCondensed.isSolid.ι.mapDerivedCategorySingleFunctor 0).inv.app N)) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso LightCondensed.Solid 0).hom.app N := by
  letI : (D.obj ((DerivedCategory.singleFunctor LightCondAb 0).obj M)).IsLE 0 :=
    leftAdjoint_isLE D adj _ 0
  change homologyZeroToSingleEquiv _ N
    ((adj.homEquiv _ _).symm (𝟙 _ ≫ (DerivedCategory.singleFunctor LightCondAb 0).map f ≫
      (LightCondensed.isSolid.ι.mapDerivedCategorySingleFunctor 0).inv.app N)) = _
  rw [Category.id_comp, homologyZeroToSingleEquiv_apply]

theorem degreeZeroHomEquiv_naturality_left_symm (D : DLightCondAb ⥤ DSolid)
    (adj : D ⊣ derivedInclusion) {M M' : LightCondAb} (N : LightCondensed.Solid)
    (f : M' ⟶ M) (g : M ⟶ LightCondensed.isSolid.ι.obj N) :
    (degreeZeroHomEquiv D adj M' N).symm (f ≫ g) =
      (solidifiedSingleHomologyZero D).map f ≫ (degreeZeroHomEquiv D adj M N).symm g := by
  simp only [degreeZeroHomEquiv_symm_apply, solidifiedSingleHomologyZero,
    Functor.comp_map, Functor.map_comp, Category.assoc,
    adj.homEquiv_naturality_left_symm]

theorem degreeZeroHomEquiv_naturality_right_symm (D : DLightCondAb ⥤ DSolid)
    (adj : D ⊣ derivedInclusion) (M : LightCondAb) {N N' : LightCondensed.Solid}
    (f : M ⟶ LightCondensed.isSolid.ι.obj N) (g : N ⟶ N') :
    (degreeZeroHomEquiv D adj M N').symm (f ≫ LightCondensed.isSolid.ι.map g) =
      (degreeZeroHomEquiv D adj M N).symm f ≫ g := by
  simp only [degreeZeroHomEquiv_symm_apply, Functor.map_comp, Category.assoc]
  have he := (LightCondensed.isSolid.ι.mapDerivedCategorySingleFunctor 0).inv.naturality g
  change (DerivedCategory.singleFunctor LightCondAb 0).map (LightCondensed.isSolid.ι.map g) ≫
      (LightCondensed.isSolid.ι.mapDerivedCategorySingleFunctor 0).inv.app N' =
    (LightCondensed.isSolid.ι.mapDerivedCategorySingleFunctor 0).inv.app N ≫
      derivedInclusion.map ((DerivedCategory.singleFunctor LightCondensed.Solid 0).map g) at he
  rw [he]
  rw [← Category.assoc, adj.homEquiv_naturality_right_symm, Functor.map_comp, Category.assoc]
  exact congrArg (fun z => _ ≫ z)
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso LightCondensed.Solid 0).hom.naturality g)

/-- Zeroth solid homology of the derived left adjoint is the abelian left adjoint. -/
def degreeZeroAdjunction (D : DLightCondAb ⥤ DSolid) (adj : D ⊣ derivedInclusion) :
    solidifiedSingleHomologyZero D ⊣ LightCondensed.isSolid.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := degreeZeroHomEquiv D adj
      homEquiv_naturality_left_symm := fun f g =>
        degreeZeroHomEquiv_naturality_left_symm D adj _ f g
      homEquiv_naturality_right := by
        intro M N N' f g
        apply (degreeZeroHomEquiv D adj M N').symm.injective
        rw [Equiv.symm_apply_apply, degreeZeroHomEquiv_naturality_right_symm,
          Equiv.symm_apply_apply] }

end Submission.Obl.dsol_m_cw_extension_from_finite
