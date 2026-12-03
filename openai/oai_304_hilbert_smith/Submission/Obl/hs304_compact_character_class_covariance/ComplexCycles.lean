import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits

noncomputable section

/-- The actual homology comparison preserves the class of a cycle. -/
theorem mapHomologyIso_homologyπ {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (S : ShortComplex C) :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let h := S.leftHomologyData
  rw [h.mapHomologyIso_eq F, h.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  change (h.map F).cyclesIso.hom ≫ F.map h.π ≫ F.map h.homologyIso.inv =
    (h.map F).cyclesIso.hom ≫ F.map h.cyclesIso.inv ≫ F.map S.homologyπ
  rw [← F.map_comp, h.π_comp_homologyIso_inv, F.map_comp]

/-- The cohomology map of a map from a single is its cycle class.
This version also includes an exact change of coefficient category. -/
theorem homologyMap_of_cycle_component {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (K : CochainComplex C ℤ) (q : ℤ) (A : D)
    (c : A ⟶ F.obj (K.cycles q))
    (g : (CochainComplex.singleFunctor D q).obj A ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (hg : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q A).inv ≫ g.f q =
      c ≫ F.map (K.iCycles q)) :
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) q A).inv ≫
      HomologicalComplex.homologyMap g q ≫ ((K.sc q).mapHomologyIso F).hom =
      c ≫ F.map (K.homologyπ q) := by
  have hc : HomologicalComplex.cyclesMap g q ≫ ((K.sc q).mapCyclesIso F).hom =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) q A).hom ≫ c := by
    apply (cancel_mono (F.map (K.iCycles q))).mp
    erw [Category.assoc, ShortComplex.mapCyclesIso_hom_iCycles]
    change HomologicalComplex.cyclesMap g q ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).iCycles q =
      ((HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) q A).hom ≫ c) ≫
        F.map (K.iCycles q)
    rw [HomologicalComplex.cyclesMap_i]
    have hh := congrArg (fun f =>
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) q A).hom ≫ f) hg
    simpa only [HomologicalComplex.singleObjCyclesSelfIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc] using hh
  apply (cancel_epi
    (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) q A).hom).mp
  rw [← Category.assoc, ← Category.assoc,
    HomologicalComplex.singleObjHomologySelfIso_hom_singleObjHomologySelfIso_inv]
  erw [HomologicalComplex.homologyπ_naturality]
  rw [Category.assoc]
  change HomologicalComplex.cyclesMap g q ≫ ((K.sc q).map F).homologyπ ≫
      ((K.sc q).mapHomologyIso F).hom = _
  erw [mapHomologyIso_homologyπ]
  rw [← Category.assoc, hc, Category.assoc]
  rfl

end
end Submission.Obl.hs304_compact_character_class_covariance
