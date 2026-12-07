import Submission.ProjectiveProjectionFormulaFactors

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace Submission.ProjectiveProjectionFormulaChart

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma ιFree_comp_pullbackFreeIso_inv
    {S T : Scheme.{0}} (f : S ⟶ T) :
    SheafOfModules.ιFree PUnit.unit ≫
        (Submission.ProjectiveTwistBaseChange.pullbackFreeIso f).inv =
      (asIso (SheafOfModules.pullbackObjUnitToUnit
        f.toRingCatSheafHom)).inv ≫
        (Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree PUnit.unit) := by
  let eF := Submission.ProjectiveTwistBaseChange.pullbackFreeIso f
  let eU := asIso (SheafOfModules.pullbackObjUnitToUnit
    f.toRingCatSheafHom)
  have h :
      (Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree PUnit.unit) ≫ eF.hom =
        eU.hom ≫ SheafOfModules.ιFree PUnit.unit := by
    exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom
      f.toRingCatSheafHom PUnit.unit
  apply (eF.comp_inv_eq).2
  rw [Category.assoc]
  apply (eU.eq_inv_comp).2
  exact h.symm

set_option maxHeartbeats 3000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem pullbackTwistRestrictFreeIso_generator
    (d : ℤ) (j : Fin (N + 1)) :
    SheafOfModules.ιFree PUnit.unit ≫
        (ProjectiveProjectionFormulaLocal.pullbackTwistRestrictFreeIso
          R N i d j).hom =
      (asIso (SheafOfModules.pullbackObjUnitToUnit
          (Scheme.Hom.toRingCatSheafHom
            (ProjectiveProjectionFormulaLocal.chartMap R N i j)))).inv ≫
        (Scheme.Modules.pullback
          (ProjectiveProjectionFormulaLocal.chartMap R N i j)).map
            (SheafOfModules.ιFree PUnit.unit ≫
              (Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso
                R N d j).hom) ≫
        (ProjectiveProjectionFormulaLocal.pullbackRestrictIso
          R N i d j).hom := by
  let f := ProjectiveProjectionFormulaLocal.chartMap R N i j
  let eF := Submission.ProjectiveTwistBaseChange.pullbackFreeIso f
  let eT := Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso
    R N d j
  let eR := ProjectiveProjectionFormulaLocal.pullbackRestrictIso
    R N i d j
  let eU := asIso (SheafOfModules.pullbackObjUnitToUnit
    f.toRingCatSheafHom)
  have hgen :
      SheafOfModules.ιFree PUnit.unit ≫ eF.inv =
        eU.inv ≫ (Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree PUnit.unit) :=
    ιFree_comp_pullbackFreeIso_inv f
  rw [ProjectiveProjectionFormulaLocal.pullbackTwistRestrictFreeIso]
  change
    (SheafOfModules.ιFree PUnit.unit ≫ eF.inv) ≫
        (Scheme.Modules.pullback f).map eT.hom ≫ eR.hom =
      eU.inv ≫
        (Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree PUnit.unit ≫ eT.hom) ≫ eR.hom
  calc
    (SheafOfModules.ιFree PUnit.unit ≫ eF.inv) ≫
          (Scheme.Modules.pullback f).map eT.hom ≫ eR.hom =
        (eU.inv ≫ (Scheme.Modules.pullback f).map
          (SheafOfModules.ιFree PUnit.unit)) ≫
            (Scheme.Modules.pullback f).map eT.hom ≫ eR.hom := by
      rw [hgen]
    _ = eU.inv ≫
          (Scheme.Modules.pullback f).map
            (SheafOfModules.ιFree PUnit.unit ≫ eT.hom) ≫ eR.hom := by
      rw [Functor.map_comp]
      simp only [Category.assoc]

end

end Submission.ProjectiveProjectionFormulaChart
