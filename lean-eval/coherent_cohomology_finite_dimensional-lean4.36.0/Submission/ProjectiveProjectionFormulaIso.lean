import Submission.ProjectiveProjectionFormulaGlobal

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite

namespace Submission.ProjectiveProjectionFormula.Iso

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)
variable (M : X.Modules) (d : ℤ)

private abbrev Y := Submission.ProjectiveSpace.scheme R N
private abbrev O : (Y R N).Modules :=
  Submission.ProjectiveSpace.twist R N d

noncomputable local instance :
    MonoidalCategory (Y R N).PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := (Y R N).sheaf.obj)

theorem projectionRaw_isLocallyInjective [IsClosedImmersion i] :
    PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology (Y R N))
      (Submission.ProjectiveProjectionFormula.projectionRaw
        i M (O R N d)) := by
  rw [← Submission.ProjectiveProjectionFormulaFactors.projectionRaw_factorization]
  letI :=
    Submission.ProjectiveProjectionFormula.Global.tensorFactor_isLocallyInjective
      R N i M d
  letI :=
    Submission.ProjectiveProjectionFormulaFactors.sheafificationFactor_isLocallyInjective
      (i := i) (M := M) (O := O R N d)
  change Presheaf.IsLocallyInjective
    (Opens.grothendieckTopology (Y R N))
    ((PresheafOfModules.toPresheaf (Y R N).ringCatSheaf.obj).map
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactor
        (i := i) (M := M) (O := O R N d) ≫
      Submission.ProjectiveProjectionFormulaFactors.sheafificationFactor
        (i := i) (M := M) (O := O R N d)))
  rw [Functor.map_comp]
  exact Presheaf.isLocallyInjective_comp
    (Opens.grothendieckTopology (Y R N))
    ((PresheafOfModules.toPresheaf (Y R N).ringCatSheaf.obj).map
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactor
        (i := i) (M := M) (O := O R N d)))
    ((PresheafOfModules.toPresheaf (Y R N).ringCatSheaf.obj).map
      (Submission.ProjectiveProjectionFormulaFactors.sheafificationFactor
        (i := i) (M := M) (O := O R N d)))

theorem projectionRaw_isLocallySurjective [IsClosedImmersion i] :
    PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology (Y R N))
      (Submission.ProjectiveProjectionFormula.projectionRaw
        i M (O R N d)) := by
  rw [← Submission.ProjectiveProjectionFormulaFactors.projectionRaw_factorization]
  letI :=
    Submission.ProjectiveProjectionFormula.Global.tensorFactor_isLocallySurjective
      R N i M d
  letI :=
    Submission.ProjectiveProjectionFormulaFactors.sheafificationFactor_isLocallySurjective
      (i := i) (M := M) (O := O R N d)
  change Presheaf.IsLocallySurjective
    (Opens.grothendieckTopology (Y R N))
    ((PresheafOfModules.toPresheaf (Y R N).ringCatSheaf.obj).map
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactor
        (i := i) (M := M) (O := O R N d) ≫
      Submission.ProjectiveProjectionFormulaFactors.sheafificationFactor
        (i := i) (M := M) (O := O R N d)))
  rw [Functor.map_comp]
  exact Presheaf.isLocallySurjective_comp
    (Opens.grothendieckTopology (Y R N))
    ((PresheafOfModules.toPresheaf (Y R N).ringCatSheaf.obj).map
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactor
        (i := i) (M := M) (O := O R N d)))
    ((PresheafOfModules.toPresheaf (Y R N).ringCatSheaf.obj).map
      (Submission.ProjectiveProjectionFormulaFactors.sheafificationFactor
        (i := i) (M := M) (O := O R N d)))

private abbrev raw :
    (Y R N).PresheafOfModules :=
  ((Scheme.Modules.pushforward i).obj M).val ⊗ (O R N d).val

private abbrev unit :
    raw R N i M d ⟶
      (Submission.ProjectiveProjectionFormula.targetTensor
        i M (O R N d)).val :=
  (PresheafOfModules.sheafificationAdjunction
    (𝟙 (Y R N).ringCatSheaf.obj)).unit.app (raw R N i M d)

private theorem unit_isLocallyInjective :
    PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology (Y R N))
      (unit R N i M d) := by
  change Presheaf.IsLocallyInjective
    (Opens.grothendieckTopology (Y R N))
    (CategoryTheory.toSheafify
      (Opens.grothendieckTopology (Y R N))
      ((PresheafOfModules.toPresheaf
        (Y R N).ringCatSheaf.obj).obj (raw R N i M d)))
  infer_instance

private theorem unit_isLocallySurjective :
    PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology (Y R N))
      (unit R N i M d) := by
  change Presheaf.IsLocallySurjective
    (Opens.grothendieckTopology (Y R N))
    (CategoryTheory.toSheafify
      (Opens.grothendieckTopology (Y R N))
      ((PresheafOfModules.toPresheaf
        (Y R N).ringCatSheaf.obj).obj (raw R N i M d)))
  infer_instance

noncomputable def projectionFormulaIso [IsClosedImmersion i] :
    Submission.ProjectiveProjectionFormula.targetTensor
        i M (O R N d) ≅
      Submission.ProjectiveProjectionFormula.projectionTarget
        i M (O R N d) := by
  letI := unit_isLocallyInjective R N i M d
  letI := unit_isLocallySurjective R N i M d
  letI :=
    projectionRaw_isLocallyInjective R N i M d
  letI :=
    projectionRaw_isLocallySurjective R N i M d
  exact Submission.LocallyBijectiveSheafIso.iso
    (raw R N i M d)
    (Submission.ProjectiveProjectionFormula.targetTensor
      i M (O R N d))
    (Submission.ProjectiveProjectionFormula.projectionTarget
      i M (O R N d))
    (unit R N i M d)
    (Submission.ProjectiveProjectionFormula.projectionRaw
      i M (O R N d))

lemma projectionFormulaIso_hom [IsClosedImmersion i] :
    (projectionFormulaIso R N i M d).hom =
      Submission.ProjectiveProjectionFormula.projectionHom
        i M (O R N d) := by
  letI := unit_isLocallyInjective R N i M d
  letI := unit_isLocallySurjective R N i M d
  letI := projectionRaw_isLocallyInjective R N i M d
  letI := projectionRaw_isLocallySurjective R N i M d
  apply SheafOfModules.hom_ext
  let E := PresheafOfModules.homEquivOfIsLocallyBijective
    (f := unit R N i M d)
    (Submission.ProjectiveProjectionFormula.projectionTarget
      i M (O R N d)).isSheaf
  apply E.injective
  calc
    unit R N i M d ≫ (projectionFormulaIso R N i M d).hom.val =
        Submission.ProjectiveProjectionFormula.projectionRaw
          i M (O R N d) := by
      change unit R N i M d ≫
          (Submission.LocallyBijectiveSheafIso.hom
            (raw R N i M d)
            (Submission.ProjectiveProjectionFormula.targetTensor
              i M (O R N d))
            (Submission.ProjectiveProjectionFormula.projectionTarget
              i M (O R N d))
            (unit R N i M d)
            (Submission.ProjectiveProjectionFormula.projectionRaw
              i M (O R N d))).val =
        Submission.ProjectiveProjectionFormula.projectionRaw
          i M (O R N d)
      exact Submission.LocallyBijectiveSheafIso.val_hom_precomp
        (raw R N i M d)
        (Submission.ProjectiveProjectionFormula.targetTensor
          i M (O R N d))
        (Submission.ProjectiveProjectionFormula.projectionTarget
          i M (O R N d))
        (unit R N i M d)
        (Submission.ProjectiveProjectionFormula.projectionRaw
          i M (O R N d))
    _ = unit R N i M d ≫
        (Submission.ProjectiveProjectionFormula.projectionHom
          i M (O R N d)).val :=
      (Submission.ProjectiveProjectionFormula.projectionHom_unit
        i M (O R N d)).symm

end

end Submission.ProjectiveProjectionFormula.Iso
