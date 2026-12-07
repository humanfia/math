import Submission.ProjectiveProjectionFormulaChart
import Submission.ModuleBeckChevalley

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite
open CategoryTheory.Limits

namespace Submission.ProjectiveProjectionFormulaChartSections

noncomputable section

open AlgebraicGeometry.ProjectiveSpectrum

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)
variable (M : X.Modules) (d : ℤ) (j : Fin (N + 1))

local instance (Z : Scheme.{0}) (U : Z.Opens) :
    CommRing (Z.ringCatSheaf.obj.obj (.op U)) := by
  change CommRing (Z.sheaf.obj.obj (.op U))
  infer_instance

noncomputable local instance (Z : Scheme.{0}) (U : Z.Opens) :
    MonoidalCategoryStruct (ModuleCat (Z.ringCatSheaf.obj.obj (.op U))) :=
  ModuleCat.MonoidalCategory.instMonoidalCategoryStruct

noncomputable local instance (Z : Scheme.{0}) (U : Z.Opens) :
    MonoidalCategory (ModuleCat (Z.ringCatSheaf.obj.obj (.op U))) :=
  ModuleCat.monoidalCategory

private abbrev Y := Submission.ProjectiveSpace.scheme R N
private abbrev U := Submission.ProjectiveSpace.standardOpen R N j
private abbrev P := i ⁻¹ᵁ U R N j
private abbrev f : (P R N i j : Scheme) ⟶ (U R N j : Scheme) :=
  Submission.ProjectiveProjectionFormulaLocal.chartMap R N i j
private abbrev L : X.Modules :=
  (Scheme.Modules.pullback i).obj (Submission.ProjectiveSpace.twist R N d)
private abbrev MP : (P R N i j : Scheme).Modules :=
  (Scheme.Modules.restrictFunctor (P R N i j).ι).obj M

noncomputable def freePUnitIsoUnit (Z : Scheme.{0}) :
    SheafOfModules.free PUnit ≅ SheafOfModules.unit Z.ringCatSheaf :=
  Limits.coproductUniqueIso
    (fun _ : PUnit => SheafOfModules.unit Z.ringCatSheaf)

noncomputable def freePUnitSectionsIsoUnit
    (Z : Scheme.{0}) (V : Z.Opens) :
    (SheafOfModules.free PUnit).val.obj (.op V) ≅
      SheafOfModules.unit Z.ringCatSheaf |>.val.obj (.op V) where
  hom := (freePUnitIsoUnit Z).hom.val.app (.op V)
  inv := (freePUnitIsoUnit Z).inv.val.app (.op V)
  hom_inv_id := by
    exact congrArg (fun q => q.val.app (.op V)) (freePUnitIsoUnit Z).hom_inv_id
  inv_hom_id := by
    exact congrArg (fun q => q.val.app (.op V)) (freePUnitIsoUnit Z).inv_hom_id

end

end Submission.ProjectiveProjectionFormulaChartSections
