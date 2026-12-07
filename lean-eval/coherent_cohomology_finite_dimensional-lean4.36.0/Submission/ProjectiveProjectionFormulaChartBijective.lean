import Submission.ProjectiveProjectionFormulaCoefficientIso
import Submission.ProjectiveProjectionFormulaChartSections
import Submission.ProjectiveProjectionFormulaUnit

open CategoryTheory AlgebraicGeometry

namespace Submission.ProjectiveProjectionFormula.ChartBijective

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)

private abbrev U (j : Fin (N + 1)) :=
  Submission.ProjectiveSpace.standardOpen R N j

private abbrev f (j : Fin (N + 1)) :
    (i ⁻¹ᵁ U R N j : Scheme) ⟶ (U R N j : Scheme) :=
  Submission.ProjectiveProjectionFormulaLocal.chartMap R N i j

noncomputable def twistIsoUnit (d : ℤ) (j : Fin (N + 1)) :
    (Submission.ProjectiveSpace.twist R N d).restrict
        (U R N j).ι ≅
      SheafOfModules.unit (U R N j : Scheme).ringCatSheaf :=
  (Submission.ProjectiveTwistBaseChange.twistRestrictFreeIso
      R N d j).symm ≪≫
    Submission.ProjectiveProjectionFormulaChartSections.freePUnitIsoUnit
      (U R N j : Scheme)

theorem tensorFactorApp_bijective
    (d : ℤ) (j : Fin (N + 1))
    (M : (i ⁻¹ᵁ U R N j : Scheme).Modules)
    (V : (U R N j : Scheme).Opens) :
    Function.Bijective
      (Submission.ProjectiveProjectionFormulaFactors.tensorFactorApp
        (f R N i j) M
        ((Submission.ProjectiveSpace.twist R N d).restrict
          (U R N j).ι) V) := by
  apply
    (Submission.ProjectiveProjectionFormula.CoefficientIso.tensorFactorApp_bijective_iff
        (f R N i j) M (twistIsoUnit R N d j) V).2
  exact
    Submission.ProjectiveProjectionFormula.Unit.tensorFactorApp_bijective
      (f R N i j) M V

end

end Submission.ProjectiveProjectionFormula.ChartBijective
