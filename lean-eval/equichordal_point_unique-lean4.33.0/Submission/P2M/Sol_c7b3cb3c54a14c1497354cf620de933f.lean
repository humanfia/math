import Submission.P2M.Context_35a4398e43494defb3adccf2d50fe9ed
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms
                                                         

open LeanEval.Geometry.Equichordal Geometry.Equichordal Set

namespace Geometry.Equichordal

private noncomputable def realifyPointCLM : AffinePoint →L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      Fin.cases
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
        (fun _ => Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) i)

private theorem realifyPointCLM_apply (z : AffinePoint) :
    realifyPointCLM z = realifyPoint z := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i
  · simp [realifyPointCLM, realifyPoint]
  · change z.2.re = z.2.re
    rfl

private theorem realifyPoint_complexifyPoint (p : Plane) :
    realifyPoint (complexifyPoint p) = p := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [realifyPoint, complexifyPoint]

private theorem realifyPoint_analytic_aux :
    AnalyticOnNhd ℝ realifyPoint Set.univ := by
  intro z hz
  have heq : (realifyPointCLM : AffinePoint → Plane) = realifyPoint :=
    funext realifyPointCLM_apply
  rw [← heq]
  exact realifyPointCLM.analyticAt z

private noncomputable def complexifyPointCLM : Plane →L[ℝ] AffinePoint :=
  (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)).prod
    (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap))

private theorem complexifyPointCLM_apply (p : Plane) :
    complexifyPointCLM p = complexifyPoint p := by
  ext <;> simp [complexifyPointCLM, complexifyPoint]

private theorem complexifyPoint_analytic_aux :
    AnalyticOnNhd ℝ complexifyPoint Set.univ := by
  intro p hp
  have heq : (complexifyPointCLM : Plane → AffinePoint) = complexifyPoint :=
    funext complexifyPointCLM_apply
  rw [← heq]
  exact complexifyPointCLM.analyticAt p


end Geometry.Equichordal

theorem _root_.P2M_Sol_c7b3cb3c54a14c1497354cf620de933f.solution :
    (∀ p : Plane, realifyPoint (complexifyPoint p) = p) ∧
    Function.Injective complexifyPoint ∧
    AnalyticOnNhd ℝ complexifyPoint Set.univ ∧
    AnalyticOnNhd ℝ realifyPoint Set.univ := by
  refine ⟨realifyPoint_complexifyPoint, ?_, complexifyPoint_analytic_aux, realifyPoint_analytic_aux⟩
  exact Function.LeftInverse.injective realifyPoint_complexifyPoint

