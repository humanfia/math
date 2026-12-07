import Submission.P2M.Context_d2be241dbfac42499f42435fbb5f2697
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_isOpen_analytic
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_real_compatibility
                                                        
                                                                            
                                                                               

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set
open Topology Filter

namespace Geometry.Equichordal

private theorem flipDomain_open (O : Plane) : IsOpen (flipDomain O) := by
  change IsOpen ((fun X : Plane => ‖X - O‖) ⁻¹' Set.Ioo 0 1)
  exact isOpen_Ioo.preimage (continuous_norm.comp
    (continuous_id.sub continuous_const))

private noncomputable def realifyPoint_p2m (z : AffinePoint) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.1.re, z.2.re]

private noncomputable def realifyPointCLM : AffinePoint →L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      Fin.cases
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
        (fun _ => Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) i)

private theorem realifyPointCLM_apply (z : AffinePoint) :
    realifyPointCLM z = realifyPoint_p2m z := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i
  · simp [realifyPointCLM, realifyPoint_p2m]
  · change z.2.re = z.2.re
    rfl

private theorem realifyPoint_complexifyPoint (p : Plane) :
    realifyPoint_p2m (complexifyPoint p) = p := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [realifyPoint_p2m, complexifyPoint]

private theorem realifyPoint_analytic :
    AnalyticOnNhd ℝ realifyPoint_p2m Set.univ := by
  intro z hz
  have heq : (realifyPointCLM : AffinePoint → Plane) = realifyPoint_p2m :=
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

private theorem complexifyPoint_analytic :
    AnalyticOnNhd ℝ complexifyPoint Set.univ := by
  intro p hp
  have heq : (complexifyPointCLM : Plane → AffinePoint) = complexifyPoint :=
    funext complexifyPointCLM_apply
  rw [← heq]
  exact complexifyPointCLM.analyticAt p

end Geometry.Equichordal

theorem _root_.P2M_Sol_ff1111bcee2b4a8d8d4f932fdfbf1c4d.solution (O : Plane) :
    AnalyticOnNhd ℝ (endpointFlip O) (flipDomain O) := by
  intro p hp
  have hc : AnalyticAt ℂ (complexEndpointFlip O) (complexifyPoint p) :=
    (complexEndpointFlip_isOpen_analytic O).2 (complexifyPoint p)
      (complexEndpointFlip_real_compatibility hp).1
  have hcReal : AnalyticAt ℝ (complexEndpointFlip O) (complexifyPoint p) :=
    hc.restrictScalars
  have hi : AnalyticAt ℝ complexifyPoint p :=
    complexifyPoint_analytic p (Set.mem_univ p)
  have hr : AnalyticAt ℝ realifyPoint_p2m
      (complexEndpointFlip O (complexifyPoint p)) :=
    realifyPoint_analytic _ (Set.mem_univ _)
  have houter : AnalyticAt ℝ
      (realifyPoint_p2m ∘ complexEndpointFlip O) (complexifyPoint p) :=
    hr.comp hcReal
  have hall : AnalyticAt ℝ
      (realifyPoint_p2m ∘ complexEndpointFlip O ∘ complexifyPoint) p := by
    exact houter.comp hi
  apply hall.congr
  filter_upwards [(flipDomain_open O).mem_nhds hp] with q hq
  change realifyPoint_p2m (complexEndpointFlip O (complexifyPoint q)) =
    endpointFlip O q
  rw [(complexEndpointFlip_real_compatibility hq).2,
    realifyPoint_complexifyPoint]


