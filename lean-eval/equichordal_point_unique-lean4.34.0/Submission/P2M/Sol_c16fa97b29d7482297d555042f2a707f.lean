import Submission.P2M.Context_21b1229fa5294d5a88b9272f2c081b85
import Submission.Definitions.Def_Geometry_Equichordal_ComplexAxialDynamics
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_real_compatibility
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_isOpen_analytic
                                                                
                                                                               
                                                                            

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set

private theorem complexEndpointFlip_analyticAt
    (O p : Plane) (hp : p ∈ flipDomain O) :
    AnalyticAt ℂ (complexEndpointFlip O) (complexifyPoint p) :=
  (complexEndpointFlip_isOpen_analytic O).2 _
    (complexEndpointFlip_real_compatibility hp).1

theorem _root_.P2M_Sol_c16fa97b29d7482297d555042f2a707f.solution (b : ℝ) (p : Plane) (hp : p ∈ dynDomain b) :
    complexTdyn b (complexifyPoint p) = complexifyPoint (tdynFormula b p) ∧
      AnalyticAt ℂ (complexTdyn b) (complexifyPoint p) := by
  have h₁ := complexEndpointFlip_real_compatibility hp.1
  have h₂ := complexEndpointFlip_real_compatibility hp.2
  constructor
  · rw [complexTdyn, h₁.2, h₂.2]
    rfl
  · have ha := complexEndpointFlip_analyticAt (axisPoint b) p hp.1
    have hb := complexEndpointFlip_analyticAt (axisPoint (-b))
      (endpointFlip (axisPoint b) p) hp.2
    exact hb.comp_of_eq ha h₁.2

